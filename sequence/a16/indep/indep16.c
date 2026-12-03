/* indep16.c -- independent re-implementation of the "dead / small" certifier for a(16).
 *
 * For D0 = 2 * (subset product of 31,97,127,191,193,223,257,353,383,449,479,577), let (X1,Y1) be the
 * least positive solution of X^2 - D0 Y^2 = 1.  Classify D0 as
 *   SMALL      period-end convergent denominator q_{L-1} < 2^120 (to be treated exactly elsewhere)
 *   DEAD       the exact 601-smooth part S of Y1 satisfies  S < 2^119 <= 2^120/2 <= Y1/2
 *              hence Y1 has a prime factor > 601
 *   UNDECIDED  anything else
 *
 * Structure (deliberately not "one modular multiply-add per step per prime"):
 *  - continued fraction of sqrt(D0): (m,d,a) with the division-free recurrence
 *        m_{k+1} = a_k d_k - m_k,   d_{k+1} = d_{k-1} + a_k (m_k - m_{k+1}),  a_k = floor((a0+m_k)/d_k)
 *    all in 64-bit (0 < m_k <= a0 < 2^50, 0 < d_k <= 2 a0 < 2^51, a_k d_k = m_k + m_{k+1} <= 2 a0);
 *    the invariant m_k^2 + d_{k-1} d_k = D0 is re-checked exactly in 128-bit at every flush.
 *  - the partial quotients are accumulated into an exact integer 2x2 matrix N (entries < 2^31), and only
 *    when the next quotient would overflow 2^31 is N applied ("flush") to (q_k, q_{k-1}) mod p^e for each
 *    of the 110 primes p <= 601 (p^e the largest power < 2^32).
 *  - only denominators are carried.  At the period end k = L (d_L = 1) we hold q_{L-1}, q_{L-2} mod p^e;
 *    the numerator is p_{L-1} = a0 q_{L-1} + q_{L-2}; self-check p^2 - D0 q^2 == (-1)^L mod every p^e.
 *  - L even: Y1 = q_{L-1}.   L odd: Y1 = q_{2L-1} = 2 p_{L-1} q_{L-1}  (no second pass needed).
 *  - if a residue is 0 mod p^e (valuation only known >= e) that prime is redone with modulus p^E < 2^62
 *    (128-bit arithmetic); if still 0 the D0 is UNDECIDED.
 *  - lower bound: a first exact 128-bit pass computes q_n exactly until q_n >= 2^120 or the period ends.
 *
 * usage:  indep16 r mod [cap]      main run over the 4096 D0 with (subset index % mod) == r
 *         indep16 -v D [wide]      validation: print L and exact 601-smooth part of Y1 for any nonsquare D < 2^100
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>

typedef unsigned __int128 u128;
typedef uint64_t u64;
typedef int64_t i64;

#define PMAX 601
#define MAXNP 128
static int NP;
static u64 PR[MAXNP];      /* primes <= 601 */
static u64 MOD[MAXNP];     /* largest p^e < 2^32 */
static int EXPO[MAXNP];
static u64 WMOD[MAXNP];    /* largest p^E < 2^62 */
static int WEXPO[MAXNP];
static double LG[MAXNP];

static void die(const char *s) { fprintf(stderr, "FATAL: %s\n", s); fflush(stderr); exit(2); }

static void init_primes(void) {
    NP = 0;
    for (int n = 2; n <= PMAX; n++) {
        int ok = 1;
        for (int k = 2; k * k <= n; k++) if (n % k == 0) { ok = 0; break; }
        if (!ok) continue;
        u64 p = (u64)n, M = p; int e = 1;
        while (M * p < (1ULL << 32)) { M *= p; e++; }
        u64 W = p; int E = 1;
        while (W <= ((1ULL << 62) - 1) / p) { W *= p; E++; }
        PR[NP] = p; MOD[NP] = M; EXPO[NP] = e; WMOD[NP] = W; WEXPO[NP] = E; LG[NP] = log2((double)p);
        NP++;
    }
    if (NP != 110) die("expected 110 primes <= 601");
}

static void pr128(char *buf, u128 x) {
    char t[64]; int n = 0;
    if (x == 0) t[n++] = '0';
    while (x) { t[n++] = (char)('0' + (int)(x % 10)); x /= 10; }
    for (int i = 0; i < n; i++) buf[i] = t[n - 1 - i];
    buf[n] = 0;
}

static u128 parse128(const char *s) {
    u128 x = 0;
    for (; *s; s++) { if (*s < '0' || *s > '9') die("bad number"); x = x * 10 + (u128)(*s - '0'); }
    return x;
}

static u64 isqrt128(u128 D) {      /* floor(sqrt(D)), D < 2^100 */
    u64 r = (u64)sqrt((double)D);
    while ((u128)r * r > D) r--;
    while ((u128)(r + 1) * (r + 1) <= D) r++;
    return r;
}

/* ---- phase 1: exact pass.  Returns 1 if the period ends with q_{L-1} < 2^120 (then *L set, *qend = q_{L-1}),
 *      returns 0 if some q_n (n <= L-1) is >= 2^120 (then *nbig = that n).  Textbook recurrence in 128-bit. */
static int exact_pass(u128 D, u64 a0, u64 *L, u128 *qend, u64 *nbig) {
    const u128 LIM = (u128)1 << 120;
    u128 m = 0, d = 1, a = a0;
    u128 q = 1, qp = 0;            /* q_0, q_{-1} */
    u64 k = 0;
    for (;;) {
        m = a * d - m;             /* m_{k+1} */
        u128 num = D - m * m;
        if (num % d != 0) die("exact_pass: non-integral d");
        d = num / d;               /* d_{k+1} */
        k++;
        if (d == 1) { *L = k; *qend = q; return 1; }   /* q = q_{k-1} = q_{L-1} < 2^120 */
        a = ((u128)a0 + m) / d;    /* a_k */
        /* q_k = a q_{k-1} + q_{k-2}; overflow-safe test for q_k >= 2^120 */
        if (a > (LIM - 1 - qp) / q) { *nbig = k; return 0; }
        u128 qn = a * q + qp; qp = q; q = qn;
        if (q >= LIM) die("exact_pass: logic");
    }
}

/* ---- phase 2: modular pass over one full period.
 * nm moduli Md[] ; wide==0: all Md < 2^32, 64-bit flush ; wide==1: Md < 2^62, 128-bit flush.
 * On return Q[i] = q_{L-1} mod Md[i], Qp[i] = q_{L-2} mod Md[i].  Returns L, or 0 if cap exceeded. */
static u64 g_flushes;
static u64 modular_pass(u128 D, u64 a0, int nm, const u64 *Md, int wide, u64 *Q, u64 *Qp, u64 cap) {
    const u64 B = 1ULL << 31;
    for (int i = 0; i < nm; i++) { Q[i] = 1 % Md[i]; Qp[i] = 0; }
    if (a0 >= (1ULL << 50)) die("a0 too large for 64-bit state");
    /* step k=1 */
    u64 m = a0;
    u128 d1 = D - (u128)a0 * a0;
    if (d1 == 0) die("D is a square");
    if (d1 > 2 * (u128)a0) die("d1 out of range");
    u64 d = (u64)d1, dprev = 1;
    u64 k = 1;
    u64 n00 = 1, n01 = 0, n10 = 0, n11 = 1;
    u64 a = 0;
    int pending_big = 0;
    for (;;) {
        int end = (d == 1);
        if (!end) {
            a = (a0 + m) / d;                 /* a_k >= 1 */
            if (a < B) {
                u64 t = a * n00 + n10;        /* < 2^62 + 2^31 */
                if (t < B) {
                    u64 u = a * n01 + n11;    /* <= t */
                    n10 = n00; n11 = n01; n00 = t; n01 = u;
                    goto cfstep;
                }
            }
            pending_big = 1;
        }
        /* ---- flush N into the residues ---- */
        {
            if (!(n00 < B && n01 < B && n10 < B && n11 < B)) die("matrix entry overflow");
            /* exact invariant check on the CF state */
            if (!(m >= 1 && m <= a0 && d >= 1 && d <= 2 * a0 && dprev >= 1 && dprev <= 2 * a0)) die("state out of range");
            if ((u128)m * m + (u128)dprev * d != D) die("invariant m^2 + d_{k-1} d_k = D violated");
            g_flushes++;
            if (!wide) {
                for (int i = 0; i < nm; i++) {
                    u64 M = Md[i], q = Q[i], r = Qp[i];
                    Q[i] = (n00 * q + n01 * r) % M;      /* < 2^63 + 2^63 */
                    Qp[i] = (n10 * q + n11 * r) % M;
                }
            } else {
                for (int i = 0; i < nm; i++) {
                    u64 M = Md[i], q = Q[i], r = Qp[i];
                    Q[i] = (u64)(((u128)n00 * q + (u128)n01 * r) % M);
                    Qp[i] = (u64)(((u128)n10 * q + (u128)n11 * r) % M);
                }
            }
            n00 = 1; n01 = 0; n10 = 0; n11 = 1;
            if (end) return k;                 /* L = k */
            if (cap && k > cap) return 0;
            if (pending_big) {
                pending_big = 0;
                if (a < B) { n00 = a; n01 = 1; n10 = 1; n11 = 0; }
                else {                          /* huge partial quotient: apply directly */
                    for (int i = 0; i < nm; i++) {
                        u64 M = Md[i], q = Q[i], r = Qp[i];
                        Q[i] = (u64)(((u128)(a % M) * q + r) % M);
                        Qp[i] = q;
                    }
                }
            }
        }
    cfstep:
        {
            u64 mn = a * d - m;                                   /* m_{k+1}; a*d = m_k + m_{k+1} <= 2 a0 */
            u64 dn = (u64)((i64)dprev + (i64)a * ((i64)m - (i64)mn));  /* d_{k+1} */
            dprev = d; d = dn; m = mn; k++;
        }
    }
}

static int val_of(u64 r, u64 p) { int v = 0; while (r % p == 0) { r /= p; v++; } return v; }

typedef struct {
    u64 L;
    int odd;
    int sat;             /* number of primes whose valuation could not be bounded */
    int widened;         /* number of primes redone with the wide modulus */
    int val[MAXNP];      /* exact v_p(Y1) */
    double log2S;
    int selfcheck;       /* 1 = norm check passed mod every modulus */
} smooth_t;

/* valuation of a residue r modulo p^e: returns -1 if r == 0 (only known >= e) */
static int val_res(u64 r, u64 p) { if (r == 0) return -1; return val_of(r, p); }

/* compute exact 601-smooth part of Y1.  forcewide: do every prime also with the wide modulus (testing). */
static int smooth_part(u128 D, u64 a0, smooth_t *S, u64 cap, int forcewide) {
    static u64 Q[MAXNP], Qp[MAXNP];
    u64 L = modular_pass(D, a0, NP, MOD, 0, Q, Qp, cap);
    if (L == 0) return 0;
    S->L = L; S->odd = (int)(L & 1); S->sat = 0; S->widened = 0; S->selfcheck = 1; S->log2S = 0.0;
    for (int i = 0; i < NP; i++) {
        u64 M = MOD[i], p = PR[i];
        u64 q = Q[i];
        u64 P = (u64)(((u128)(a0 % M) * q + Qp[i]) % M);        /* p_{L-1} mod M */
        u64 Dm = (u64)(D % M);
        u64 lhs = (u64)(((u128)P * P) % M);
        u64 rhs = (u64)(((u128)Dm * (u64)(((u128)q * q) % M)) % M);
        u64 nrm = (lhs + M - rhs) % M;                           /* p^2 - D q^2 mod M */
        u64 want = (L & 1) ? M - 1 : 1 % M;
        if (nrm != want) S->selfcheck = 0;
        int vq = val_res(q, p), vp = 0, v2 = 0;
        if (L & 1) { vp = val_res(P, p); v2 = (p == 2) ? 1 : 0; }
        int need_wide = (vq < 0 || vp < 0 || forcewide);
        int v = (vq < 0 || vp < 0) ? -1 : vq + vp + v2;
        if (need_wide) {
            u64 Wm = WMOD[i], wq, wqp;
            u64 L2 = modular_pass(D, a0, 1, &Wm, 1, &wq, &wqp, 0);
            if (L2 != L) die("wide pass: period mismatch");
            u64 wP = (u64)(((u128)(a0 % Wm) * wq + wqp) % Wm);
            u64 wl = (u64)(((u128)wP * wP) % Wm);
            u64 wr = (u64)(((u128)(u64)(D % Wm) * (u64)(((u128)wq * wq) % Wm)) % Wm);
            u64 wn = (wl + Wm - wr) % Wm;
            if (wn != ((L & 1) ? Wm - 1 : 1)) S->selfcheck = 0;
            if (wq % M != q || wP % M != P) die("wide pass disagrees with narrow pass");
            int wvq = val_res(wq, p), wvp = 0;
            if (L & 1) wvp = val_res(wP, p);
            int wv = (wvq < 0 || wvp < 0) ? -1 : wvq + wvp + v2;
            if (v >= 0 && wv != v) die("wide valuation disagrees with narrow valuation");
            v = wv;
            S->widened++;
        }
        if (v < 0) { S->sat++; S->val[i] = -1; }
        else { S->val[i] = v; S->log2S += v * LG[i]; }
    }
    return 1;
}

static const u64 SUBP[12] = {31, 97, 127, 191, 193, 223, 257, 353, 383, 449, 479, 577};

int main(int argc, char **argv) {
    init_primes();
    if (argc >= 3 && strcmp(argv[1], "-v") == 0) {
        u128 D = parse128(argv[2]);
        int fw = (argc >= 4);
        if (D >= ((u128)1 << 100)) die("D too large");
        u64 a0 = isqrt128(D);
        if ((u128)a0 * a0 == D) die("D is a square");
        smooth_t S;
        smooth_part(D, a0, &S, 0, fw);
        char b[64]; pr128(b, D);
        printf("V %s %llu %s ", b, (unsigned long long)S.L, S.odd ? "odd" : "even");
        if (S.sat) printf("SATURATED");
        else {
            int first = 1;
            for (int i = 0; i < NP; i++) if (S.val[i] > 0) {
                if (!first) printf("*");
                first = 0;
                if (S.val[i] == 1) printf("%llu", (unsigned long long)PR[i]);
                else printf("%llu^%d", (unsigned long long)PR[i], S.val[i]);
            }
            if (first) printf("1");
        }
        printf(" %s widened=%d\n", S.selfcheck ? "selfcheck=ok" : "selfcheck=FAIL", S.widened);
        return 0;
    }
    if (argc < 3) { fprintf(stderr, "usage: indep16 r mod [cap] | indep16 -v D [wide]\n"); return 1; }
    int r = atoi(argv[1]), md = atoi(argv[2]);
    u64 cap = (argc >= 4) ? strtoull(argv[3], 0, 10) : 0;
    u64 tot_steps = 0, maxL = 0; int ndead = 0, nsmall = 0, nund = 0, ncap = 0, cnt = 0;
    double maxS = 0.0;
    for (int s = 0; s < 4096; s++) {
        if (s % md != r) continue;
        u128 D = 2;
        for (int j = 0; j < 12; j++) if ((s >> j) & 1) D *= SUBP[j];
        char b[64]; pr128(b, D);
        u64 a0 = isqrt128(D);
        if ((u128)a0 * a0 == D) die("square D0");
        cnt++;
        u64 L = 0, nbig = 0; u128 qend = 0;
        if (exact_pass(D, a0, &L, &qend, &nbig)) {
            char qb[64]; pr128(qb, qend);
            printf("D %s L=%llu par=%s SMALL qend=%s\n", b, (unsigned long long)L, (L & 1) ? "odd" : "even", qb);
            nsmall++; tot_steps += L; fflush(stdout);
            continue;
        }
        smooth_t S;
        if (!smooth_part(D, a0, &S, cap, 0)) {
            printf("D %s CAP (period > %llu)\n", b, (unsigned long long)cap);
            ncap++; fflush(stdout);
            continue;
        }
        tot_steps += S.L; if (S.L > maxL) maxL = S.L;
        if (nbig > S.L - 1) die("phase-1 index beyond period end");
        /* Fibonacci bound: q_{L-1} >= F(L) >= phi^(L-2), log2(phi) > 0.6942 */
        double lbfib = 0.6942 * ((double)S.L - 2.0);
        double lb = 120.0;                          /* q_{L-1} >= q_nbig >= 2^120 exactly (phase 1) */
        const char *par = S.odd ? "odd(Y1=2*p*q)" : "even(Y1=q)";
        if (!S.selfcheck) {
            printf("D %s L=%llu par=%s UNDECIDED selfcheck-failed\n", b, (unsigned long long)S.L, par); nund++;
        } else if (S.sat) {
            printf("D %s L=%llu par=%s UNDECIDED saturated=%d\n", b, (unsigned long long)S.L, par, S.sat); nund++;
        } else if (S.log2S + 1.0 < lb) {
            printf("D %s L=%llu par=%s DEAD log2S=%.6f lb=%.1f lbfib=%.1f widened=%d\n", b,
                   (unsigned long long)S.L, par, S.log2S, lb, lbfib, S.widened);
            ndead++; if (S.log2S > maxS) maxS = S.log2S;
        } else {
            printf("D %s L=%llu par=%s UNDECIDED log2S=%.6f lb=%.1f lbfib=%.1f\n", b,
                   (unsigned long long)S.L, par, S.log2S, lb, lbfib); nund++;
        }
        fflush(stdout);
    }
    printf("T r=%d mod=%d count=%d dead=%d small=%d undecided=%d capped=%d steps=%llu maxL=%llu maxlog2S=%.6f flushes=%llu\n",
           r, md, cnt, ndead, nsmall, nund, ncap, (unsigned long long)tot_steps, (unsigned long long)maxL, maxS,
           (unsigned long long)g_flushes);
    return 0;
}
