# The record positions of A400252

Antti Karttunen asks whether the record positions in A400252 are the powers of 2 or 3 with 3 and 9 removed. [Original question](https://github.com/oeis/oeisdata/blob/69300b2bf22e51f574b763b527edd1b8f7a8fde7/seq/A400/A400252.seq)

**Theorem.** The strict record positions are 1, every positive power of 2, and every power 3ʳ with r≥3. Index 1 is a record by convention.

**Proof.** Write a(n)=v₂(A380459(n)). By the defining product for A380459, its valuation is the sum over d|n of A349394(d) times v₂(A276086(n/d)). The primorial-base expansion gives v₂(A276086(x)) = x mod 2, since the first digit has radix 2. The weight A349394(d) vanishes except at prime powers pʲ, where it equals pʲ⁻¹. [Product definition](https://oeis.org/A380459) · [Primorial-base exponential](https://oeis.org/A276086) · [Prime-power weight](https://oeis.org/A349394)

If n is even, only d=2ᵛ, with v=v₂(n), contributes, whence a(n)=2ᵛ⁻¹. If n is odd, every prime-power divisor contributes. Consequently

    a(n) = sum over pᵉ exactly dividing n of (pᵉ−1)/(p−1)   (n odd).

For odd prime powers x=pᵉ the summand is at most (x−1)/2. More generally, summing x−1 over distinct prime-power components never exceeds their product minus one, as (x−1)+(z−1)≤xz−1. In particular a(n)≤(n−1)/2 for odd n, while a(n)≤n/2 for even n, with equality in the even case exactly at powers of 2.

If odd n has a prime divisor ≥5, write n=uv with u the entire 3-part (possibly 1) and v>1 coprime to 3. The aggregate contribution from v is at most (v−1)/4, since every prime factor is at least 5. Thus

    4a(n) ≤ 2(u−1)+(v−1) ≤ uv−1 = n−1,

where the last difference equals (u−1)(v−2). For the largest power of two h<n we have 2h>n, hence a(h)=h/2>n/4. Such n cannot be a record. Every even n which is not a power of 2 ties the earlier index 2ᵛ. At a power of two h≥2 the value h/2 exceeds every earlier value by the universal half bound.

It remains to consider n=3ʳ, r≥1. Its value (n−1)/2 exceeds a(m) for m≤n−2. The even predecessor n−1 can tie precisely when it is a power of 2. For odd r, 3ʳ−1≡2 (mod 8), so it can be a power of 2 only when 3ʳ=3. For even r, write 3ʳ−1=(3ʳ⁄²−1)(3ʳ⁄²+1). If this is a power of 2 then its two factors are powers of 2 differing by two; they must be 2 and 4. This gives 3ʳ=9 and completes the proof.

## Independent finite check

Run `gp -fq check.gp`. The script evaluates the sequence through the 2-adic valuation of its defining divisor product, independently checks the closed factorization formula, and compares the exact list of strict records through 19,683 against the theorem. The argument above covers every positive index.

## Prior work

Karttunen authored the sequence and posed the record question. The component formulas from A276086 and A349394 are used with credit above. Searches for the exact identifier and record-position formulation, including trureturing, Left to Solve and three local proof trees, did not locate an existing solution on 2026-12-04. This result carries no claim of publication priority.
