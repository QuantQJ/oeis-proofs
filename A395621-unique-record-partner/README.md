# Uniqueness of the record partner in A395621

**Every record-setting index in A395621 has exactly one partner which improves the previous record.** This answers M. F. Hasler's question. In particular, if the search encounters a record while increasing the smaller radicand, it can move to the next larger radicand immediately.

Write $d(k,m)$ for the distance of $\sqrt{k}+\sqrt{m}$ to the nearest integer, with positive nonsquares $m<k$. At a given $k$, compare every $m$ to the best distance attained by *any* pair with larger radicand strictly below $k$. Hasler introduced the entry, David A. Corneth supplied additional terms, and the entry already gives the near-integer construction using $r^2-1,r^2+1$. Angluin and Eisenstat’s separation bound for two square roots concerns how small a single distance can be. The result below controls the number of challengers at the same $k$. Searches of the primary entry, its linked sequences, and literature by statement and identifier on December 4, 2026 found no published answer to this uniqueness question. [A395621](https://oeis.org/A395621) · [A395624](https://oeis.org/A395624) · [Steinerberger, *Sums of square roots that are close to an integer*, introduction](https://arxiv.org/abs/2401.10152)

## An earlier pair supplies a uniform threshold

Let $k\ge1600$ be nonsquare and write $s=\sqrt{k}$. Take $r=\lfloor\sqrt{k-2}\rfloor$. The positive nonsquares $r^2-1,r^2+1$ have larger radicand strictly below $k$. For $f(t)=\sqrt{r^2+t}$, the second-order difference identity gives

$$
0<2r-\sqrt{r^2-1}-\sqrt{r^2+1}
=\int_{-1}^1 (1-|t|)(-f''(t))\,dt
\le \frac{1}{4(r^2-1)^{3/2}} .
$$

Here $r>s-2$ because $\sqrt{k-2}>s-1$, and $\sqrt{r^2-1}>r-1>s-3\ge37s/40$. Since $4(37/40)^3>3$, the distance for this earlier pair is less than $1/(3s^3)$. Every challenger at $k$ must therefore have error $\delta<1/(3s^3)$.

## A challenger determines a unique integer denominator

Let $a$ be the nearest integer to $s+\sqrt m$. We have $s<a<2s$. The lower inequality uses $\sqrt m>1$ and $\delta<1$. For the upper inequality observe that $s-\sqrt m=(k-m)/(s+\sqrt m)>1/(2s)>\delta$.

Put $t=a^2+k-m$. Factoring the difference of squares gives

$$
|t-2as|=|(a-s)^2-m|=\delta\,(a-s+\sqrt m)< a\delta .
$$

Thus $|t/a-2s|<\delta$. For two challengers with fractions $t/a$ and $t'/a'$, their integer cross-difference satisfies

$$
|ta'-t'a|<aa'\frac{2}{3s^3}<\frac{8}{3s}<1.
$$

Their fractions coincide. Write that fraction in lowest terms as $u/v$. It is positive and less than $3s$. Since $k$ is nonsquare, $u^2-4kv^2$ is a nonzero integer. Consequently

$$
\frac{1}{3s^3}>
\left|\frac{u}{v}-2s\right|
=\frac{|u^2-4kv^2|}{v^2(u/v+2s)}>
\frac{1}{5sv^2}.
$$

It follows that $v^2>3s^2/5$, hence $v>2s/3$. Both $a$ and $a'$ are multiples of $v$ in $(s,2s)$. If $v>s$, only $v$ itself can be such a multiple. If $2s/3<v\le s$, only $2v$ can be. Thus $a=a'$, forcing $t=t'$ and $m=m'$.

## The finite initial range

Run `python3 verify_small.py` to check all nonsquare pairs with $k<1600$ using integer arithmetic. With $Q=2^{64}$, the program encloses each $Q\sqrt{n}$ between its integer square root approximation and that approximation plus one. It checks that every comparison with the previous record is decided by disjoint bounds (allowing weak separation for a nonchallenger) and counts **all** challengers before updating the record. There are 21 record indices in the finite range, each with exactly one challenger. Together with the argument for $k\ge1600$, this proves the assertion for the whole sequence.
