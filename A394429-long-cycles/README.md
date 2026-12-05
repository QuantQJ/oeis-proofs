# Infinite cycle families of lengths 7 through 11 for OEIS A394429

**There are infinitely many cycles of each exact length 7, 8, 9, 10 and 11.** Nicolas Bělohoubek constructed cycles of lengths 2 through 6 and explicitly asked if longer cycles exist. The single seven-cycle below already answers his question. The construction uses his first-and-last-digit method. Searches by sequence, digit map, author and longer-cycle question located his constructions through six. [OEIS A394429](https://oeis.org/A394429) · [Bělohoubek’s constructions](https://oeis.org/A394429/a394429.txt)

For a number $x$ with first decimal digit $a$ and last digit $b$, the map is $F(x)=a$ times the number with its first digit deleted, plus $b$ times the number with its last digit deleted. Put $T=10^E$. Each witness begins at $x=(L T+C)/D$. Every orbit point starts with 1. The digit string in the table gives the last digits in cyclic order.

| Exact length | Last-digit string | E | D | L | C |
|---:|:---|---:|---:|---:|---:|
| 7 | 6666888 | 74662 | 2907859 | 4689140 | 18202154 |
| 8 | 44688488 | 619983 | 17612759 | 35106460 | 96716086 |
| 9 | 446888666 | 1586745 | 144360091 | 284213165 | 800145314 |
| 10 | 4468684888 | 45724842 | 1286478023 | 2569408870 | 6992881942 |
| 11 | 44686688488 | 1078197968 | 10321121059 | 20622583460 | 55792174286 |

## Proof

Suppose $T\le x<2T$ and the last digit is an even $b$. Since $F(x)=(x-T)+b(x-b)/10$, the update obeys

$$
5F(x)=(5+b/2)x-5T-b^2/2.
$$

For a cyclic word $b_0,\ldots,b_{m-1}$, initialize $(A,L,C,K)=(1,0,0,1)$. For each letter $b$, put $h=5+b/2$ and replace this tuple by $(hA,hL+5K,hC+(b^2/2)K,5K)$. The composed affine branch is $x\mapsto (Ax-LT-C)/K$, so its fixed point is $(LT+C)/(A-K)$. Define $D=A-K$. Applying this formula to every cyclic shift gives candidate points $x_i=(L_i T+C_i)/D$ with the same denominator $D$.

The finite certificate checks four conditions for each phase. First, $D\le L_i<2D$ and $0\le C_i<T$ give $T\le x_i<2T$. Second, the congruence $L_i 10^E+C_i\equiv D b_i\pmod {10D}$ proves both integrality and the required last digit. Third, the affine equation above holds from phase $i$ to phase $i+1$, including the last transition back to the start. Fourth, every nontrivial rotation changes the digit word. An earlier return would fix the word under such a rotation. This proves the asserted exact periods.

In every row $\gcd(D,10)=1$. If $t$ is any positive multiplicative order of 10 modulo $D$, then $10^{E+jt}\equiv 10^E\pmod D$ for all $j\ge0$. Both powers are also zero modulo 10, so the same congruence holds modulo $10D$. The leading-digit bounds persist as $E$ increases. These exponents give cycles of different decimal lengths and therefore infinitely many distinct cycles for each row.

Run `python3 verify.py` to replay the certificate with standard-library integer arithmetic. For the seven-cycle it also expands all seven 74,663-digit values, verifies that they are distinct, and applies the original digit deletion rule directly. For the four larger periods the coefficient and modular checks establish the cycle without writing out its decimal expansion.

The [period-12 proof](PERIOD-12.md) gives the next consecutive length. The [single-8 criterion](ONE-EIGHT.md) gives infinite families of exact periods 14, 17, 21 and 26 from one congruence.
