# The two divisor-power conditions in A394725 are incomparable

Leo Hennig asks whether changing the target from 2k to k² gives the same sequence and suggests that the latter might be a subsequence. Each inclusion has a counterexample. [OEIS question](https://oeis.org/A394725)

* **22 belongs only to the 2k sequence.** Its proper divisors are 1, 2, 11 and 1+32+11=44. To sum to 484, the power of 11 must be 11 or 121, leaving 472 or 362 for the power of two. Both lie strictly between 256 and 512.
* **80 belongs only to the k² sequence.** In the order of the proper divisors 1,2,4,5,8,10,16,20,40 the chosen powers are 1,256,16,5,4096,10,16,400,1600. Their sum is 6400. The unpowered divisors sum to 106. To reach 160 the required increase is 54. Any divisor at least 8 increases by at least 56 on squaring, so only 2, 4 and 5 can change. Their possible increments up to 54 are respectively {0,2,6,14,30}, {0,12}, {0,20}. The remaining amount for the power of two must therefore be one of 54,42,34,22. None is available.

Amiram Eldar's existing 2k table includes 22 and skips 80. Its entries alone do not decide the k² condition. The two explicit representations and exclusions answer Hennig's question. Public searches using the identifiers, both witnesses and both target formulations found Hennig's question with no posted resolution in the sources examined.

Run python3 verify.py for an independent exact include-one-power-per-divisor enumeration.
