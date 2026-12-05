# First power-of-two return times for Conway's PIGAME

M. F. Hasler explicitly asks at which index 16 first occurs in the trajectory starting at 4. The exact index below is a finite sum of double factorials. It does not require iterating FRACTRAN or evaluating earlier sequence entries. For the related trajectory starting at 2, the full index is the 28,489-digit integer in A399512-index.txt. [A399514](https://oeis.org/A399514) · [A399512](https://oeis.org/A399512) · [Forty fractions in A395539](https://oeis.org/A395539) · [Conway's original program](https://doi.org/10.1007/978-1-4612-4808-8_2)

## Exact answer

For the starting value 4 put

    T = 41538374868278621028243970633759695
    N = 10384593717069655257060992658440188
    D = 200.

For the starting value 2 use T=32652, N=8188 and D=20. For even h from 2 to N define

    B_h = ((N−1)!!/(h−1)!!)^2
    D_h = D × (N!!/h!!) × ((N−2)!!/(h−2)!!)
    B_(h−1) = h × D_h
    D_(h−1) = (h−1) × B_h.

Use 0!! = 1. With Q = floor(B_1/D_1), the first positive return index is the following integer.

    T + sum_{h=2}^N [(4+6h)D_h + (4h−1)B_h + 4]
      + 8D_1 + 1 + 2B_1 + Q(3+2D_1) + D_1 + 2 + floor(Q/10).

Conway's digit theorem identifies the returned power as 16 from 4 and 2 from 2. The computation here determines its position. The larger index is supplied in exact symbolic form. Its decimal expansion has not been computed.

## Proof by counting the ordered fraction transitions

Use registers a,b,c,d,e for the exponents of 2,3,5,7,11. Write the control prime separately. At the initial power the first step introduces control 89. The following reductions follow by factoring the forty fractions in their published order. Each cost counts individual fraction applications.

* At control 89 with e=0, each unit of c costs two steps through 47 and gives one unit of e. The last visit adds another unit of e, adds two units of d, sets c=2, and reaches 19 via 17. The total cost is 2c+3.
* At 19 every unit of e moves through 17 in two steps and adds two to c. If b>0, subtract one from b and return to 89 in one step. Otherwise if a>0, subtract one from a, pass through 13, and convert d to 5d units of b through 59. Return to 19 at an additional cost 3+2d. Otherwise reach 23 via 83 and 37 in three steps, adding one to b. These reductions give the displayed T,N,D at the first entry to 23, with registers (0,1,N,D,0). The function setup in indices.py evaluates this short initial computation.
* Start at control 23 with (0,b,h,d,0). Each unit of d passes through 29 and 71, moving h copies of 5 into copies of 2 and 11, and through 73 back to 23, where the copies of 2 return to 5. This costs 4+4h per unit of d and leaves e=hd. For h>=2, 23 goes through 79 to 61 in two steps, leaving h−1 copies of 5. At 61 each unit of b passes through 31 and 67, adding h−1 units of d and restoring the 5-register through 79. This costs 3+4(h−1) per unit of b. Then 61 goes to 37, where each unit of e adds a unit of b in two steps through 83, and 37 returns to 23. The new b,d are hd,(h−1)b. The total cost is (4+6h)d+(4h−1)b+4. Applying the register recurrence twice proves the double-factorial formulas.
* At h=1 the first conversion costs 8d and a single transition moves from 23 to 41, leaving (0,b,0,0,d). While b>0, a pair of steps through 97 transfers a unit of e to the 7-register and removes one unit of b. Whenever e becomes zero, the excursion through 43 and 53 restores all d units to e and increments a at cost 3+2d. There are exactly floor(b/d) restorations, including a final restoration if d divides b. The remaining 41 step leaves control 97 present, and the ordered rules clear the d remaining factors of 7 and 11 in aggregate, remove groups of ten factors of 2, and finally remove 97. This costs d+2+floor(Q/10) after the transfers and restorations. No earlier state is a power of two because the control prime is present throughout. The final exponent is Q mod 10.

Run python3 indices.py and python3 literal_check.py. The literal checker uses ordered integer divisions on the original forty fractions, replays both tractable initialization segments and the published 776-step baseline, and checks the loop and terminal counts over a grid of registers. The algebra above proves those counts for unbounded registers.

Hasler's published program and Conway's digit theorem predate this calculation. The December 4 source and literature search located their prediction of the returned power and Hasler's checkpoints, with the index explicitly requested in A399514.
