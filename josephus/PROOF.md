# The two-direction Josephus problem: proofs of the eight recurrences and of the parity pattern

The game is from H. Matsui, T. Yamauchi, S. Tatsumi, T. Inoue, M. Naito, R. Miyadera, "Interesting Variants of the
Josephus Problem", RIMS Kokyuroku 1652 (2009), Section 3; JI(n) is OEIS A325594 and JI(n) mod 2 is A165556.
The eight recurrences are Theorem 2 there and Theorem 2.1 of M. Naito, T. Yamauchi, D. Minematsu, R. Miyadera,
"The Josephus Problem in Both Directions", Visual Mathematics 12(3), 2010
(http://www.mi.sanu.ac.rs/vismath/josehus2010/index.html); the parity pattern is Theorem 3.2 of the 2010 paper
and, in closed form, the formula conjectured by Velin Yanev in A165556. The papers argue from figures. This note
gives complete proofs from the definition: Sections 1-3 prove the recurrences, Section 4 the parity pattern.

Every displayed elimination order and end state was also checked against a Python port of the paper's program for
q = 1..150 (verify.py).

## 1. The game

n persons 1, 2, ..., n stand in a circle in clockwise order. Two processes eliminate persons alternately, process 1
first. Process 1 moves clockwise: it starts at person 1, skips one person and eliminates the next (so 2, 4, ...).
Process 2 moves counterclockwise: it starts at person n, skips one and eliminates the next (so n-1, n-3, ...).
JI(n) is the last person left.

Precise form (this is the program of Example 2 of the paper, whose lists p and q hold the persons alive, the front of
p being s1 and the end of q being s2). A state consists of the set of persons alive, in their cyclic order, a person
s1 (the one process 1 will skip next), a person s2 (the one process 2 will skip next), and whose turn it is.
For a person x alive, succ(x) and pred(x) are the next persons alive clockwise and counterclockwise.
- Start: everybody alive, s1 = 1, s2 = n, process 1 to move.
- Move of process 1: let e = succ(s1) and f = succ(e); eliminate e; s1 := f; if s2 was e then s2 := pred(e)
  (pred taken before e is removed).
- Move of process 2: let e = pred(s2) and f = pred(e); eliminate e; s2 := f; if s1 was e then s1 := succ(e).
- Stop when one person is left.

Marker form. Give each process a marker c1, c2 on a position of the circle (c1 = 1, c2 = n at the start), where
s1 is the first person alive at or after c1 clockwise and s2 the first person alive at or before c2
counterclockwise. A move of process 1 eliminates e = succ(s1) and sets c1 := e; a move of process 2 eliminates
e = pred(s2) and sets c2 := e. This is the same game: after process 1 eliminates e, the first person alive after e
is succ(e); and if the other process eliminates the person a marker points to, the first person alive from that
marker becomes the next one in the marker's direction, as in the rule above.

## 2. Reduction lemma

Let m >= 1 persons be alive at some moment.

(A) Suppose process 1 is to move, the persons alive are x_1, ..., x_m in clockwise order with x_1 = s1, and
s2 = x_m. Then the survivor is x_JI(m).

(B) Suppose process 2 is to move, the persons alive are y_1, ..., y_m in counterclockwise order with y_1 = s2, and
s1 = y_m. Then the survivor is y_JI(m).

Proof. The rules use only the cyclic order of the persons alive, s1, s2 and whose turn it is. (A): the map i -> x_i
carries the starting state of the game with m persons (cyclic order 1..m, s1 = 1, s2 = m, process 1 to move) to the
given state and respects succ and pred, hence every later move. (B): reflect the circle. The reflection exchanges
clockwise and counterclockwise, and the two move rules are mirror images of each other. Under i -> y_i the succ of
the game with m persons becomes pred here, its process 1 becomes process 2 here (to move, skipping y_1 = s2), and
its process 2 becomes process 1 here (skipping y_m = s1). So the given state is the image of the starting state of
the game with m persons, and every later move corresponds. QED

## 3. The eight cases

Let q >= 1 and n = 8q + r. In every case the play has three stages.

Stage 1 (the processes approach each other). P1(j) = 2j, with skip person 2j-1, whenever 4j <= n+2: before that
move process 2 has removed only persons >= n+3-2j > 2j. P2(j) = n+1-2j, with skip person n+2-2j, whenever 4j <= n:
before that move process 1 has removed only even persons <= 2j < n+1-2j. All ranges of j used below satisfy these.

Stage 2 (they have passed each other). Each process now travels through the arc the other one has thinned, where
every second person is left, so it eliminates every fourth position: process 1 goes up in steps of 4, process 2 goes
down in steps of 4. The moves do not interfere: in the marker form a move of process 1 depends only on c1 and on
which positions from c1 up to its victim are alive (and likewise for process 2, downwards). After stage 1,
c1 < c2; in stage 2 process 1 eliminates only persons > c2 and process 2 only persons < c1. So no stage-2 move of
one process changes anything the other looks at, and each proceeds as if the other stood still. (For odd r both
processes first skip the same middle person, which is never eliminated in stage 2.) The order of the moves of the
two processes matters only for stage 3, where it is stated.

Stage 3: at most one further move, across the point between n and 1 (none for r = 0, 5; by process 1 for
r = 1, 3, 4, 6; by process 2 for r = 2, 7).

For each r the list gives: the persons eliminated by each process in order, where its marker and skip person are
at the changes of stage, and the end state. "P1(k)" means the k-th move of process 1.

r = 0, n = 8q. P1(j) = 2j and P2(j) = 8q+1-2j for j = 1..2q (2j <= 4q < 4q+1 <= 8q+1-2j). Alive: odd numbers
1..4q-1 and even numbers 4q+2..8q. Process 1: c1 = 4q, s1 = 4q+2 (4q+1 is gone), eliminates 4q+4, 4q+8, ..., 8q
(q moves). Process 2: c2 = 4q+1, s2 = 4q-1, eliminates 4q-3, 4q-7, ..., 1 (q moves). Now 6q are gone, process 1
is to move, alive: 3, 7, ..., 4q-1, 4q+2, 4q+6, ..., 8q-2. c1 = 8q so s1 = 3 (1 is gone); c2 = 1 so s2 = 8q-2
(8q is gone). By (A) with x_i = 4i-1 (i <= q), x_i = 4i-2 (i >= q+1):
JI(8q) = 4a - 1 - [a/(q+1)], a = JI(2q).

r = 1, n = 8q+1. P1(j) = 2j, P2(j) = 8q+2-2j, j = 1..2q. Alive: all odd numbers 1..8q+1. Process 1: c1 = 4q,
s1 = 4q+1, eliminates 4q+3, 4q+7, ..., 8q-1 (q moves). Process 2: c2 = 4q+2, s2 = 4q+1, eliminates 4q-1, 4q-5,
..., 3 (q moves). Then P1(3q+1): c1 = 8q-1, s1 = 8q+1, eliminates succ = 1. Now 6q+1 are gone, process 2 is to
move, alive: 5, 9, ..., 8q+1. c2 = 3 so s2 = 8q+1 (1 is gone); c1 = 1 so s1 = 5. By (B) with y_i = 8q+5-4i:
JI(8q+1) = 8q + 5 - 4a.

r = 2, n = 8q+2. P1(j) = 2j for j = 1..2q+1, P2(j) = 8q+3-2j for j = 1..2q; P1(2q+1) = 4q+2 comes after
P2(2q) = 4q+3, with s1 = 4q+1. Alive: odd numbers 1..4q+1, even numbers 4q+4..8q+2. Process 2: c2 = 4q+3,
s2 = 4q+1 (4q+2 is gone), eliminates 4q-1, 4q-5, ..., 3 (q moves). Process 1: c1 = 4q+2, s1 = 4q+4, eliminates
4q+6, 4q+10, ..., 8q+2 (q moves). Then P2(3q+1): c2 = 3, s2 = 1, eliminates pred(1) = 8q (8q+2 and 8q+1 are
gone; for q = 1 this is the person 8 = 4q+4). Now 6q+2 are gone, process 1 is to move, alive: 1, 5, ..., 4q+1,
4q+4, 4q+8, ..., 8q-4. c1 = 8q+2 so s1 = 1; c2 = 8q so s2 = 8q-4 (for q = 1: s2 = 5). By (A) with x_i = 4i-3
(i <= q+1), x_i = 4i-4 (i >= q+2):
JI(8q+2) = 4a - 3 - [a/(q+2)].

r = 3, n = 8q+3. P1(j) = 2j for j = 1..2q+1, P2(j) = 8q+4-2j for j = 1..2q. Alive: all odd numbers 1..8q+3.
Process 2: c2 = 4q+4, s2 = 4q+3, eliminates 4q+1, 4q-3, ..., 1 (q+1 moves). Process 1: c1 = 4q+2, s1 = 4q+3,
eliminates 4q+5, 4q+9, ..., 8q+1 (q moves). Order: P2(2q+1+j), P1(2q+2+j) for j = 0..q-1, then P2(3q+1) = 1, then
P1(3q+2): c1 = 8q+1, s1 = 8q+3, eliminates succ = 3 (1 is gone). Now 6q+3 are gone, process 2 is to move, alive:
7, 11, ..., 8q+3. c2 = 1 so s2 = 8q+3; c1 = 3 so s1 = 7. By (B) with y_i = 8q+7-4i:
JI(8q+3) = 8q + 7 - 4a.

r = 4, n = 8q+4. P1(j) = 2j, P2(j) = 8q+5-2j, j = 1..2q+1. Alive: odd numbers 1..4q+1, even numbers 4q+4..8q+4.
Process 1: c1 = 4q+2, s1 = 4q+4, eliminates 4q+6, ..., 8q+2 (q moves). Process 2: c2 = 4q+3, s2 = 4q+1,
eliminates 4q-1, ..., 3 (q moves). Then P1(3q+2): c1 = 8q+2, s1 = 8q+4, eliminates succ = 1. Now 6q+3 are gone,
process 2 is to move, alive: 5, 9, ..., 4q+1, 4q+4, 4q+8, ..., 8q+4. c2 = 3 so s2 = 8q+4 (1 is gone); c1 = 1 so
s1 = 5. By (B) with y_i = 8q+8-4i (i <= q+1), y_i = 8q+9-4i (i >= q+2):
JI(8q+4) = 8q + 8 - 4b + [b/(q+2)], b = JI(2q+1).

r = 5, n = 8q+5. P1(j) = 2j, P2(j) = 8q+6-2j, j = 1..2q+1. Alive: all odd numbers 1..8q+5. Process 1: c1 = 4q+2,
s1 = 4q+3, eliminates 4q+5, 4q+9, ..., 8q+5 (q+1 moves). Process 2: c2 = 4q+4, s2 = 4q+3, eliminates 4q+1, 4q-3,
..., 1 (q+1 moves). Now 6q+4 are gone, process 1 is to move, alive: 3, 7, ..., 8q+3. c1 = 8q+5 so s1 = 3 (1 is
gone); c2 = 1 so s2 = 8q+3. By (A) with x_i = 4i-1:
JI(8q+5) = 4b - 1.

r = 6, n = 8q+6. P1(j) = 2j for j = 1..2q+2, P2(j) = 8q+7-2j for j = 1..2q+1; P1(2q+2) = 4q+4 comes after
P2(2q+1) = 4q+5, with s1 = 4q+3. Alive: odd numbers 1..4q+3, even numbers 4q+6..8q+6. Process 2: c2 = 4q+5,
s2 = 4q+3 (4q+4 is gone), eliminates 4q+1, 4q-3, ..., 1 (q+1 moves). Process 1: c1 = 4q+4, s1 = 4q+6, eliminates
4q+8, ..., 8q+4 (q moves). Order: P2(2q+2+j), P1(2q+3+j) for j = 0..q-1, then P2(3q+2) = 1, then P1(3q+3):
c1 = 8q+4, s1 = 8q+6, eliminates succ = 3 (1 is gone). Now 6q+5 are gone, process 2 is to move, alive: 7, 11, ...,
4q+3, 4q+6, 4q+10, ..., 8q+6. c2 = 1 so s2 = 8q+6; c1 = 3 so s1 = 7. By (B) with y_i = 8q+10-4i (i <= q+1),
y_i = 8q+11-4i (i >= q+2):
JI(8q+6) = 8q + 10 - 4b + [b/(q+2)].

r = 7, n = 8q+7. P1(j) = 2j for j = 1..2q+2, P2(j) = 8q+8-2j for j = 1..2q+1. Alive: all odd numbers 1..8q+7.
Process 2: c2 = 4q+6, s2 = 4q+5, eliminates 4q+3, 4q-1, ..., 3 (q+1 moves). Process 1: c1 = 4q+4, s1 = 4q+5,
eliminates 4q+7, 4q+11, ..., 8q+7 (q+1 moves). Then P2(3q+3): c2 = 3, s2 = 1, eliminates pred(1) = 8q+5 (8q+7 is
gone). Now 6q+6 are gone, process 1 is to move, alive: 1, 5, ..., 8q+1. c1 = 8q+7 so s1 = 1; c2 = 8q+5 so
s2 = 8q+1. By (A) with x_i = 4i-3:
JI(8q+7) = 4b - 3.

In stage 2 of each case the persons alive in the arc a process travels through are exactly those left by stage 1,
so "skip one, eliminate the next" removes every second survivor as listed. The floor terms are the two branches of the labelling, since 1 <= a <= 2q < 2(q+1)
and 1 <= b <= 2q+1 < 2(q+2).

## 4. The parity pattern

With JI(1..7) = 1, 1, 3, 4, 3, 6, 1 (direct play for n >= 2; JI(1) = 1 by convention), Sections 2 and 3 give the
eight recurrences for all n >= 8.

Theorem. JI(n) is odd when floor(log_2(n+1)) is odd, and JI(n) = n (mod 2) when it is even.

Proof. Let M(n) = ceiling(log_2(n+1)) - 1. Claim S(n): 1 <= JI(n) <= n, and
  M(n) odd:  JI(n) is odd;      JI(2q) <= q   (n = 2q),   JI(2q+1) >= q+2 (n = 2q+1);
  M(n) even: JI(n) = n (mod 2); JI(2q) >= q+2 (n = 2q),   JI(2q+1) <= q+1 (n = 2q+1).
S(n) holds for n = 1..7. For n = 8q + r >= 8 the recurrences use a = JI(2q) (r < 4) or b = JI(2q+1) (r >= 4), and
M(n) = M(2q) + 2, resp. M(2q+1) + 2, since n+1 lies in (4*2q, 4(2q+1)], resp. (4(2q+1), 4(2q+2)].
M odd: a <= q, so [a/(q+1)] = [a/(q+2)] = 0, and q+2 <= b <= 2q+1, so [b/(q+2)] = 1; the eight values
4a-1, 8q+5-4a, 4a-3, 8q+7-4a, 8q+9-4b, 4b-1, 8q+11-4b, 4b-3 are odd and satisfy the bounds
(<= 4q, >= 4q+2, <= 4q+1, >= 4q+3, <= 4q+2, >= 4q+4, <= 4q+3, >= 4q+5).
M even: q+2 <= a <= 2q, so both floors are 1, and b <= q+1, so [b/(q+2)] = 0; the values 4a-2, 8q+5-4a, 4a-4,
8q+7-4a, 8q+8-4b, 4b-1, 8q+10-4b, 4b-3 have the parity of r and satisfy the bounds
(>= 4q+2, <= 4q+1, >= 4q+3, <= 4q+2, >= 4q+4, <= 4q+3, >= 4q+5, <= 4q+4).
Finally M(n) = floor(log_2(n+1)) unless n+1 is a power of 2; then n is odd and both rules give JI(n) odd. QED

This is the pattern {1,1}, {1,0,1,0}, {1 x 8}, {1,0 x 8}, ... . The 2010 paper states it with floor(log_2 n); the
two forms differ only when n+1 is a power of 2, where n is odd and both say "odd".

## 5. Checks (verify.py)

- the state form of Section 1 gives the same elimination order as the paper's list program for n < 400;
- for q = 1..150 and all r: the elimination order of each process, the persons alive at the end, s1, s2 and the
  labelling are exactly as stated in Section 3;
- the eight formulas agree with the game for n = 8..1299.
