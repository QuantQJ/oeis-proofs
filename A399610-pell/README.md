# Infinitely many A399610 terms with composite neighbors

Write d(n) for the largest proper divisor of n. Patrick Kitabgi asks whether there are infinitely many k for which d(k−1)+d(k) and d(k)+d(k+1) are both squares. The entry records Hugo Pfoertner's example 29,057,286 with composite successor and asks for more. [A399610, source](https://github.com/oeis/oeisdata/blob/69300b2bf22e51f574b763b527edd1b8f7a8fde7/seq/A399/A399610.seq)

**Theorem.** There are arbitrarily large such k with both k−1 and k+1 composite.

**Proof.** Put k=210t+6, where t is a nonnegative integer. The least prime divisors of k−1,k,k+1 are respectively 5,2,7, as reduction modulo 2,3,5,7 shows. The corresponding largest proper divisors are 42t+1, 105t+3 and 30t+1. The two required sums are therefore 147t+4 and 135t+4.

Starting with (t,a,b)=(0,2,2), preserve a²=147t+4 and b²=135t+4 by setting

    A = 51841a + 54096b
    B = 49680a + 51841b
    H = 18282240a² + 38154976ab + 19907328b²
    T = t + H.

Expanding gives A²−a²=147H and B²−b²=135H. All coefficients are positive, so (T,A,B) is another solution with T>t. Iterating gives unbounded positive t. For each such t, k−1=5(42t+1) and k+1=7(30t+1) both have two nontrivial factors. This proves both conclusions. The first positive iterate yields k=64,129,416,966 and square roots 211,874 and 203,042.

For the origin of the recurrence, eliminating t gives 49b²−45a²=16. Multiply 7b+3a√5 by the norm-one unit (9+4√5)⁴=51841+23184√5 and compare coefficients.

## Formal verification

`ProperNeighborSquares.v` defines the largest proper divisor by its universal maximality property, defines the sequence condition using both squares, and proves the stated unboundedness theorem. From a clean directory containing the source, run

    rocq compile ProperNeighborSquares.v
    rocqchk -silent ProperNeighborSquares

Rocq 9.1.1 reports “Closed under the global context” for the final theorem.

## Attribution and literature check

Kitabgi introduced the sequence, and Pfoertner supplied the earlier composite-successor example. The primary record still poses the two questions. Searches for the identifier with Pell, the sequence description, and prior local proof files did not locate this infinitude result on 2026-12-04. These searches do not establish priority.
