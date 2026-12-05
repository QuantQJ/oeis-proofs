# The first occurrence of five in A398602

Nadav Mizrahi asked for the first n at which the largest set of distinct positive integers containing n as its maximum, with every pair sum a perfect power, has size five. Mizrahi's published example has maximum 763442. The first occurrence is exactly **763442**, and there is exactly one five-element set with all entries at most this large. Its entries are 7442, 28658, 148583, 177458 and 763442. [Original question and witness](https://oeis.org/A398602) · [Related four-element sequence](https://oeis.org/A398800)

Put B = 763442. Generate the set of all powers a^e up to 2B, for a,e ≥ 2, by repeated integer multiplication. Distinct positive integers have sum at least 3, so conventions about the number 1 have no effect.

The first checker fixes the largest element n in increasing order. Its possible companions v are exactly s−n for powers n<s<2n. It constructs their adjacency lists in increasing order and visits every decreasing path of four distinct companions, retaining exactly those paths whose six pair sums are powers. It prints all such sets at the first successful n.

The independent checker fixes the sum and the gap of the two largest entries x>y. It loops over every perfect power s and every y with x=s−y≤B and 1≤y<x. For a third entry z<y, the two sums u=y+z and u+(x−y) must both be powers. A precomputed list of power pairs for each gap thus enumerates every possible z. The checker tests every triple of such z for its three remaining pair sums and prints all successes over the whole domain. Both programs print exactly the set above. A six-element set would yield six distinct five-element sets, so the maximum at the first successful index is exactly five.

Compile either .cpp file with clang++ -std=c++17 -O3 and run the resulting program with no arguments. The expected output is the single line below.

    7442 28658 148583 177458 763442

The published question and linked four-element entry credit the five-element example to the existing work. The result supported here is the exhaustive minimality and uniqueness calculation. A December 4 public search for the sequence identifier, the tuple and the smallest possible maximum found those examples and the open minimality question.
