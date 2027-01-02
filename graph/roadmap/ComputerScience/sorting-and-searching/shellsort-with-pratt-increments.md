# Shellsort with the increments $2^p 3^q$ makes $O(n \log^2 n)$ comparisons

Let $a_0, \dots, a_{n-1}$ be a sequence of $n \ge 2$ elements of a totally ordered set. For an integer $h \ge 1$, the pass with increment $h$ treats the indices $i = h, h + 1, \dots, n - 1$ in this order: it compares the element at index $i$ with the element $h$ places before it, exchanges the two if the earlier one is larger, and goes on in the same way with the moved element from its new index, until no exchange is made or there is no element $h$ places before.

Carry out the passes whose increments are the integers $h = 2^p 3^q < n$, with integers $p, q \ge 0$, in decreasing order of $h$. Then the sequence is sorted at the end, and the number of comparisons is at most

$$2 n \, (1 + \log_2 n)(1 + \log_3 n) .$$

## Expansion

When the pass with increment $h$ begins, every element is at least as large as the elements $2h$ and $3h$ places before it, because these two increments have been used already, or are at least $n$, and because later passes keep what the earlier ones have achieved. Every integer $m \ge 2$ is a sum of twos and threes, so an element can be smaller only than the element $h$ places before it, among the elements $h, 2h, 3h, \dots$ places before it. When the pass treats an index, the elements before it in steps of $h$ are already in order, so the one larger element, if there is one, stands directly before it. Each index therefore costs at most two comparisons in each pass. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Pratt's thesis for the bound for the increments $2^p 3^q$, compare the statement with it and give the place.

## Depends on

None.

## Proof depends on

- [An $h$-sorted sequence stays $h$-sorted when it is $k$-sorted](sorting-in-steps-preserves-other-steps.md)

## Sources

- V. R. Pratt, *Shellsort and Sorting Networks*, PhD thesis, Stanford University, 1972 (not read; unverified).
- D. E. Knuth, *The Art of Computer Programming*, Volume 3: *Sorting and Searching*, second edition, Addison-Wesley, 1998 (not read; unverified).
