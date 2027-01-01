# Kourovka 16 Problem 9 (claim)

For each integer $n\geq 0$, let $F_n$ be the free group on $n$ specified generators.
An element is a **palindrome** if its reduced word in those generators and their inverses
reads the same backwards, without inverting the letters. The **palindromic length** of
$g\in F_n$ is the least number of palindromes whose product in $F_n$ is $g$. This minimum
exists because each letter is a palindrome. The identity has length zero by the empty
product, including when $n=0$.

Kourovka 16.9 asks whether this length is computable. The claimed affirmative answer is that
for each $n$ there is an algorithm which, given any finite word in the generators and their
inverses, returns the palindromic length of the element it represents. The input need not be
reduced, and cancellation is allowed between the palindromic factors.

## Reported answer

The following report is not a checked proof of computability.

Claimed to hold (unrefereed): Yes, algorithm exists: Diekert-Frid-Natterer-Thumm arXiv:2610.14536 (human) plus
confirmed AI solution. Kourovka Notebook v50 (2 Nov 2026), Problem 16.9 marked solved: see note;
entry status dated 2026-10-20 cites the v48 (6 Oct) revision. This records external mathematics;
no external Lean proof was replayed or imported by this migration. Source: The Kourovka
Notebook, 21st edition, arXiv:1401.0300v50 (2 November 2026),
https://arxiv.org/abs/1401.0300v50. Moved from `OpenConjectures/GroupTheory/Kourovka16Problem9`.
