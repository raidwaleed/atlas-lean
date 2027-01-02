# Merge weights in creation order for two-queue Huffman coding

Let $n\ge 1$ and run [Van Leeuwen's two-queue construction](two-queue-huffman-construction.md)
on a list of $n$ nonnegative real weights in nondecreasing order. Record the total weight $s_j$ of each fork
when it is created, numbering the merges from $1$ to $n-1$. Then $s_i\le s_j$ for
$1\le i < j\le n-1$, even if the earlier fork has left the queue before the later
one is created. For $n=1$ or $n=2$ there is no pair to compare.

## Proof sketch

The leaf queue remains sorted as leaves are removed, and the pending forks are
sorted after every step. Thus each of the two removals selects a lightest tree
among those present. If their weights are $x\le y$, every remaining tree weighs
at least $y$, and so does the fork of weight $x+y$ since $x\ge 0$. If another
merge follows, its two weights are therefore at least $x$ and $y$, respectively.
Comparing successive sums gives the claim.

## Depends on

- [Van Leeuwen's two-queue Huffman construction: trees and instruction counts](two-queue-huffman-construction.md) — the algorithm used in the statement.
- [Huffman weight tree](../../../InformationTheory/source-coding/huffman-coding/huffman-weight-tree.md)
- [Total leaf weight of a Huffman weight tree](../../../InformationTheory/source-coding/huffman-coding/total-weight-2.md)

## Proof depends on

- [Van Leeuwen's two-queue Huffman construction: trees and instruction counts](two-queue-huffman-construction.md) — the order of the pending forks for real weights.

## Sources

- J. van Leeuwen, "On the Construction of Huffman Trees", Automata, Languages and Programming (ICALP 1976), Edinburgh University Press, 1976.
- D. A. Huffman, "A Method for the Construction of Minimum-Redundancy Codes", Proceedings of the IRE 40(9), 1952.
