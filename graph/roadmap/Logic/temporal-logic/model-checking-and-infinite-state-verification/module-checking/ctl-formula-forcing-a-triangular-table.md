# A CTL formula that forces a triangular table

There is an algorithm that constructs from a [triangular rule](triangular-rule.md) $\mathcal N$ with set of letters $\Lambda$ a formula $\psi_{\mathcal N}$ of the fragment $\mathrm{CTL}(\mathbf{EF}, \mathbf{EX}, \mathbf{AG}, \mathbf{AX})$ such that the following are equivalent for the [open pushdown system](pushdown-system-reading-rows-from-its-stack.md) $\mathcal S_\Lambda$:

1. some strategy tree of the module $\mathcal M_{\mathcal S_\Lambda}$ satisfies $\psi_{\mathcal N}$;
2. the [table](triangular-tables-with-a-left-marker-and-right-blanks.md) of $\mathcal N$ [avoids](avoidance-of-forbidden-letters-in-a-triangular-table.md) the forbidden letters.

## Depends on

- [Module checking](module-checking.md)
- [CTL formulas](../../computation-tree-logic/formula.md)
- [Triangular rule with a left marker and a blank](triangular-rule.md)
- [Triangular tables with a left marker and right blanks](triangular-tables-with-a-left-marker-and-right-blanks.md)
- [Avoidance of forbidden letters in a triangular table](avoidance-of-forbidden-letters-in-a-triangular-table.md)
- [An open pushdown system that reads rows of letters from its stack](pushdown-system-reading-rows-from-its-stack.md)

## Proof depends on

- [Strategy trees of the row-reading pushdown system encode triangles of letters](strategy-trees-encode-triangles-of-letters.md)
- [Padding, last entries and avoidance of a triangular table](padding-last-entries-and-avoidance-of-a-triangular-table.md)
- [Characterization of $\mathsf{AX}$](../../computation-tree-logic/forall-next-iff.md), [$\mathrm{AG}$ holds iff every reachable state satisfies the formula](../../computation-tree-logic/forall-globally-iff-reachable.md) and [$\mathsf{EF}$ means reachability](../../computation-tree-logic/exists-finally-iff-reachable.md), for the meaning of the parts of the formula on a strategy tree

## Expansion

The formula is the conjunction of the condition $\chi_\Lambda$ of the page on strategy trees with four parts: the first row, the last letter of each row, the letter at a marked position as a function of the three letters around this position in the row before, and the absence of forbidden letters. The proof of what each part says about the triangle of a strategy tree uses only the pages listed above, so no further steps need pages. It remains to compare the construction with Section 4.1 of the paper cited below.

## Sources

- L. Bozzelli, *New results on pushdown module checking with imperfect information*, in GandALF 2011, Electronic Proceedings in Theoretical Computer Science 54 (2011), 162–177, <https://doi.org/10.4204/EPTCS.54.12>, Section 4.1, in the numbering of arXiv:1106.1239v1 (not read; unverified), for the use of positions that the environment cannot see in a reduction to pushdown module checking.

The main result is derived here.
