# Aho-Sagiv-Ullman: polynomial minimization of simple tableaux

Aho, Sagiv and Ullman identified simple tableaux, select-project-join queries in which a column with a repeated nondistinguished variable has no other repeated symbol, and showed that a minimum equivalent tableau of a simple tableau can be computed in polynomial time.

**Theorem (Aho, Sagiv and Ullman, 1979).** Fix a universal relation scheme $U = \{A_1, \dots, A_n\}$. A *tableau* $T$ consists of a summary row and a finite set of rows. Every entry of a row in column $A_j$ is either the distinguished variable $a_j$ of that column or a nondistinguished variable that occurs only in column $A_j$; no constants occur. The summary row has $a_j$ in the output columns and is blank in the others, and $a_j$ occurs in some row if and only if $A_j$ is an output column. Only tableaux with the same summary are compared. (If $a_j$ could occur in the rows of a column without output, equivalent tableaux need not have containment mappings: with a blank summary, the tableau whose only row begins with $a_1$ and the one whose only row begins with a nondistinguished variable instead both express that $I$ is nonempty, but no containment mapping leads from the first to the second.) On a universal relation instance $I$, $T$ defines the relation of the images of the summary under the valuations mapping every row into $I$. A symbol is *repeated* if it occurs in more than one row, and $T$ is *simple* if, for every column in which some nondistinguished variable is repeated, no other symbol of that column is repeated. A *containment mapping* $\theta : T \to T'$ maps symbols of $T$ to symbols of $T'$ column by column, fixes every distinguished variable, and maps each row of $T$ to a row of $T'$; $T$ and $T'$ are equivalent iff containment mappings exist in both directions. Then:

1. if $T'$ is obtained from $T$ by deleting a row $r$, then $T'$ is equivalent to $T$ iff there is a containment mapping $T \to T'$; and every tableau obtained from a simple tableau by deleting rows is simple;
2. there is a polynomial-time algorithm that, given a simple tableau $T$ and a row $r$, decides whether there is a containment mapping from $T$ to $T$ with $r$ deleted;
3. consequently, deleting rows one at a time while some row can be deleted produces, in polynomial time, an equivalent tableau with the minimum number of rows among all tableaux equivalent to $T$, unique up to renaming of nondistinguished variables.

## Expansion

For item 1, the identity maps $T'$ into $T$, so equivalence reduces to a containment mapping $T \to T'$; deleting rows can only decrease the number of rows in which a symbol occurs, so no new repetition arises and simplicity is preserved. For item 2, simplicity means that in a column with a repeated nondistinguished variable all other symbols occur once, while in the remaining columns only distinguished variables and nonrepeated symbols occur. The existence of a mapping can therefore be decided by a polynomial procedure that tries every remaining row $s$ as the image of $r$ and computes the forced images of repeated symbols. When a row $q$ has to be mapped to $s$, the choice of $s$ fails if $q$ has the distinguished variable in a column where $s$ has not. If $q$ has a repeated nondistinguished variable $b$ in a column where $s$ has another symbol, then $b$ must be mapped to that symbol, which occurs in no row except $s$, so every row that contains $b$ has to be mapped to $s$ as well. The other entries of $q$ force nothing. Repeat this until no new row is forced. If $s$ has not failed, sending the forced rows to $s$ and fixing all other rows is a containment mapping that avoids $r$, because a symbol that a forced row shares with a fixed one is fixed too. Every step was necessary for this $s$, so a mapping exists if and only if some $s$ does not fail. Before $s$ is chosen nothing need be forced: with a blank summary and the rows $(b, c)$, $(b, d)$, $(e, f)$, $(g, h)$ of nondistinguished variables, all rows can be mapped to $(b, c)$, and also to $(e, f)$. For item 3, a tableau from which no row can be deleted admits no containment mapping into a proper subtableau, so it is a core of $T$, and cores of equivalent tableaux are isomorphic; the result of iterated deletions is therefore minimum and unique up to renaming. The general minimization problem without the simplicity condition is covered by the results on cores of conjunctive queries on main.

Key unstated prerequisites needed before this node is ready for formalization:

- Tableaux over a universal relation scheme, their semantics, and containment mappings fixing distinguished variables.
- The column condition defining simple tableaux and its preservation under row deletion.
- Cores of conjunctive queries and the uniqueness of minimal equivalent tableaux up to isomorphism.

## Depends on

- [Minimizations and cores of conjunctive queries](cores-and-minimization/minimizations-and-cores-of-conjunctive-queries.md)
- [Equivalence of conjunctive queries is NP-complete](remaining-clauses-of-containment-equivalence-and-evaluation.md)
- [The complexity class P](../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/p.md)

## Proof depends on

- [Minimizations and cores of conjunctive queries](cores-and-minimization/minimizations-and-cores-of-conjunctive-queries.md)
- [Equivalence of conjunctive queries is NP-complete](remaining-clauses-of-containment-equivalence-and-evaluation.md)
- [The complexity class P](../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/p.md)

## Sources

- A. V. Aho, Y. Sagiv and J. D. Ullman, "Efficient optimization of a class of relational expressions", ACM Transactions on Database Systems 4(4) (1979), pp. 435–454, [doi:10.1145/320107.320112](https://doi.org/10.1145/320107.320112) (definition of simple tableaux and the polynomial-time minimization algorithm for them).
