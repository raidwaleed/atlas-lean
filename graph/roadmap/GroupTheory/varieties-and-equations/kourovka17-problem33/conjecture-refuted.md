# Negation of Kourovka 17 Problem 33

Let $K=\langle a,b\mid a^{-1}ba=b^{-1}\rangle$. A quasi-identity in $n$ variables is an
implication

$$
u_1=1,\ldots,u_r=1\quad\Longrightarrow\quad w=1,
$$

where $u_1,\ldots,u_r,w$ are group words in those variables. A group satisfies it if the
implication holds for every assignment of the variables to group elements. The list of
premises may be empty.

Kourovka 17.33 asks whether there is a fixed number $n$ of variables such that every group
satisfying **all** the $n$-variable quasi-identities of $K$ satisfies every quasi-identity
of $K$, regardless of the number of variables. The bound is on the number of variables,
not on the number of quasi-identities.

The claimed negative answer is that for every integer $n\geq 0$ there is a group $G$ that
satisfies all the $n$-variable quasi-identities true in $K$ but fails some quasi-identity
true in $K$ in some finite number $m\geq 0$ of variables. The group may depend on $n$.

## Reported answer

The report below concerns the original question. It is not a checked proof of the negation.

Claimed not to hold (unrefereed): No, it cannot (confirmed by A. I. Budkin), new in v50; target asserts a
finite-variable basis. Kourovka Notebook v50 (2 Nov 2026), Problem 17.33 marked solved: see
note; entry status dated 2026-10-20 cites the v48 (6 Oct) revision. This records external
mathematics; no external Lean proof was replayed or imported by this migration. Source: The
Kourovka Notebook, 21st edition, arXiv:1401.0300v50 (2 November 2026),
https://arxiv.org/abs/1401.0300v50. Moved from
`OpenConjectures/GroupTheory/Kourovka17Problem33`.
