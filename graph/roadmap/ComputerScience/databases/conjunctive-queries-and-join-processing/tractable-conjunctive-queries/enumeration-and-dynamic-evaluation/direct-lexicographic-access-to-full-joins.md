# Direct access to full join answers in a compatible lexicographic order

Let $A_1, \dots, A_m$, $m \ge 1$, be nonempty finite sets of attributes, and let $v_1, \dots, v_n$ be an order of all attributes in their union. Call $v_i$ and $v_j$ neighbours if some $A_e$ contains both. For each $i$ let $P_i$ be the set of the neighbours $v_j$ of $v_i$ with $j < i$. Suppose that the order is compatible with the join in the following sense: for each $i$ some $A_e$ contains $P_i \cup \{v_i\}$.

Fix these sets and the order. The input consists of finite relations $R_1, \dots, R_m$, where the tuples of $R_e$ are maps from $A_e$ to a linearly ordered set of values, each relation given as a list without repetitions. Let $N$ be the total number of tuples plus $2$. Let $J$ be the [full natural join](../../join-processing/full-join.md) of the relations, the set of the maps on $\{v_1, \dots, v_n\}$ whose restriction to $A_e$ lies in $R_e$ for every $e$. Order $J$ lexicographically, by the value at $v_1$, then at $v_2$, and so on.

Then there is a data structure that is built from the input in time $O(N \log N)$ and that, for each integer $k \ge 0$, returns in time $O(\log N)$ the element of $J$ that has exactly $k$ elements of $J$ before it, or reports that $k \ge |J|$. The time is measured on a [word RAM](../../../../../TheoryOfComputation/fine-grained-complexity/fine-grained-hypotheses/the-word-ram-model.md) with words of $\Theta(\log N)$ bits, on which a value takes one word and two values are compared in one step, for an integer $k$ that takes $O(1)$ words. The constants depend on the sets $A_e$ and on the order, and not on the relations.

## Expansion

Put $U_i = P_i \cup \{v_i\}$ and choose $e_i$ with $U_i \subseteq A_{e_i}$. Let $L_i$ be the set of the restrictions to $U_i$ of the tuples of $R_{e_i}$ that also satisfy every relation $R_e$ whose last attribute is $v_i$; such an $A_e$ is contained in $U_i$. Then a map lies in $J$ if and only if its restriction to $U_i$ lies in $L_i$ for every $i$. If $P_i$ is not empty, let the parent of $i$ be the largest index of an attribute in $P_i$. This makes a forest, and $P_i \subseteq U_p$ for the parent $p$ of $i$. For $s \in L_i$ let $c_i(s)$ be the number of ways to choose the values at all descendants of $i$ such that, together with $s$, the restriction to $U_j$ lies in $L_j$ for every descendant $j$. It is the product, over the children $j$ of $i$, of the sum of $c_j$ over the elements of $L_j$ that agree with $s$ on $P_j$, where an empty sum is $0$. The numbers are at most $N^n$, so each takes $O(1)$ words. Sort $L_i$ by the values on $P_i$ and then at $v_i$, and store the partial sums of $c_i$ in each group with common values on $P_i$, and with each element of $L_i$, for each child $j$ of $i$, the place of its group in $L_j$, or a mark that there is none. To find the element with $k$ elements before it, fix the values at $v_1, v_2, \dots$ in turn. When the first $i - 1$ values are fixed, the number of elements of $J$ that continue them with the value $a$ at $v_i$ is $c_i$ at this choice times a factor that does not depend on $a$. This factor is the product, over the attributes other than $v_i$ that are not fixed yet and whose parent is fixed or that have no parent, of the sum of the numbers in the group that belongs to the fixed values. So, after a comparison of $k$ with $|J|$, a binary search in the partial sums finds the value at $v_i$. For $k < |J|$ the values fixed in this way always belong to an element of $J$, so the groups in question exist. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Carmeli, Tziavelis, Gatterbauer, Kimelfeld and Riedewald for direct access in a lexicographic order to the answers of full acyclic joins, compare the condition on the order and the two time bounds with it and give the place.

## Depends on

- [Full natural join](../../join-processing/full-join.md)
- [The word-RAM model](../../../../../TheoryOfComputation/fine-grained-complexity/fine-grained-hypotheses/the-word-ram-model.md)

## Proof depends on

- [Comparison bound for lower-bound search](../../../../sorting-and-searching/binary-search/lower-bound-time-le.md)

## Sources

- N. Carmeli, N. Tziavelis, W. Gatterbauer, B. Kimelfeld and M. Riedewald, "Tractable orders for direct access to ranked answers of conjunctive queries", *ACM Transactions on Database Systems* 48 (2023) (not read; unverified).
