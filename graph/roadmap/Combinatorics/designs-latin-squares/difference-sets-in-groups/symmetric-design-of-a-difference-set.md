# Symmetric design of a difference set with $2 \le k < v$ and $\lambda \ge 1$ in a finite group

Let $G$ be a finite group with $v$ elements, written multiplicatively and not necessarily commutative, and let $k$ and $\lambda$ be integers with $2 \le k < v$ and $\lambda \ge 1$. Let $D \subseteq G$ be a subset with $k$ elements such that for every $g \in G$ with $g \ne 1$ there are exactly $\lambda$ ordered pairs $(d, e)$ of elements of $D$ with $g = d e^{-1}$. For $g \in G$ put $Dg = \{dg : d \in D\}$. Then:

- The $v$ sets $Dg$ with $g \in G$ are pairwise different, and they are the blocks of a [$2$-$(v, k, \lambda)$ design](../balanced-incomplete-block-designs/two-design.md) with the point set $G$: each of them has $k$ elements, and any two different elements of $G$ lie together in exactly $\lambda$ of them.
- For $h \in G$ let $\rho_h$ be the permutation $x \mapsto x h^{-1}$ of $G$. It maps the block $Dg$ onto the block $D g h^{-1}$. By these permutations $G$ acts on the set of points and on the set of blocks. Both actions are transitive, and for $h \ne 1$ the permutation $\rho_h$ fixes no point and maps no block onto itself.

So the design has as many blocks as points, and a group of automorphisms that is isomorphic to $G$ and acts regularly on the points and on the blocks, that is, transitively and so that only the identity fixes a point or a block.

## Expansion

Let $x, y \in G$ be different. They lie in $Dg$ if and only if there are $d, e \in D$ with $x = dg$ and $y = eg$. Then $d e^{-1} = x y^{-1} \ne 1$, and $g = d^{-1} x$ is determined by $d$. Conversely each pair $(d, e)$ with $d e^{-1} = x y^{-1}$ gives the element $g = d^{-1} x = e^{-1} y$ with $x, y \in Dg$, and different pairs give different elements $g$. So $x$ and $y$ lie in $Dg$ for exactly $\lambda$ elements $g$. Counting the pairs $(d, e)$ with $d \ne e$ gives $k(k-1) = \lambda(v-1)$, so $\lambda < k$. In such a family of $v$ blocks the blocks for two different elements $g$ have exactly $\lambda$ common points, so they are different. Since $\rho_h \rho_t = \rho_{ht}$, and $\rho_h$ sends the points and the indices of the blocks alike by $g \mapsto g h^{-1}$, both actions are regular, and the assertions on the permutations $\rho_h$ follow. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the book of Beth, Jungnickel and Lenz and in Stinson's book for the design that is developed from a difference set, compare the statement with it, in particular the order of the factors in $d e^{-1}$ and $Dg$, and give the places.

## Depends on

- [Balanced incomplete block designs](../balanced-incomplete-block-designs/two-design.md), for the notion of a design
- [Action of a monoid or a group on a set](../../../GroupTheory/permutation-groups/group-actions/group-action.md), for the two actions
- [Transitive action](../../../GroupTheory/permutation-groups/group-actions/transitive-action.md), for the transitivity

## Proof depends on

- [Block intersections in symmetric designs](../balanced-incomplete-block-designs/symmetric-designs-blocks-meet-in-lambda-points.md), for the common points of two blocks
- [A faithful action sends different group elements to different permutations](../../../GroupTheory/permutation-groups/group-actions/faithful-action-gives-injective-map-to-symmetric-group.md), for the permutations of the points and of the blocks

## Related topics

- [Difference set](../../additive-combinatorics/sidon-sets-difference-sets/difference-set-multiplier-conjecture/is-difference-set.md), in abelian groups

## Sources

- T. Beth, D. Jungnickel and H. Lenz, *Design Theory*, 2nd ed., Cambridge University Press, 1999 (not read; unverified).
- D. R. Stinson, *Combinatorial Designs: Constructions and Analysis*, Springer, 2004 (not read; unverified).
