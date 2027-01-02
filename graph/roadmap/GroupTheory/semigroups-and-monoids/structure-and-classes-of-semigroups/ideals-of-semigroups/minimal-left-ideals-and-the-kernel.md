# Minimal left ideals of a semigroup and its kernel

Let $S$ be a semigroup. A *left ideal* of $S$ is here a nonempty subset $L \subseteq S$ with $xy \in L$ for all $x \in S$ and $y \in L$, and it is *minimal* if it contains no left ideal of $S$ other than itself. An *ideal* of $S$ is a nonempty subset that contains $xy$ and $yx$ for all its elements $y$ and all $x \in S$. Suppose that $S$ has a minimal left ideal $L$.

1. The minimal left ideals of $S$ are exactly the sets $Lc = \{ yc : y \in L \}$ with $c \in S$.
2. The union $K$ of all minimal left ideals of $S$ is an ideal of $S$, and it is contained in every ideal of $S$.
3. The semigroup $K$ has no ideal other than $K$ itself.

## Expansion

If a left ideal $L'$ lies in $Lc$, then the elements $y \in L$ with $yc \in L'$ form a left ideal of $S$ inside $L$. So these are all the elements of $L$, and $L' = Lc$. Conversely, if $M$ is a minimal left ideal and $c \in M$, then $Lc$ is a left ideal inside $M$, and so $M = Lc$. Hence $K$ is the set $LS$ of all products $yc$ with $y \in L$ and $c \in S$, which is an ideal. If $A$ is an ideal of $S$, then $AL$ is a left ideal of $S$ inside $L$ and inside $A$, so $L \subseteq A$ and $K = LS \subseteq A$. If $B$ is an ideal of the semigroup $K$, then $KBK$ is an ideal of $S$ inside $B$, so it contains $K$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the first volume of Clifford and Preston for semigroups with minimal left ideals, compare the statement with it and give the place.

## Depends on

- [An associative binary operation on a set](../../monoid-structure-and-transport/semigroups/an-associative-binary-operation-on-a-set.md)
- [Subsets closed under arbitrary left multiplication](../../commutation-ideals-and-units/left-ideals-for-multiplication/subsets-closed-under-arbitrary-left-multiplicati.md), where the empty set is allowed

## Proof depends on

None.

## Sources

- A. H. Clifford and G. B. Preston, *The Algebraic Theory of Semigroups*, Volume I, Mathematical Surveys 7, American Mathematical Society, 1961 (not read; unverified).
- A. H. Clifford, *Semigroups containing minimal ideals*, *American Journal of Mathematics* 70 (1948), 521–526 (not read; unverified).
