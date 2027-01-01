# Ordinals closed under fewer than κ finitary operations form a club

Let $\kappa$ be an uncountable regular cardinal. A finitary partial operation on $\kappa$ is a nonempty function $f$ whose domain is a subset of $\kappa^m$ for some integer $m \ge 1$ and whose values lie in $\kappa$; a set $B \subseteq \kappa$ is closed under $f$ if $f(a) \in B$ for every $a \in B^m$ in the domain of $f$. Let $X \subseteq \kappa$ with $|X| < \kappa$, and let $\mathcal{F}$ be a set of finitary partial operations on $\kappa$ with $|\mathcal{F}| < \kappa$. Then the set of ordinals $\alpha < \kappa$ such that $X \subseteq \alpha$ and $\alpha$ is closed under every $f \in \mathcal{F}$ is a [club](is-club.md) in $\kappa$.

Either or both of $X$ and $\mathcal{F}$ may be empty. The arity may vary from one operation to the next.

## Proof sketch

One proof uses:

- [Small subsets of a well-order have least upper bounds](../../cardinal-arithmetic/exists-is-lub-of-mk-lt-cof.md), for the bounds below $\kappa$, through Mathlib's closure of clubs under intersections

## Sources

- Derived here from Mathlib's `IsClub.diag`, `IsClub.iInter` and `isClub_Ioi`.

- J. D. Monk, *Notes on Set Theory*, lecture notes, University of Colorado Boulder, edition of July 22, 2024, <http://euclid.colorado.edu/~monkd/full.pdf>: Chapter 23, Theorem 23.7, pp. 416–417.
