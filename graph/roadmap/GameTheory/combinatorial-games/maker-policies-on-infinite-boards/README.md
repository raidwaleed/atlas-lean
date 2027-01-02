# Maker policies on infinite boards

Maker and Breaker alternate, starting with Maker. Maker aims to claim every cell of some target set. Breaker tries to prevent this. These pages describe a fixed policy on an arbitrary infinite board rather than asking only whether some strategy wins. The [union of two finite sets](../../../SetTheory/finite-sets/finiteness-of-subsets-and-ranges/finite-union-product-finite.md) cannot cover an infinite board, so there is always a free cell. [Choosing one for each input](../../../SetTheory/sets-functions-relations/axiom-of-choice/choice-for-indexed-families.md) gives a fresh policy.

- [Fresh Maker policies](fresh-maker-policies.md)
- [Finite play and legal reply prefixes](finite-play-and-legal-reply-prefixes.md)
- [Reaching a family of targets](reaching-a-family-of-targets.md)
- [Disjointness and counts in legal play with a fresh policy](legal-play-with-a-fresh-policy.md)
- [Shifting the count of remaining moves](shifting-the-count-of-remaining-moves.md)

## Related results

- [Maker wins within a given number of moves](../fast-van-der-waerden-game/maker-wins-within.md) is a recursive winning condition on the natural numbers, not a definition of play for a specified policy.

## Sources

- D. Hefetz, M. Krivelevich, M. Stojaković and T. Szabó, *Positional Games*, Oberwolfach Seminars 44, Birkhäuser, 2014, for the Maker–Breaker objective (not read; unverified).
- J. Beck, *Combinatorial Games: Tic-Tac-Toe Theory*, Cambridge University Press, 2008, for games on infinite boards with target shapes in the square lattice (not read; unverified).

The policy arguments, reply sequence, round recursion and stopping convention are defined here.
