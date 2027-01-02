# Equilibrium search is total and polynomially verifiable

For explicit games with rational payoffs: (1) every bimatrix game has a Nash equilibrium whose probabilities are rationals of bit size
polynomial in the input size, and verifying a candidate is polynomial time, so for a suitable polynomial $p$ the problem BIMATRIX
with answers of length bounded by $p$ is in TFNP; (2) for every $k$ and rational $\varepsilon > 0$, every $k$-player game has an
$\varepsilon$-Nash equilibrium whose probabilities have a common denominator polynomial in the numbers of players and strategies, the payoff
magnitude and $1/\varepsilon$ (Nash's theorem and a rounding lemma), hence of bit size polynomial in the input size, and verification is
polynomial time, so for every $r$ and a suitable polynomial $p$ the problem r-NASH, where $\varepsilon=1/A$, with answers of length bounded by $p$ is
in TFNP, relative to the external definition of TFNP, which requires polynomially balanced relations. Without the bounds on the length
the relations are not polynomially balanced: in the bimatrix game whose payoffs are all zero every rational profile is an equilibrium. The polynomial bit-size bound for bimatrix equilibria (a vertex of a
polytope, by Cramer's rule) and the rounding lemma (replacing the mixed strategies by others changes every expected payoff by at most the
payoff magnitude times the sum of the $\ell_1$ distances between old and new strategies) are proof prerequisites.

## Expansion

This node states a precise result.

A good expansion adds a page for each pending prerequisite below and links it under the dependency sections.

- Proof prerequisite: the rounding lemma for approximate equilibria.

## Depends on

- [BIMATRIX: Nash equilibria of a two-player game](equilibrium-search-problems/bimatrix.md)
- [r-NASH: approximate Nash equilibria of an r-player game](equilibrium-search-problems/r-nash.md)
- [Search problems](../../TheoryOfComputation/complexity-classes/total-search-problems/is-search-problem.md)
- [The class FNP](../../TheoryOfComputation/complexity-classes/total-search-problems/fnp.md)
- [The class FP](../../TheoryOfComputation/complexity-classes/total-search-problems/fp.md)
- [The class TFNP](../../TheoryOfComputation/complexity-classes/total-search-problems/tfnp.md)
- [Search reductions](../../TheoryOfComputation/complexity-classes/total-search-problems/search-red.md)

## Proof depends on

- [Polynomial-time verification of (approximate) equilibria](polynomial-time-verification-of-equilibria.md)
- [Nash's theorem](nash-s-theorem/exists-is-mixed-nash.md)
- [Short rational Nash equilibria](support-enumeration/exists-short-rat-is-bimatrix-nash.md)

## Sources

- CS364A Lecture #20: Mixed Nash Equilibria and PPAD-Completeness — Tim Roughgarden, Stanford University (2013), Section 2 with footnote 2 (verification by pure deviations; equilibria of polynomial description length) and Section 3 with footnote 3 (membership in TFNP by Nash's theorem). <https://theory.stanford.edu/~tim/f13/l/l20.pdf>
- The Complexity of Computing a Nash Equilibrium — Daskalakis, Goldberg, Papadimitriou, STOC 2006, Section 2 (search problems with polynomially bounded solutions; r-Nash is total by Nash's theorem). <http://people.csail.mit.edu/costis/papers/ppad.pdf>
