# Modulus of normalized eigenfunctions of an ergodic map

Let $T:X\to X$ be an [ergodic](../../ergodic-transformations/invariant-sets-modulo-null-sets.md) measure-preserving map on a [probability space](../../../../Probability/foundations/probability-measures/is-probability-measure.md) $(X,\mu)$.
Let $f$ be a unit vector in [$L^2(\mu;\mathbb C)$](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md), so $\int_X |f|^2\,d\mu=1$.
Suppose $\lambda\in\mathbb C$ satisfies

$$
f\circ T=\lambda f\qquad\mu\text{-almost everywhere}.
$$

Then

$$
|\lambda|=1,\qquad |f(x)|=1\quad\text{for }\mu\text{-almost every }x.
$$

The assertions about $f$ use any measurable representative. The map $T$ need not be
invertible. Normalization excludes the zero vector, which would satisfy the equation
for every $\lambda$.

See [Measurability of an invariant function for the invariant σ-algebra](../../ergodic-structure/measurable-invariants-of-comp-eq.md) and [Invariant functions and ergodicity](../../ergodic-structure/pre-ergodic-iff-forall-invariant-ae-cons.md) for invariant functions.

## Proof sketch

The pullback by $T$ is an isometry of $L^2(\mu;\mathbb C)$, so
$1=\|f\circ T\|_2=|\lambda|\,\|f\|_2=|\lambda|$. The function $|f|/(1+|f|)$ agrees almost everywhere with an exactly $T$-invariant measurable
function, which is constant almost everywhere because $T$ is ergodic.

The proof uses [Pullback by a measure-preserving map is an isometry on $L^p$](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/pullback-by-a-measure-preserving-map-is-an-isometry.md).

## Sources

- F. Paulin, [*Introduction à la théorie ergodique et aux systèmes dynamiques topologiques et différentiables*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_TheoErgSysDynM2.pdf), M2 lecture notes, Université Paris-Saclay, 2026–27, E.53(1–5), pp. 166–167 and 174–175 (not read; unverified), for the coordinate map of a family of eigenfunctions.

The modulus result is derived here.
