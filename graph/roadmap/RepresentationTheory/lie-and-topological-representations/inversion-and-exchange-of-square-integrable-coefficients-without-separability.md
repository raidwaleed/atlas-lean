# Inversion and exchange of square-integrable coefficients without separability

Let $G$ be a locally compact Hausdorff unimodular group with a regular
left Haar measure $\mu$ on its Borel sets. Thus $\mu$ is also right
invariant. Inversion preserves $\mu$: for every Borel set $E$ one has
$\mu(E^{-1})=\mu(E)$. In particular,

$$
\int_G f(g^{-1})\,d\mu(g)=\int_G f(g)\,d\mu(g)
$$

for every integrable complex function and every nonnegative measurable
function, allowing infinity in the latter case.

Let $\pi$ be a strongly continuous unitary representation on a complex
Hilbert space $H$. Write $c_{\xi,\eta}(g)=\langle\pi(g)\xi,\eta\rangle$
with the inner product linear in its first argument. For all $\xi,\eta\in H$,

$$
c_{\xi,\eta}(g^{-1})=\overline{c_{\eta,\xi}(g)},\qquad
\int_G |c_{\xi,\eta}(g)|^2\,d\mu(g)=\int_G |c_{\eta,\xi}(g)|^2\,d\mu(g).
$$

Thus either both coefficients are square-integrable or neither is.
There is no irreducibility, separability or second countability assumption.

## Depends on

- [Haar measure](../../MeasureTheory/haar-measure/is-haar-measure.md) and [regularity](../../MeasureTheory/measures/regular-measures/radon-measures/regular.md)
- [Unitary representations of locally compact groups](unitary-representations-and-representations-of-compact-groups.md)

## Proof depends on

- [Uniqueness of regular left-invariant measures up to a scalar](../../MeasureTheory/haar-measure/existence-and-uniqueness-of-haar-measure/is-mul-left-invariant-eq-smul-of-regular.md)
- [Monotone convergence](../../MeasureTheory/integration/monotone-convergence-theorem/monotone-convergence-integrals.md), to pass from simple functions to nonnegative functions.

## Proof sketch

The image of $\mu$ under inversion is a right, hence left, Haar measure,
so it is a multiple $c>0$ of $\mu$. Inverting twice gives $c^2=1$.

## Expansion

The [second-countable inversion theorem](../../MeasureTheory/haar-measure/unimodular-groups/is-inv-invariant-of-is-mul-right-invaria.md)
applies in particular to second-countable Lie groups. For the general
case compare the regular measures on a relatively compact open
neighborhood rather than assuming a countable exhaustion of $G$.

## Sources

The inversion and exchange argument is derived here. The references
supply context for the unimodular case of the orthogonality relations.

- A. L. Carey, [*Square-integrable representations of non-unimodular groups*](https://doi.org/10.1017/S0004972700036728), Bull. Austral. Math. Soc. 15 (1976), 1–12, §1 (not read; unverified).
- A. I. Shtern, [*Integrable representation*](http://encyclopediaofmath.org/index.php?title=Integrable_representation&oldid=51797), *Encyclopedia of Mathematics*, revision 51797, orthogonality relations for unimodular groups (not read; unverified).
