# Slicing a trace with a split central character

Let $A=\mathbb R_{>0}$ have Haar measure $d^\times a$ given by Lebesgue measure in $\log a$. Let $H$ be a second-countable locally compact Hausdorff group with $\sigma$-finite Haar measure $dx$. Let $\rho$ be a unitary representation of $A\times H$ on a complex Hilbert space with a finite or countable orthonormal basis $(e_j)$. Suppose $\rho(a,1)=\chi(a)I$ for a continuous unitary character $\chi$. Fix a bounded operator $B$, not assumed to commute with $\rho$.

For a complex test function $h$ define operators $T$ and $T_a$ by integrating $h(a,x)B\rho(a,x)$ against $d^\times a\,dx$ and $h(a,x)B\rho(1,x)$ against $dx$, respectively, in matrix coefficients. Assume every matrix coefficient of the full integrand is integrable for the product measure, the slice integrals exist for almost every $a$, and $T,T_a$ are trace class, the latter almost everywhere. Assume also that the diagonal partial sums

$$
S_m(a)=\sum_{j\le m}\langle e_j,T_a e_j\rangle
$$

are measurable and bounded in modulus by one integrable function of $a$. The inner product is linear in the second argument. Then

$$
\operatorname{tr}T=\int_A \chi(a)\operatorname{tr}(T_a)\,d^\times a.
$$

For a finite basis the sums stop at its size. The assertion also holds for finite weighted sums of such traces with the same $\chi$, using the same weights on both sides.

## Depends on

- [Topological group](../../../../Topology/topological-groups/topological-group.md)
- [Second-countable topological space](../../../../Topology/topological-spaces/topological-bases-and-countability-axioms/second-countable-topological-space.md)
- [Hausdorff space](../../../../Topology/general-topology/hausdorff-separation/hausdorff-space.md)
- [Haar measure](../../../../MeasureTheory/haar-measure/is-haar-measure.md)
- [Lebesgue measure on the real line](../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md)
- [Real logarithm](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md)
- [The group of continuous circle-valued characters](../../../../Topology/topological-groups/pontryagin-dual-groups/the-group-of-continuous-circle-valued-characters.md)
- [Unitary representations of locally compact groups and representations of compact groups](../../../lie-and-topological-representations/unitary-representations-and-representations-of-compact-groups.md), for unitary representations.
- [Hilbert space](../../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Positive-definite real or complex inner product](../../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/complex-inner-product-and-its-induced-norm.md)
- [Orthonormal family](../../../../Analysis/hilbert-spaces/separable-hilbert-spaces/orthonormal-family.md)
- [Bounded linear operator between normed spaces, and its operator norm](../../../../Analysis/operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md)
- [Trace-class operators on an arbitrary Hilbert space](../../../../Analysis/operator-theory/spectral-theory/trace-class-and-traces/trace-class-operators.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [An integrable function](../../../../MeasureTheory/integration/bochner-integration-and-integrability/bochner-integrability/an-integrable-function.md)
- [Measurable function](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Borel σ-algebra](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [The product σ-algebra and measurable rectangles](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/product-sigma-algebras-and-sections/product-sigma-algebra.md)
- [σ-finite measure](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/sigma-finite.md)
- [Almost everywhere](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)
- [Sum over a finite set](../../../../Algebra/big-operators/sums-and-products-over-finite-sets/sum.md)

## Proof depends on

- [Product integral as an iterated integral](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/product-integral-as-an-iterated-integral.md)
- [Passing a continuous linear map through a Bochner integral](../../../../MeasureTheory/integration/bochner-integration-and-integrability/continuous-linear-maps-commute-with-integration/passing-a-continuous-linear-map-through-a-bochne.md)
- [Additivity of the integral of integrable functions](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-add.md)
- [The trace-class ideal and its cyclic trace](../../../../Analysis/operator-theory/spectral-theory/trace-class-and-traces/trace-class-ideal-and-cyclic-trace.md)
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)

## Expansion

Apply Fubini to each diagonal coefficient before summing. Pass to the trace by dominated convergence, not by treating the trace as continuous for the operator norm. In a discrete trace formula the fixed operator can include both an intertwiner and a Galois translation if the hypotheses hold.

## Sources

- The statement and argument are derived here.
