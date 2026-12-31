# Thermal equilibrium density for the Coulomb kernel

Let $d\ge2$ be an integer, $V:\mathbb R^d\to\mathbb R$ Borel measurable and $\theta>0$. Put $g(0)=+\infty$ and for $x\ne0$ put $g(x)=-\log|x|$ if $d=2$ and $g(x)=|x|^{2-d}$ otherwise. For a probability density $f$ with respect to Lebesgue measure write $d\nu=f\,dx$ and set

$$I(\nu)=\iint g(x-y)\,d\nu(x)d\nu(y),\qquad S(f)=\int f\log f\,dx,$$

with $0\log 0=0$. A **thermal equilibrium density** at parameter $\theta$ is a minimizer of

$$\mathcal E_\theta(\nu)=\tfrac12 I(\nu)+\int V\,d\nu+\theta^{-1}S(f)$$

among nonnegative measurable densities of mass one for which all three integrals are finite Lebesgue integrals. Densities are identified up to null sets.

## Depends on

- [Real $n$-space with the Euclidean norm](../../../../../Analysis/function-spaces/radial-sobolev-embedding/rn.md)
- [Lebesgue measure on $\mathbb R^n$](../../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-rn.md)
- [Borel σ-algebra](../../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Measurable function](../../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Probability measure](../../../../foundations/probability-measures/is-probability-measure.md)
- [Integrating against a measure with a density](../../../../../MeasureTheory/absolute-continuity-densities/measures-with-a-density/lintegral-with-density-eq-lintegral-mul.md): apply separately to the positive and negative parts of signed integrands.
- [Almost everywhere](../../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)
- [Lebesgue integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)
- [An integrable function](../../../../../MeasureTheory/integration/bochner-integration-and-integrability/bochner-integrability/an-integrable-function.md)
- [Product integral as an iterated integral](../../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/product-integral-as-an-iterated-integral.md)
- [Canonical Gibbs measure for d-dimensional Coulomb and Riesz gases](d-dimensional-coulomb-and-riesz-gas-gibbs-measure.md): kernel cases 1 in dimension two and 2 in higher dimensions only, not the field hypotheses or the Hamiltonian normalization.
- [Real logarithm](../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md)
- [Real power of a real number](../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow.md)

## Proof depends on

None.

## Expansion

Finiteness is required term by term, not by cancellation between infinities. Neither existence of a minimizer nor positivity almost everywhere is part of this definition.

## Sources

- S. Armstrong and S. Serfaty, *Local laws and rigidity for Coulomb gases at any temperature*, (1.6)–(1.7) (not read; unverified), DOI 10.1214/20-AOP1445. The admissible class here uses the finite-integral convention of the local laws page.
