# Uniqueness of Haar probability on the space of unimodular lattices

For $n\in\mathbb N$, put $G_n=\mathrm{SL}_n(\mathbb R)$ and let $\Gamma_n$ be the image of
$\mathrm{SL}_n(\mathbb Z)$ in $G_n$. Give $X_n=\Gamma_n\backslash G_n$ the quotient topology
and its Borel $\sigma$-algebra. For $x=\Gamma_n a$ and $g\in G_n$, write $R_g(x)=xg=\Gamma_n ag$.

If $\mu$ and $\nu$ are probability measures on $X_n$ and
$(R_g)_*\mu=\mu$ and $(R_g)_*\nu=\nu$ for every $g\in G_n$, then $\mu=\nu$.
This is uniqueness, not an assertion of existence. It includes $n=0$ with the same matrix quotient.

## Depends on

- [The lattice space and right action used for packets](complete-packet-measure.md), for the common quotient model in positive degree.
- [Quotient topology](../../../../Topology/topological-spaces/lattice-of-topologies-and-induced-topologies/quotient-topology.md)
- [Borel σ-algebra](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)

## Proof depends on

- [Continuous maps are Borel measurable](../../../../MeasureTheory/measurable-spaces/borel-algebras-and-continuous-maps/continuous-maps-are-borel-measurable/borel-measurable.md), for the action and the inverse translations.
- [Existence of Haar measure](../../../../MeasureTheory/haar-measure/existence-and-uniqueness-of-haar-measure/is-haar-measure-haar-measure.md), on $G_n$ itself.
- [Lebesgue decomposition](../../../../MeasureTheory/absolute-continuity-densities/lebesgue-decomposition-of-measures/have-lebesgue-decomposition-of-sigma-finite.md)
- [Integration against a Radon–Nikodym derivative](../../../../MeasureTheory/absolute-continuity-densities/radon-nikodym-theorem/lintegral-rn-deriv-mul.md)
- [Radon–Nikodym derivatives under measurable embeddings](../../../../MeasureTheory/absolute-continuity-densities/radon-nikodym-theorem/rn-deriv-map.md)
- [Tonelli's theorem](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md), for interchanging the two almost-everywhere quantifiers.

## Sources

- The mathlib Community, *mathlib4*, [recovery from a density](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/Decomposition/RadonNikodym.lean#L58-L62) and [interchange of almost-everywhere quantifiers](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/Prod.lean#L732-L736).
