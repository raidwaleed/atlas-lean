# Weighted area and enclosure of the Rosenzweig–MacArthur cycle

For $0<\gamma<\delta$ put $a=\gamma/(\delta-\gamma)$ and $K_c=1+2a$.
Suppose $K>K_c$ in the system

$$
\dot x=x(1-x/K)-\frac{xy}{1+x},\qquad
\dot y=\frac{\delta xy}{1+x}-\gamma y.
$$

Write $E=(a,(1+a)(1-a/K))$ and $b=2a/(K(\delta-\gamma))$.
For $x(0),y(0)>0$ and $(x(0),y(0))\ne E$, the solution exists for all
$t\ge0$. Its forward limit set is the same nonconstant periodic orbit
$\Gamma$ in the open quadrant for every such start.

The bounded component $D$ of $\mathbb R^2\setminus\Gamma$ contains $E$.
With $dA$ denoting planar Lebesgue measure, the mean squared prey deviation
scaled by the prey density satisfies

$$
\frac{\displaystyle\int_D \frac{(x-a)^2}{x}\,y^{b-1}\,dA}
     {\displaystyle\int_D y^{b-1}\,dA}
=\frac{K-K_c}{2}
<\max_{(x,y)\in\Gamma}\frac{(x-a)^2}{x}.
$$

The weight is on the enclosed region, not on elapsed time along the orbit.

## Depends on

- [Rosenzweig–MacArthur vector field](../evolutionary-games-graphs-and-within-host-models/ecological-stochastic-and-evolutionary-models/ecological-interaction-models/rosenzweig-mac-arthur/field.md)
- [Solution of the model](../evolutionary-games-graphs-and-within-host-models/ecological-stochastic-and-evolutionary-models/ecological-interaction-models/rosenzweig-mac-arthur/is-solution.md)
- [Forward limit set of an integral curve](../../../Dynamics/low-dimensional-dynamics/poincar-bendixson-theorem/forward-limit-set.md)
- [Is Periodic Orbit](../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/lyapunov-s-direct-method/is-periodic-orbit.md)
- [The inside of a set](../../../Topology/general-topology/bounded-components-of-the-complement/inside.md)
- [Lebesgue measure on $\mathbb R^n$](../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-rn.md)
- [Lebesgue integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)

## Proof depends on

- [A Dulac certificate for the Rosenzweig–MacArthur threshold](a-dulac-certificate-for-the-rosenzweig-macarthur-threshold.md)
- [Picard–Lindelöf theorem with an explicit existence interval](../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/picard-iteration/picard-lindelof-theorem.md)
- [Lyapunov's indirect method with existence of solutions](../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/lyapunov-s-indirect-method/exists-solution-and-decay-of-cont-diff-a.md)
- [Poincaré–Bendixson theorem](../../../Dynamics/low-dimensional-dynamics/poincar-bendixson-theorem/poincare-bendixson.md)
- [Case (iii): paradox of enrichment and Cheng's unique limit cycle](../evolutionary-games-graphs-and-within-host-models/ecological-stochastic-and-evolutionary-models/ecological-interaction-models/rosenzweig-mac-arthur/unique-limit-cycle.md), for uniqueness of the positive periodic orbit and its local attraction.
- [An equilibrium inside a planar periodic orbit](../../../Dynamics/low-dimensional-dynamics/poincar-bendixson-theorem/equilibrium-inside-a-periodic-orbit.md)
- [Green's theorem](../../../Analysis/real-functions/multivariable-calculus/integration-in-several-variables/greens-theorem.md)
- [Lebesgue measure of a half-open box](../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-of-a-half-open-box.md)

## Sources

- S. B. Hsu, *On global stability of a predator–prey system*, Math. Biosci. 39 (1978), 1–10, <https://doi.org/10.1016/0025-5564(78)90025-1>, Sec. 4 for a periodic orbit around coexistence above the threshold (not read; unverified).
- K.-S. Cheng, *Uniqueness of a limit cycle for a predator–prey system*, SIAM J. Math. Anal. 12 (1981), 541–548, for uniqueness and stability of the limit cycle (not read; unverified).
- The common limit set and the weighted area formula with its strict bound are derived here.
