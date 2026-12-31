# A Dulac certificate for the Rosenzweig–MacArthur threshold

Let $K>0$ and $0<\gamma<\delta$. On the open quadrant $Q=(0,\infty)^2$
consider the Rosenzweig–MacArthur field $f$ with logistic prey growth and
a type II response:

$$
(\dot x,\dot y)=f(x,y)=\left(x(1-x/K)-\frac{xy}{1+x},\;
\frac{\delta xy}{1+x}-\gamma y\right).
$$

Solutions starting in $Q$ remain there and are bounded for all $t\ge0$.
The boundary equilibria are $(0,0)$ and $(K,0)$. Put $\alpha=\gamma/\delta$,
$a=\alpha/(1-\alpha)$, $K_c=1+2a$ and $F(x)=(1+x)(1-x/K)$. There is an
equilibrium in $Q$ exactly when $K>a$, and then it is $E=(a,F(a))$.
The trace of its Jacobian and the divergence of the field
with multiplier $B(x,y)=(1+x)y^{b-1}/x$, $b=2a/(K(\delta-\gamma))$,
are governed by the same threshold:

$$
Df(E)=\begin{pmatrix}
\alpha(1-K_c/K)&-\alpha\\
\delta(1-\alpha)^2 F(a)&0
\end{pmatrix},\qquad
\operatorname{div}(Bf)=\frac{y^{b-1}}{K}
\left(K-K_c-2\frac{(x-a)^2}{x}\right).
$$

For $K>a$ the Jacobian at $E$ has positive determinant. The divergence
identity holds for every $K>0$. There is no nonconstant periodic orbit in
$Q$ for $K\le K_c$, including equality.

For $a<K<K_c$ the intersection at $x=a$ lies to the right of the vertex
$x=(K-1)/2$ of the prey isocline $y=F(x)$, and $E$ is locally
asymptotically stable. For $K>K_c$ the intersection lies to its left
and $E$ is a source. This loss of stability as carrying capacity increases
is the paradox of enrichment. At $K=K_c$ the eigenvalues cross the
imaginary axis transversely, with trace derivative $\alpha K_c/K^2$ at
fixed $\gamma,\delta$.

## Depends on

- [Rosenzweig–MacArthur vector field](../evolutionary-games-graphs-and-within-host-models/ecological-stochastic-and-evolutionary-models/ecological-interaction-models/rosenzweig-mac-arthur/field.md)
- [Solution of the model](../evolutionary-games-graphs-and-within-host-models/ecological-stochastic-and-evolutionary-models/ecological-interaction-models/rosenzweig-mac-arthur/is-solution.md)
- [Coexistence equilibrium](../evolutionary-games-graphs-and-within-host-models/ecological-stochastic-and-evolutionary-models/ecological-interaction-models/rosenzweig-mac-arthur/coexistence-eq.md)
- [Jacobian matrix](../../../Analysis/real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix.md)
- [Divergence of a vector field](../../../Probability/stochastic-calculus/fokker-planck-equation/divergence.md)
- [Is Periodic Orbit](../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/lyapunov-s-direct-method/is-periodic-orbit.md)
- [Lyapunov stability of a point](../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/lyapunov-s-indirect-method/is-lyapunov-stable.md)

## Proof depends on

- [Solutions of locally Lipschitz ODEs that leave every compact set](../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/maximal-solutions-and-global-existence/ode-maximal-solution-exit-compact.md)
- [Routh–Hurwitz criterion for planar systems](../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/is-linearly-stable-iff.md)
- [Lyapunov's indirect method with existence of solutions](../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/lyapunov-s-indirect-method/exists-solution-and-decay-of-cont-diff-a.md)
- [Picard–Lindelöf theorem with an explicit existence interval](../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/picard-iteration/picard-lindelof-theorem.md)
- [A nonconstant planar periodic orbit is a Jordan curve](../../../Dynamics/low-dimensional-dynamics/poincar-bendixson-theorem/periodic-orbit-is-a-jordan-curve.md)
- [Jordan Curve](../../../Topology/not-yet-classified/jordan-curve-separation.md)
- [Green's theorem](../../../Analysis/real-functions/multivariable-calculus/integration-in-several-variables/greens-theorem.md)

## Related topics

In the dimensional model with prey growth rate $r$, carrying capacity $K_0$,
half-saturation $a_0$, maximal rate $m$, yield $Y$ and death rate $D_0$,
all positive with $m>D_0$, the threshold is $K_0=a_0+2\lambda$, where
$\lambda=a_0D_0/(m-D_0)$ is the [break-even prey density](../evolutionary-games-graphs-and-within-host-models/ecological-stochastic-and-evolutionary-models/ecological-interaction-models/rosenzweig-mac-arthur/lam.md).
Here $r=a_0=1$, $m=Y=\delta$, $D_0=\gamma$ and $K_0=K$.
For positive initial coordinates see [predator extinction](../evolutionary-games-graphs-and-within-host-models/ecological-stochastic-and-evolutionary-models/ecological-interaction-models/rosenzweig-mac-arthur/tendsto-prey-only.md)
for $K\le a$ and [attraction to coexistence](../evolutionary-games-graphs-and-within-host-models/ecological-stochastic-and-evolutionary-models/ecological-interaction-models/rosenzweig-mac-arthur/tendsto-coexistence-eq.md)
for $a<K<K_c$.

The separate [Hopf bifurcation claim](../evolutionary-games-graphs-and-within-host-models/stochastic-evolutionary-and-interacting-population-models/part-03/capacity-predation-number-and-the-paradox-of-enrichment/capacity-predation-number-and-the-hopf-threshold-of-the-rosenzweig-macarthur-model.md)
uses $H=1/K$ and $u=x/K$, $v=y/K$. The existence of small periodic orbits
near the crossing is not a conclusion of the spectral test.

## Sources

- M. L. Rosenzweig and R. H. MacArthur, *Graphical representation and stability conditions of predator–prey interactions*, Am. Nat. 97 (1963), 209–223, <https://doi.org/10.1086/282272>, for the isocline criterion (not read; unverified).
- M. L. Rosenzweig, *Paradox of enrichment: destabilization of exploitation ecosystems in ecological time*, Science 171 (1971), 385–387, <https://doi.org/10.1126/science.171.3969.385>, for the paradox of enrichment (not read; unverified).
- S. B. Hsu, *On global stability of a predator–prey system*, Math. Biosci. 39 (1978), 1–10, <https://doi.org/10.1016/0025-5564(78)90025-1>, Sec. 3 for the dimensional stability range and Theorem 3.3 for global attraction below the threshold (not read; unverified).
- The Dulac certificate and the comparison with the trace are derived here.
