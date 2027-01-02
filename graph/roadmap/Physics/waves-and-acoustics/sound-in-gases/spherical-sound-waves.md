# Incoming and outgoing spherical sound waves

Let $c>0$ be the constant sound speed in a uniform gas at rest. In the linear, adiabatic, inviscid model consider a real velocity potential $\phi(x,t)=h(r,t)$, where $r=|x|>0$ for $x\in\mathbb R^3$ and $t\in\mathbb R$. Assume $h$ is jointly $C^2$ and that $\phi$ solves the source-free equation $\partial_t^2\phi=c^2\Delta\phi$ away from the origin.

There are real $C^2$ profiles $F,G$ on $\mathbb R$ such that

$$
\phi(x,t)=\frac{F(t-r/c)+G(t+r/c)}{r}.
$$

The first term travels outwards and the second inwards. The representation imposes no condition at the centre.

## Proof sketch

Take the [Euclidean Laplacian in terms of the radial profile](../../../Analysis/potential-theory/fundamental-solutions-of-the-laplacian/euclidean-laplacian-of-a-radial-function.md) in dimension three at each fixed time, and apply the [product rule](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-of-a-product-in-a-normed-algebra.md) to $rh$. Use the [wave operator in characteristic coordinates](../../../Analysis/partial-differential-equations/riemann-problem-for-hyperbolic-systems/linear-hyperbolic-and-symmetric-systems/wave-coordinates-and-two-characteristic-traces/wave-operator-in-the-two-linear-characteristic-coordinates.md) on the open half-plane $r>0$, and the [mean value theorem](../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md): each characteristic slice is an interval. Then [take a primitive](../../../Analysis/real-functions/integration/derivative-of-an-interval-integral-at-the-upper-endpoint.md) of the one-variable derivative, and rescale the two profile arguments by the [chain rule](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md).

## Remarks

The statement uses:

- [Velocity potential for linear sound in three dimensions](acoustic-velocity-potential.md): the equation for the potential, not an initial-value prescription.

## Sources

- H. Lamb, [*Hydrodynamics*](https://archive.org/details/hydrodynamics00lamb), 6th ed. (1932), Dover printing (1945), Art. 285 (8)–(11), p. 490; compare Art. 286 (21), p. 492 for the additional centre condition. The profiles absorb the change from $r\mp ct$ to $t\mp r/c$ and the reversal of Lamb's potential sign. The domain and $C^2$ regularity specify the classical solution away from the centre.
- D. Tong, [*Fluid Mechanics*](https://www.damtp.cam.ac.uk/user/tong/fluids/fluids.pdf#page=157), Cambridge lecture notes, PDF dated 10 June 2026, §4.4.4, p. 153, radial displays after (4.75): the same directions and argument conventions for density, with $4\pi$ included in the denominator there.
