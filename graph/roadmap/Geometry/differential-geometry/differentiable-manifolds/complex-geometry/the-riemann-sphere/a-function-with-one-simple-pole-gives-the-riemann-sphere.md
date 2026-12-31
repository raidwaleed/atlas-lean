# A compact connected Riemann surface with a function that is holomorphic except for one simple pole is biholomorphic to the Riemann sphere

Let $X$ be a compact connected Riemann surface, that is, a nonempty compact connected Hausdorff space with an atlas of charts to $\mathbb C$ whose transition maps are holomorphic. Let $\widehat{\mathbb C}=\mathbb C\cup\{\infty\}$ be the Riemann sphere: the one-point compactification of $\mathbb C$ with the two charts $z\mapsto z$ on $\mathbb C$ and $z\mapsto1/z$ on $\widehat{\mathbb C}\setminus\{0\}$, where $1/\infty=0$.

Let $p\in X$, let $\varphi$ be the chart that the atlas assigns to $p$, and put $z_0=\varphi(p)$. Let $F:X\to\mathbb C$ be a function that is holomorphic at every point $x\ne p$ and has a simple pole at $p$: there is a function $g$ that is holomorphic near $z_0$, with $g(z_0)\ne0$, such that

$$
F(\varphi^{-1}(z))=\frac{g(z)}{z-z_0}
$$

for all $z\ne z_0$ in some neighbourhood of $z_0$. Then the map $\Phi:X\to\widehat{\mathbb C}$ with $\Phi(p)=\infty$ and $\Phi(x)=F(x)$ for $x\ne p$ is bijective, and $\Phi$ and $\Phi^{-1}$ are holomorphic.

## Remarks

The value $F(p)\in\mathbb C$ plays no role. For $X=\widehat{\mathbb C}$, $p=\infty$ and $F(z)=z$ on $\mathbb C$, with any value at $\infty$, the map $\Phi$ is the identity.

These remarks are not part of the formal statement.

## Proof sketch

The map $\Phi$ is holomorphic at the points $x\ne p$. Near $z_0$ the function $1/\Phi(\varphi^{-1}(z))=(z-z_0)/g(z)$, with the value $0$ at $z_0$, is holomorphic with a simple zero, so $\Phi$ is holomorphic at $p$ and has multiplicity $1$ there. Since $\infty$ is taken at $p$ alone, $\Phi$ has degree $1$, and a holomorphic map of degree $1$ between compact connected Riemann surfaces is biholomorphic; see [Degree one and biholomorphisms](../multiplicity-and-ramification-of-holomorphic-map/degree-eq-one-iff.md).
