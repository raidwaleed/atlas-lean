# Single-valued phase on the monopole overlap

Let $V=\{(x,y,z)\in\mathbb R^3:x^2+y^2>0\}$ be the complement of the polar axis. For $p=(x,y,z)\in V$, an azimuth $\varphi$ is any real number satisfying

$$
\exp(i\varphi)=\frac{x+iy}{\sqrt{x^2+y^2}}.
$$

For $c\in\mathbb R$, there is a smooth map $T:V\to U(1)$ such that $T(p)=\exp(ic\varphi)$ for every $p\in V$ and **every** choice of its azimuth if and only if $c\in\mathbb Z$. Here $U(1)$ is the complex unit circle, and smoothness means smoothness of the real and imaginary components. For $c=n\in\mathbb Z$ the map is

$$
T(x,y,z)=\left(\frac{x+iy}{\sqrt{x^2+y^2}}\right)^n.
$$

## Depends on

- [Complex exponential in real coordinates](../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-in-real-coordinates.md)

## Proof depends on

- [Equality of unit-circle exponentials](../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/equality-of-unit-circle-exponentials.md): for the converse, $\exp(2\pi ic)=\exp(i\cdot0)$ gives $2\pi c=2\pi k$ for some $k\in\mathbb Z$, so $c=k$ as $\pi\ne0$ (Mathlib, `Real.pi_ne_zero`); here $0$ and $2\pi$ are both azimuths of $(1,0,0)$ (Mathlib, `Circle.exp_zero`, `Circle.exp_two_pi`).
- [Integer powers of the unit-circle phase](integer-powers-of-the-unit-circle-phase.md): $\exp(in\varphi)=\exp(i\varphi)^n$ for every $n\in\mathbb Z$, including $n=0$ and $n<0$; read in $\mathbb C$ through the coercions of the circle (Mathlib, `Circle.coe_exp`, `Circle.coe_zpow`), it gives $\exp(in\varphi)=g(p)^n$ for every azimuth $\varphi$ of $p$, which is therefore independent of the azimuth.
- [Modulus of a complex number](../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/the-principal-logarithm-of-a-product/modulus-in-cartesian-coordinates.md): $|x+iy|=\sqrt{x^2+y^2}$, so $|g(p)|=1$ (Mathlib, `Complex.norm_div`); hence $g(p)$ lies on the unit circle and has an azimuth (Mathlib, `Circle.exp_surjective`), and no continuous choice of azimuth is needed.
- Smoothness of $g(p)=(x+iy)/\sqrt{x^2+y^2}=(x+iy)\cdot\bigl(\sqrt{x^2+y^2}\bigr)^{-1}$ on the open set $V$ (Mathlib, `div_eq_mul_inv`): the coordinates are continuous linear maps (Mathlib, `ContinuousLinearMap.contDiff`, `Complex.ofRealCLM`), the radicand $x^2+y^2$ is a smooth polynomial in them and positive on $V$, so its square root is smooth and nonzero there (Mathlib, `ContDiffAt.sqrt`, `Real.sqrt_ne_zero'`), and its inverse and the product are smooth (Mathlib, `ContDiffAt.inv`, `ContDiffAt.mul`). As $g\ne0$, $g^{|n|}\ne0$ (Mathlib, `pow_ne_zero`), so $g^n$ is smooth: $g^n$ for $n\ge0$ and $(g^{|n|})^{-1}$ for $n<0$ (Mathlib, `ContDiffAt.pow`, `ContDiffAt.inv`, `zpow_neg`, `zpow_natCast`), with values in $U(1)$ (Mathlib, `Complex.norm_zpow`); its real and imaginary components are smooth (Mathlib, `Complex.reCLM`, `Complex.imCLM`, `ContDiffAt.continuousLinearMap_comp`), and smoothness at every point of the open set $V$ is smoothness on $V$ (Mathlib, `ContDiffAt.contDiffWithinAt`).

## Expansion

- Formalize the statement, derived here.

## Sources

- The overlap criterion is derived here. The angle and integer-power identities are Mathlib's [`Circle.exp_eq_exp`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Complex/Circle.lean#L74-L78) and [`Circle.exp_zsmul`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/Circle.lean#L151).
