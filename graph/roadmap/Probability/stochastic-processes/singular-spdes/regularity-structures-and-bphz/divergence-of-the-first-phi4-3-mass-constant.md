# Order of the first $\Phi^4_3$ mass constant for a local kernel on the whole space

Let $G(t,x)=(4\pi t)^{-3/2}e^{-|x|^2/(4t)}$ for $t>0$ and $G(t,x)=0$ for $t\le0$ be the heat kernel on $\mathbb R\times\mathbb R^3$. Let $K:\mathbb R^4\setminus\{0\}\to\mathbb R$ be smooth with bounded support and equal to $G$ in a neighbourhood of $0$. Let $\rho:\mathbb R^4\to\mathbb R$ be smooth with compact support and integral $1$, and put $\rho_\varepsilon(t,x)=\varepsilon^{-5}\rho(\varepsilon^{-2}t,\varepsilon^{-1}x)$ for $0<\varepsilon\le1$. Then

$$
c_1^\varepsilon:=\int_{\mathbb R^4}(\rho_\varepsilon*K)(z)^2\,dz=\frac1\varepsilon\int_{\mathbb R^4}(\rho*G)(z)^2\,dz+O(1)\qquad(\varepsilon\downarrow0),
$$

and the integral on the right side is finite and positive. So $\varepsilon c_1^\varepsilon$ converges to $C_\rho=\int(\rho*G)^2$, a positive number that depends on the mollifier $\rho$.

Let $\xi$ be space-time white noise on $\mathbb R\times\mathbb R^3$, a centred Gaussian family $\xi(f)$, $f\in L^2(\mathbb R^4)$, with $\mathbb E[\xi(f)\xi(g)]=\int fg$, and let $\xi_\varepsilon$ stand for the mollification $\rho_\varepsilon*\xi$. Then $c_1^\varepsilon$ is the variance of $(K*\xi_\varepsilon)(z)$ at every point $z$, where $(K*\xi_\varepsilon)(z)$ is defined as $\xi$ applied to the function $z'\mapsto(\rho_\varepsilon*K)(z-z')$ in $L^2(\mathbb R^4)$. This is a version on the whole space, with a local kernel, of the first renormalization constant of the [dynamic $\Phi^4_3$ model](phi4-3-local-well-posedness-via-regularity-structures.md), the one that is subtracted from $\Psi^2$. The statement does not identify it with the constant of the periodic model.

## Depends on

- The convolution of an integrable or locally integrable function with a smooth function of compact support (`MeasureTheory.convolution` in Mathlib)

## Proof depends on

- The estimate $\|f*g\|_{L^2(\mathbb R^d)}\le\|f\|_{L^1(\mathbb R^d)}\|g\|_{L^2(\mathbb R^d)}$ for $d=3$ and $d=4$, from the inequality of Cauchy and Schwarz with the weight $|f|$ and Tonelli's theorem; for the real line see [Young's inequality for the convolution of an integrable and a square-integrable function on the real line](../../../../Analysis/harmonic-analysis/fourier-transform/convolution-operators-with-integrable-kernels/young-s-inequality-for-l1-and-l2-convolution.md)
- [Hölder's inequality for functions with values in $[0, \infty]$](../../../../MeasureTheory/lp-spaces/h-lder-and-minkowski-inequalities-for-integrals/h-lder-s-inequality/lintegral-mul-le-lp-mul-lq.md), with both exponents equal to $2$
- Tonelli's theorem (`MeasureTheory.lintegral_lintegral_swap` in Mathlib)

## Expansion

- Identify $c_1^\varepsilon$ with the first constant of the periodic model, for a kernel $K$ with small support, and compare it with the section on the dynamic $\Phi^4_3$ model of the article cited below.
- Give the second constant, of the order $\log\varepsilon^{-1}$, a page of the same kind.

## Sources

- M. Hairer, *A theory of regularity structures*, Invent. Math. 198 (2014), 269–504, [Springer](https://doi.org/10.1007/s00222-014-0505-4), Section 10.5 (not read; unverified): background, for the two renormalization constants of the $\Phi^4_3$ model.
- The statement in this form and its proof are derived here.
