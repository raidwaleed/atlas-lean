# Stein–Weiss theorem on subharmonic powers of the gradient of a harmonic function

Let $n\ge2$, let $\Omega\subseteq\mathbb R^n$ be open, and let $u\colon\Omega\to\mathbb R$ be harmonic, that is, twice continuously differentiable with $\Delta u=0$. Let $|\nabla u|$ be the Euclidean length of the gradient, and let $q$ be a real number with

$$
q>0\qquad\text{and}\qquad q\ge\frac{n-2}{n-1}.
$$

Then $|\nabla u|^q$ is a [continuous subharmonic function](../../../../potential-theory/perron-method-and-harmonic-measure/continuous-subharmonic-function.md) on $\Omega$. More precisely, for every $x\in\Omega$ and every $r>0$ such that the closed ball with centre $x$ and radius $r$ lies in $\Omega$, $|\nabla u(x)|^q$ is at most the average of $|\nabla u|^q$ on the sphere $\partial B(x,r)$ with respect to surface measure.

In particular some exponents $q<1$ are allowed in every dimension $n\ge2$, since $(n-2)/(n-1)<1$.

## Expansion

The following proof is not part of the statement. The function $u$ is infinitely differentiable. Let $F=\nabla u$, let $H$ be the matrix of the second partial derivatives of $u$ at a point of $\Omega$, and let $\|H\|^2$ be the sum of the squares of its entries. The matrix $H$ is symmetric and its trace is $\Delta u=0$.

*An inequality for $H$.* Let $\mu$ be an eigenvalue of $H$ of largest absolute value. The other $n-1$ eigenvalues, counted with multiplicity, have sum $-\mu$, and the sum of the squares of all eigenvalues is $\|H\|^2$. The Cauchy–Schwarz inequality gives $\mu^2\le(n-1)(\|H\|^2-\mu^2)$, that is, $\mu^2\le\frac{n-1}n\|H\|^2$. Hence $|Hv|^2\le\frac{n-1}n\|H\|^2|v|^2$ for every $v\in\mathbb R^n$.

*A regularised power.* For $\varepsilon>0$ let $s=\varepsilon^2+|F|^2$ and $w_\varepsilon=s^{q/2}$, an infinitely differentiable function on $\Omega$. Each component of $F$ is harmonic, so differentiating twice gives

$$
\Delta w_\varepsilon=q\,s^{q/2-1}\Bigl(\|H\|^2+(q-2)\,\frac{|HF|^2}{s}\Bigr).
$$

If $q\ge2$, the bracket is nonnegative. If $q<2$, then $|HF|^2/s\le\frac{n-1}n\|H\|^2$ by the inequality above, so the bracket is at least $\|H\|^2\bigl(1-(2-q)\frac{n-1}n\bigr)$, which is nonnegative because $2-q\le2-\frac{n-2}{n-1}=\frac n{n-1}$. So $\Delta w_\varepsilon\ge0$ on $\Omega$, also at the zeros of $F$.

*Mean values.* Let the closed ball with centre $x$ and radius $r$ lie in $\Omega$. Since $\Omega$ is open, the same holds for some radius $R>r$. For $0<t<R$ let $M(t)$ be the average of $w_\varepsilon$ on $\partial B(x,t)$. Its derivative is the integral of $\Delta w_\varepsilon$ over $B(x,t)$ divided by the area of $\partial B(x,t)$, so $M$ is nondecreasing. By continuity $M(t)\to w_\varepsilon(x)$ as $t\to0$, hence $w_\varepsilon(x)\le M(r)$. As $\varepsilon\to0$, $w_\varepsilon\to|F|^q$ uniformly on the closed ball, because $(\varepsilon,\tau)\mapsto(\varepsilon^2+\tau^2)^{q/2}$ is uniformly continuous on bounded subsets of $[0,\infty)^2$. This gives the inequality for $|\nabla u|^q$.

- Source-check: look in the article of Stein and Weiss for the subharmonicity of a power of the length of a gradient of a harmonic function, compare the range of exponents with the one above and give the place.

## Depends on

- [Continuous subharmonic function on an open subset of $\mathbb{R}^n$](../../../../potential-theory/perron-method-and-harmonic-measure/continuous-subharmonic-function.md)
- [Is Harmonic On](../../../../potential-theory/uniqueness-and-growth-of-harmonic-functions/amr22-problem3027/is-harmonic-on.md)

## Proof depends on

- [Harmonic functions are smooth](../../../../potential-theory/regularity-of-harmonic-functions/harmonic-functions-are-smooth.md)
- [Radius derivative of the spherical mean](../../../../potential-theory/regularity-of-harmonic-functions/spherical-mean-radius-derivative.md)
- [Spectral theorem for Hermitian matrices](../../../../../LinearAlgebra/eigenvalues-and-canonical-forms/canonical-and-normal-forms-of-matrices/spectral-theorem-for-hermitian-matrices.md): for real symmetric matrices.
- [Cauchy–Schwarz inequality in an inner product space](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)

## Sources

- E. M. Stein and G. Weiss, "On the theory of harmonic functions of several variables. I. The theory of $H^p$-spaces", Acta Math. 103 (1960), 25–62 (not read; unverified).
