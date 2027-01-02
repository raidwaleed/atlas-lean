# A unitary reciprocal-quadratic transform with explicit spectral densities

On the complex Hilbert space $L^2(\mathbb R,dx)$ let $A$ be multiplication by $a(x)=1/(1+x^2)$. For $0 < s < 1$ set

$$
r(s)=\sqrt{\frac{1-s}{s}},\qquad
w(s)=\frac{1}{2s^{3/2}\sqrt{1-s}}.
$$

The following [multiplication model](bounded-self-adjoint-spectral-multiplica.md) uses Lebesgue measure on both spaces and the Euclidean norm on $\mathbb C^2$. The map

$$
U:L^2(\mathbb R,dx)\longrightarrow L^2((0,1),ds;\mathbb C^2),
\qquad (Uf)(s)=\sqrt{w(s)}\,\bigl(f(r(s)),f(-r(s))\bigr)
$$

is well defined on almost-everywhere classes and unitary onto the indicated space. It satisfies $UAU^{-1}=M_s$, where $(M_s h)(s)=s h(s)$. For every bounded Borel function $b:\mathbb R\to\mathbb C$, the operator $b(A)$ multiplies by $b\circ a$ and $U b(A)U^{-1}$ multiplies both coordinates by $b(s)$.

For $f\in L^2(\mathbb R,dx)$, let $\mu_f(B)=\|P_A(B)f\|^2$ for Borel sets $B\subseteq\mathbb R$, where $P_A$ is the spectral resolution of $A$. This measure is absolutely continuous with density

$$
\frac{d\mu_f}{ds}(s)=
\begin{cases}
w(s)\bigl(|f(r(s))|^2+|f(-r(s))|^2\bigr), & 0 < s < 1,\\
0, & s\notin(0,1).
\end{cases}
$$

There are no atoms at either endpoint. The spectrum of $A$ is $[0,1]$ and is entirely absolutely continuous: the absolutely continuous spectral subspace is the whole space, and the pure point and singular continuous spectral subspaces are both zero.

## Depends on

- [Multiplication operator on $L^2$](../../integral-and-multiplication/multiplication-operators-on-l/lp-mul-clm.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Inner product on a finite Euclidean sum](../../../hilbert-spaces/hilbert-direct-sum-finite.md)
- [Projection-valued measures on a Hilbert space](../spectral-measures-and-integrals/projection-valued-measures.md)
- [Scalar spectral measure of a vector](exists-spectral-measure.md)
- [Spectral integration against a projection-valued measure](../spectral-measures-and-integrals/spectral-integration-against-a-pvm.md)
- [Absolutely continuous, singular continuous and pure point spectral subspaces](../spectrum-of-self-adjoint-operators/spectral-subspaces-of-the-three-measure-types.md)

## Proof depends on

- [Change of variables in the Lebesgue integral on the line](../../../real-functions/integration/change-of-variables-on-an-interval.md)
- [Monotone convergence](../../../../MeasureTheory/integration/monotone-convergence-theorem/monotone-convergence-integrals.md)
- [Spectrum of a measurable multiplication operator via its essential range](../../integral-and-multiplication/multiplication-operators-on-l/spectrum-lp-mul-clm-of-measurable.md)
- [Spectral resolution and measurable calculus](../spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md)

## Sources

The transform, density and spectral conclusions are derived here.

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=131), AMS Graduate Studies in Mathematics 157 (2014), §3.3, Problem 3.20, printed p. 119, for the operator only (not read; unverified).
