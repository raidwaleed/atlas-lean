# Interior Weyl matrix and its locally finite trace measure

Let $A$ be a separated self-adjoint realization of $\tau u=r^{-1}(-(pu')'+qu)$ in $H=L^2((a,b),r\,dx;\mathbb C)$, where $1/p,q,r$ are real and locally integrable and $p,r>0$ almost everywhere. At $x_0\in(a,b)$ let $c,s$ have data $(1,0),(0,1)$ in value and quasi-derivative for $\tau u=zu$.

For nonreal $z$, let $c-m_-(z)s$ on the left and $c+m_+(z)s$ on the right be the solutions square integrable near their respective outer endpoints and satisfying the boundary condition of $A$ there, if imposed. The associated Weyl matrix is

$$
M(z)=\frac{1}{m_+(z)+m_-(z)}
\begin{pmatrix}
-1 & (m_-(z)-m_+(z))/2 \\
(m_-(z)-m_+(z))/2 & m_-(z)m_+(z)
\end{pmatrix}.
$$

Its positive matrix measure $\Omega$ has the following values on bounded half-open intervals, with $\operatorname{Im}M=(M-M^*)/(2i)$:

$$
\Omega((u,w])=\lim_{\delta\downarrow0}\lim_{\varepsilon\downarrow0}
\frac1\pi\int_{u+\delta}^{w+\delta}\operatorname{Im}M(t+i\varepsilon)\,dt
\qquad (u,w\in\mathbb R,\ u<w).
$$

The trace $\mu=\Omega_{11}+\Omega_{22}$ is a positive Borel measure on $\mathbb R$, locally finite: $\mu((u,w])<\infty$ for all such $u,w$. It is the representing measure of $\operatorname{tr}M$ and satisfies $\int_{\mathbb R}(1+\lambda^2)^{-1}\,d\mu(\lambda)<\infty$. There is a measurable real symmetric density $d\Omega=R\,d\mu$ with $R\ge0$ and $\operatorname{tr}R=1$ almost everywhere for $\mu$.

Write $K=L^2(\mathbb R,d\Omega)$ for the Hilbert space of measurable columns $F:\mathbb R\to\mathbb C^2$ with finite squared norm $\int F^*RF\,d\mu$, identifying columns whose difference has squared norm zero. The inner product here is linear in the second argument.

## Depends on

- [Canonical Green kernel from endpoint solutions](../../../../operator-theory/integral-and-multiplication/square-integrable-kernels/diagonal-green-kernel-tests/canonical-green-kernel-from-endpoint-solutions.md): separated realization and endpoint conditions.
- [Interior initial data for the Sturm–Liouville equation](interior-initial-data.md)
- [Real-line representing data of a Herglotz–Nevanlinna function](../../../../complex-analysis/geometric-function-theory/holomorphic-self-maps-of-the-upper-half-plane/imaginary-axis-growth-and-representing-measures/representing-data-on-the-real-line.md)
- [Positive operator on a real or complex inner product space](../../../../operator-theory/bounded-operators/positive-operator-hilbert.md)
- [Borel σ-algebra](../../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Measure](../../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure.md)
- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Bochner integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Uniform bounds for interior solutions and their quasi-derivatives](interior-solution-bounds.md)
- [Lagrange identity at the endpoints](../boundary-data-for-sturm-liouville-operators/lagrange-identity-at-the-endpoints.md)
- [Interval inversion and unique representing data](../../../../complex-analysis/geometric-function-theory/holomorphic-self-maps-of-the-upper-half-plane/boundary-recovery-of-herglotz-measures/interval-inversion-and-unique-representing-data.md): scalar inversion, with half weight at each endpoint.

## Expansion

Attach the half-interval Weyl functions with the signs in (10.2), the matrix Herglotz representation (10.6) allowing a nonnegative linear coefficient, and the trace-density construction (10.8)–(10.10). Include completeness of the quotient in the matrix norm.

## Sources

- Jonathan Eckhardt, Fritz Gesztesy, Roger Nichols and Gerald Teschl, [*Weyl–Titchmarsh theory for Sturm–Liouville operators with distributional potentials*](https://www.mat.univie.ac.at/~gerald/ftp/articles/DistSL.pdf#page=32), Opuscula Math. 33 (2013), 467–563, authors' PDF, Hypothesis 2.1 and (2.1)–(2.3), p. 5; (8.1), p. 24, and Corollary 8.5, pp. 26–27; §10, (10.1)–(10.10), pp. 32–33, in particular the finite interval matrices (10.7) and their trace; (10.26), p. 35, for the trace function and its measure. Use zero extra coefficient, $p>0$ almost everywhere and zero initial angle.
- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=133), author's online second edition, AMS Graduate Studies in Mathematics 157 (2014), §3.4, Theorem 3.20, (3.94)–(3.95), p. 121, for the weighted mass of a representing measure; §9.6, (9.100), p. 245, and (9.102)–(9.104), p. 246, for the inner product and endpoint signs.
