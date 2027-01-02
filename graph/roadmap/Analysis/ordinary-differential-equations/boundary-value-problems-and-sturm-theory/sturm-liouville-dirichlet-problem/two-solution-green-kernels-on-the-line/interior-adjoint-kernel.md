# Trivial adjoint kernel for the interior spectral isometry

Let $A$ be a separated self-adjoint realization of $\tau u=r^{-1}(-(pu')'+qu)$ in $H=L^2((a,b),r\,dx;\mathbb C)$ with $1/p,q,r$ real and locally integrable and $p,r>0$ almost everywhere. At $x_0\in(a,b)$ take the solutions $v=(c,s)^{\mathsf T}$ with data $(1,0),(0,1)$ in value and quasi-derivative. Use the corresponding Weyl matrix measure $d\Omega=R\,d\mu$ and the isometry $U:H\to K=L^2(\mathbb R,d\Omega)$ defined on compact spatial data by integration against $v(\lambda,x)r(x)\,dx$.

If $F\in\ker U^*$, then for every compact interval $J\subset\mathbb R$ and every $x\in(a,b)$,

$$
\int_J v(\lambda,x)^{\mathsf T}R(\lambda)F(\lambda)\,d\mu(\lambda)=0,
\qquad
\int_J v^{[1]}(\lambda,x)^{\mathsf T}R(\lambda)F(\lambda)\,d\mu(\lambda)=0.
$$

Here $v^{[1]}=(pc',ps')^{\mathsf T}$ uses the locally absolutely continuous representatives. The two tests at $x_0$ are the integrals over $J$ of the first and second entries of $RF$. The kernel is $\{0\}$ in $K$, and $U$ is surjective. Vanishing in $K$ means zero matrix-weighted norm, not necessarily that both entries of a representative vanish.

## Depends on

- [Interval projections for the interior solution pair](interior-interval-projections.md)
- [Interior Weyl matrix and its locally finite trace measure](interior-weyl-matrix-measure.md)
- [Interior initial data for the Sturm–Liouville equation](interior-initial-data.md)
- [Adjoint of a bounded operator between Hilbert spaces](../../../../operator-theory/bounded-operators/adjoints-projections-and-block-operators/hilbert-adjoint-operator.md)
- [Bochner integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Adjoint of the interior spectral isometry](interior-spectral-adjoint.md): the adjoint formula and interval projections, before surjectivity.
- [Interior initial data for the Sturm–Liouville equation](interior-initial-data.md): the two tests in (10.19).
- [Uniform bounds for interior solutions and their quasi-derivatives](interior-solution-bounds.md)
- [Quasi-derivative under a truncated spectral integral](truncated-spectral-quasi-derivative.md)
- [Rectangle uniqueness for measures on $\mathbb R^d$](../../../../../MeasureTheory/measures/uniqueness-of-measures-on-euclidean-space/eq-of-forall-ioc-eq.md): bounded restrictions of the component measures.
- [Orthogonal complement in a Hilbert space](../../../../hilbert-spaces/hilbert-projection-theorem/orthogonal-complement.md)

## Expansion

Attach the interval uniqueness step for the two locally integrable components of $RF$ in (10.19), including the null-space quotient, and the closed-range criterion for surjectivity of an isometry between two Hilbert spaces.

## Sources

- Jonathan Eckhardt, Fritz Gesztesy, Roger Nichols and Gerald Teschl, [*Weyl–Titchmarsh theory for Sturm–Liouville operators with distributional potentials*](https://www.mat.univie.ac.at/~gerald/ftp/articles/DistSL.pdf#page=34), Opuscula Math. 33 (2013), 467–563, authors' PDF, Hypothesis 2.1, p. 5; §10, (10.1), (10.8)–(10.12), pp. 32–33; proof of Theorem 10.2, the adjoint-kernel criterion and (10.17)–(10.19), p. 34. Take the extra coefficient and initial angle zero and $p>0$ almost everywhere.
