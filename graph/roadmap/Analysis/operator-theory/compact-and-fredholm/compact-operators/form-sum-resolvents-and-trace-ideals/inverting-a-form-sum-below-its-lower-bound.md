# Inverting a form sum below its lower bound

Let $A\ge\gamma I$ be self-adjoint on a separable complex Hilbert space $H$, with form $q_A$ on $Q=D((A-\gamma I)^{1/2})$. Let $v$ be a Hermitian sesquilinear form on $Q$, linear in its second argument, with

$$|v(u,u)|\le a\|(A-\gamma I)^{1/2}u\|^2+b\|u\|^2\qquad(u\in Q),\quad 0\le a<1,\quad b\ge0.$$

Let $S$ represent $q_A+v$ on $Q$. For real $\lambda>b-\gamma$ put $P=(A+\lambda I)^{-1/2}$. Suppose $C$ is a bounded operator on $H$ satisfying $\langle x,Cy\rangle=v(Px,Py)$ for $x,y\in H$. Then $I+C$ has a bounded inverse, $-\lambda$ belongs to both resolvent sets, and

$$(S+\lambda I)^{-1}=P(I+C)^{-1}P.$$

## Depends on

- [Densely defined Hilbert operators and their adjoints](../../../spectral-theory/densely-defined-hilbert-operators-and-adjoints.md)
- [Separable space](../../../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md)
- [Lower bound for a symmetric Hilbert-space operator](../../../spectral-theory/partial-hilbert-operators/unitary-evolution-and-product-formulas/lower-bound-of-a-symmetric-operator.md)
- [Spectral form domain and quadratic form of a self-adjoint operator](../../../eigenvalue-inequalities/trial-space-estimates-for-self-adjoint-operators/spectral-form-domain-of-a-self-adjoint-operator.md)
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../../spectral-theory/spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md)
- [Resolvent set of an operator with a domain](../../../eigenvalue-inequalities/trial-space-estimates-for-self-adjoint-operators/resolvent-set-of-an-operator-with-a-domain.md)
- [Shifted norm of a semibounded Hermitian form](../../../spectral-theory/partial-hilbert-operators/quadratic-forms-and-friedrichs-extension/shifted-norm-of-a-semibounded-form.md)
- [Operator representing a closed semibounded form](../../../spectral-theory/partial-hilbert-operators/quadratic-forms-and-friedrichs-extension/operator-representing-a-closed-semibounded-form.md)
- [Relative form compactness at a real shift](../../resolvent-differences-for-line-potentials/relative-form-compactness.md): the representative at a real shift is used here without the compactness condition.
- [Bounded linear operator between normed spaces, and its operator norm](../../../bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md)

## Proof depends on

- [Spectral form domain as a shifted completion](../../../spectral-theory/partial-hilbert-operators/quadratic-forms-and-friedrichs-extension/spectral-form-domain-as-a-completion.md): with lower bound $\gamma$, the shifted form norm makes $Q$ complete. It contains the dense domain of $A$.
- [KLMN closure of a relatively bounded form sum](../../resolvent-differences-for-line-potentials/klmn-closed-form-sum.md): the nonnegative part $q_A[u]-\gamma\|u\|^2$ equals $\|(A-\gamma I)^{1/2}u\|^2$. The sum on $Q$ is closed with lower bound $\gamma-b$.
- [Spectral characterization of a lower bound](../../../positivity-and-schr-dinger-ground-states/spectral-lower-bound-criterion.md): the spectra start no lower than $\gamma$ and $\gamma-b$, respectively, since on $D(S)$ the form gives $\langle u,Su\rangle$.
- [The spectrum of a self-adjoint operator from its interval projections](../../../spectral-theory/spectrum-of-self-adjoint-operators/the-spectrum-from-projections-of-open-intervals.md): the projection of $A$ on its spectrum is the identity, so only $t\ge\gamma$ matters.
- [Multiplication representation of a self-adjoint operator on a separable Hilbert space](../../../spectral-theory/spectral-measures-and-integrals/separable-unbounded-spectral-multiplication.md): in multiplication coordinates $P$ multiplies by $(t+\lambda)^{-1/2}$. It maps $H$ onto $Q$: its inverse on $Q$ multiplies by $(t+\lambda)^{1/2}$, whose square differs from $t-\gamma$ by a positive constant.
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../../spectral-theory/spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md): $P$ is bounded and self-adjoint, with $P^2=(A+\lambda I)^{-1}$. In these coordinates $q_A[Px]+\lambda\|Px\|^2=\|x\|^2$.
- [Polarization of a complex sesquilinear form](../../../spectral-theory/partial-hilbert-operators/quadratic-forms-and-friedrichs-extension/sesquilinear-diagonal-polarization.md): the last equality gives $q_A(Px,Py)+\lambda\langle Px,Py\rangle=\langle x,y\rangle$.
- [Norm of a Hermitian form between two resolvent square roots](../../../../operator-algebras/banach-algebras-and-functional-calculus/powers-and-square-roots-of-positive-operators/shift-monotonicity-for-half-resolvent-form-norms.md): $\|C\|\le\max\{a,b/(\lambda+\gamma)\}<1$.
- [Bounded perturbations of a closed operator with bounded inverse](../../../bounded-operators/density-of-invertible-operators/sharp-invertibility-radius-for-bounded-perturbations.md): perturb the identity by $C$.
- [Operator representing a closed semibounded form](../../../spectral-theory/partial-hilbert-operators/quadratic-forms-and-friedrichs-extension/operator-representing-a-closed-semibounded-form.md): for $u=(S+\lambda I)^{-1}f$ and every $h\in Q$, the domain formula gives $(q_A+v)(h,u)+\lambda\langle h,u\rangle=\langle h,f\rangle$.

## Expansion

Write $u=Py$ and test with $h=Px$. The equation becomes $\langle x,(I+C)y\rangle=\langle x,Pf\rangle$ for every $x\in H$. Thus $y=(I+C)^{-1}Pf$. The two factors $P$ have different jobs: one turns arbitrary vectors into form tests, the other recovers $u$ from its form coordinates. Neither step requires $u\in D(A)$.

## Sources

- Gerald Teschl, *Mathematical Methods in Quantum Mechanics*, 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §6.5, Theorems 6.24 and 6.25, pp. 175–176 (not read; unverified). Source check: compare the shift convention and the placement of the two inverse square roots in (6.44).
