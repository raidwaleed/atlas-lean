# The semigroup of a self-adjoint operator bounded from below

Let $A$ be a self-adjoint operator with domain $D(A)$ on a complex Hilbert space $H$, and let $a\in\mathbb R$ satisfy $\langle x,Ax\rangle\ge a\|x\|^2$ for all $x\in D(A)$. For $t\ge0$ let $e^{-tA}$ be the operator given by the spectral calculus of $A$ and the function $\lambda\mapsto e^{-t\lambda}$, which is bounded on the spectrum of $A$. Then:

1. $e^{-tA}$ is a bounded self-adjoint operator on $H$ with $\|e^{-tA}\|\le e^{-ta}$, and $e^{-0A}=I$ and $e^{-(s+t)A}=e^{-sA}e^{-tA}$ for $s,t\ge0$.
2. For every $x\in H$ the map $t\mapsto e^{-tA}x$ is norm-continuous on $[0,\infty)$.
3. For $x\in D(A)$ and $t\ge0$, $e^{-tA}x\in D(A)$ and $Ae^{-tA}x=e^{-tA}Ax$.
4. For $x\in H$ the quotient $(e^{-hA}x-x)/h$ has a norm limit as $h\to0^+$ if and only if $x\in D(A)$, and the limit is then $-Ax$.

For real $c$, $A-c$ is self-adjoint on $D(A)$ with the lower bound $a-c$, and $e^{-t(A-c)}=e^{tc}e^{-tA}$ for $t\ge0$.

## Depends on

- [Hilbert space](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Densely defined Hilbert operators and their adjoints](../../densely-defined-hilbert-operators-and-adjoints.md)
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md)

## Proof depends on

- [Spectral integration against a projection-valued measure](../../spectral-measures-and-integrals/spectral-integration-against-a-pvm.md)
- [Spectral characterization of a lower bound](../../../positivity-and-schr-dinger-ground-states/spectral-lower-bound-criterion.md)
- [Dominated convergence theorem along a countably generated filter](../../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)

## Expansion

The statement in this form and its proof are derived here; no further steps need pages.

## Related results

- [The unitary exponential of a self-adjoint operator](unitary-exponential-and-its-domain.md)
- [Strongly continuous contraction semigroups, generators and cores](../../../strongly-continuous-contraction-semigroups.md): for $a\ge0$ the operators $e^{-tA}$ form such a semigroup, with generator $-A$.

## Sources

The statement in this form and its proof are derived here from the spectral theorem.
