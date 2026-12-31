# A quasicontinuous extension vanishing quasieverywhere outside the open set gives zero boundary values

Let $n\ge1$, $1<p<\infty$ and $\Omega\subseteq\mathbb R^n$ open. Let $v:\mathbb R^n\to[-\infty,+\infty]$ be [$p$-quasicontinuous](../../quasicontinuity-of-sobolev-functions/sobolev-quasicontinuity.md) and a representative of a function in $W^{1,p}(\mathbb R^n)$, and suppose that

$$\operatorname{Cap}_p(\{x\in\mathbb R^n\setminus\Omega:v(x)\ne0\})=0 .$$

Then the restriction of $v$ to $\Omega$ belongs to $W^{1,p}_0(\Omega)$.

For $A\subseteq\mathbb R^n$, $\operatorname{Cap}_p(A)$ is the [inhomogeneous Sobolev capacity](../../../function-spaces/sobolev-spaces-and-variational-foundations/sobolev-capacity/inhomogeneous-sobolev-capacity.md): the infimum of $\int_{\mathbb R^n}(|w|^p+|\nabla w|^p)\,dx$ over real $w\in W^{1,p}(\mathbb R^n)$ that are at least one Lebesgue-almost everywhere on some open neighborhood of $A$, with the weak gradient of Euclidean length and the infimum of an empty class equal to $+\infty$.

## Depends on

- [W^{k,p}_0(U) and the dual of W^{1,p}_0(U)](../../../function-spaces/sobolev-spaces-and-variational-foundations/zero-boundary-sobolev-space-wkp0.md)
- [Sobolev space $W^{k,p}(\mathbb{R}^n)$](../../../function-spaces/sobolev-embedding-theorem/mem-sobolev-wk.md)
- [Inhomogeneous Sobolev capacity](../../../function-spaces/sobolev-spaces-and-variational-foundations/sobolev-capacity/inhomogeneous-sobolev-capacity.md)
- [Sobolev quasicontinuity](../../quasicontinuity-of-sobolev-functions/sobolev-quasicontinuity.md)

## Proof depends on

- [Compact support after a capacitary cutoff](compact-support-after-a-capacitary-cutoff.md)
- [Small bounded cutoffs in a fixed Sobolev gradient term](small-bounded-cutoffs-in-a-fixed-sobolev-gradient-term.md), for an almost-everywhere convergent subsequence of the cutoffs
- [Compact interior support gives zero Sobolev boundary values](../../../function-spaces/sobolev-embedding-theorem/zero-extension-and-interior-approximation/compact-interior-support-gives-zero-boundary-values.md)
- [Weak gradients of the positive and negative parts](../../../function-spaces/sobolev-spaces-and-variational-foundations/composition-and-truncation/weak-gradients-of-the-positive-and-negative-parts.md)
- [Strong approximation by symmetric truncations](../../../function-spaces/sobolev-spaces-and-variational-foundations/composition-and-truncation/strong-approximation-by-symmetric-truncations.md), for the reduction to bounded functions
- [Sobolev-norm convergence under expanding-ball cutoffs](../../../function-spaces/sobolev-embedding-theorem/zero-extension-and-interior-approximation/sobolev-norm-convergence-under-expanding-ball-cutoffs.md), for the reduction to compactly supported functions
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)

## Sources

- Juha Kinnunen, *Sobolev Spaces* (Aalto University, 2026), §4.5, Theorem 4.34 and its proof, pp. 115–117 (not read; unverified), for the sufficiency part of the quasicontinuous extension criterion.

The statement in this form and its proof are derived here.
