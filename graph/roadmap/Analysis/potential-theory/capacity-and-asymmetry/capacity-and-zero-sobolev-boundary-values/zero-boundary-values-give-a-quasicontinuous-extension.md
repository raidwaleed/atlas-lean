# Zero boundary values give a quasicontinuous extension vanishing outside the open set

Let $n\ge1$, $1<p<\infty$ and $\Omega\subseteq\mathbb R^n$ open, and let $u\in W^{1,p}_0(\Omega)$. Then there is a [$p$-quasicontinuous](../../quasicontinuity-of-sobolev-functions/sobolev-quasicontinuity.md) function $v:\mathbb R^n\to\mathbb R$ such that

- $v$ is a representative of the zero extension $Eu$ of $u$ (equal to $u$ on $\Omega$ and to $0$ on $\mathbb R^n\setminus\Omega$), which belongs to $W^{1,p}(\mathbb R^n)$; in particular $v=u$ Lebesgue-almost everywhere in $\Omega$;
- $v(x)=0$ for every $x\in\mathbb R^n\setminus\Omega$.

In particular $\operatorname{Cap}_p(\{x\in\mathbb R^n\setminus\Omega:v(x)\ne0\})=0$, the set being empty.

For $A\subseteq\mathbb R^n$, $\operatorname{Cap}_p(A)$ is the [inhomogeneous Sobolev capacity](../../../function-spaces/sobolev-spaces-and-variational-foundations/sobolev-capacity/inhomogeneous-sobolev-capacity.md): the infimum of $\int_{\mathbb R^n}(|w|^p+|\nabla w|^p)\,dx$ over real $w\in W^{1,p}(\mathbb R^n)$ that are at least one Lebesgue-almost everywhere on some open neighborhood of $A$, with the weak gradient of Euclidean length and the infimum of an empty class equal to $+\infty$.

## Depends on

- [W^{k,p}_0(U) and the dual of W^{1,p}_0(U)](../../../function-spaces/sobolev-spaces-and-variational-foundations/zero-boundary-sobolev-space-wkp0.md)
- [Sobolev space $W^{k,p}(\mathbb{R}^n)$](../../../function-spaces/sobolev-embedding-theorem/mem-sobolev-wk.md)
- [Sobolev quasicontinuity](../../quasicontinuity-of-sobolev-functions/sobolev-quasicontinuity.md)
- [Almost everywhere](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)

## Proof depends on

- [Zero extension preserves the Sobolev norm and extends each weak derivative](../../../function-spaces/sobolev-embedding-theorem/zero-extension-and-interior-approximation/isometry-of-zero-extension-for-zero-boundary-data.md), for the zero extensions of the approximating test functions
- [Quasiuniformly convergent Sobolev subsequence](../../quasicontinuity-of-sobolev-functions/quasiuniformly-convergent-sobolev-subsequence.md)
- [Uniform limits of continuous functions are continuous](../../../../Topology/uniform-spaces/uniform-limit-theorem.md)
- [Lebesgue outer measure is bounded by Sobolev capacity](../inhomogeneous-sobolev-capacity-balls-and-points/lebesgue-outer-measure-and-sobolev-capacity.md), so the exceptional set of capacity zero is Lebesgue-null

## Sources

- Juha Kinnunen, *Sobolev Spaces* (Aalto University, 2026), §4.5, proof of Theorem 4.33, pp. 114–115 (not read; unverified), for the necessity part of the quasicontinuous extension criterion.

The statement in this form and its proof are derived here.
