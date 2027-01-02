# Quasicontinuous extension criterion on an open set

Let $\Omega\subseteq\mathbb R^n$ be open and $1<p<\infty$. A function $u$ on $\Omega$ belongs to $W^{1,p}_0(\Omega)$ if and only if there is a $p$-quasicontinuous function $v\in W^{1,p}(\mathbb R^n)$ with both properties:

- $v=u$ Lebesgue-almost everywhere in $\Omega$;
- $\operatorname{Cap}_p(\{x\in\mathbb R^n\setminus\Omega:v(x)\ne0\})=0$.

Here $p$-quasicontinuity means that for each $\varepsilon>0$ there is an open set of $p$-capacity less than $\varepsilon$ on whose complement $v$ is finite and continuous. The space $W^{1,p}_0(\Omega)$ is the closure of $C_c^\infty(\Omega)$ in the Sobolev norm.

For $A\subseteq\mathbb R^n$, $\operatorname{Cap}_p(A)$ is the infimum of the full energies

$$
\int_{\mathbb R^n}\bigl(|w|^p+|\nabla w|^p\bigr)\,dx
$$

of real $w\in W^{1,p}(\mathbb R^n)$ that are at least one Lebesgue-almost everywhere on some open neighborhood of $A$. The weak gradient has Euclidean length, and the infimum is $+\infty$ if there are no such functions.

## Depends on

- [W^{k,p}_0(U) and the dual of W^{1,p}_0(U)](../../../function-spaces/sobolev-spaces-and-variational-foundations/zero-boundary-sobolev-space-wkp0.md)
- [Sobolev space $W^{k,p}(\mathbb{R}^n)$](../../../function-spaces/sobolev-embedding-theorem/mem-sobolev-wk.md)
- [Weak derivative](../../../function-spaces/sobolev-embedding-theorem/is-weak-deriv.md)
- [Lebesgue integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)
- [Almost everywhere](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)
- [Topological space](../../../../Topology/topological-spaces/topological-space.md)
- [Continuous map between topological spaces](../../../../Topology/topological-spaces/continuous-map.md)
- [Test function on an open set](../../../partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/is-test-function-on.md)

## Proof depends on

- [Zero boundary values give a quasicontinuous extension vanishing outside the open set](zero-boundary-values-give-a-quasicontinuous-extension.md): the "only if" direction.
- [A quasicontinuous extension vanishing quasieverywhere outside the open set gives zero boundary values](quasicontinuous-extension-vanishing-outside-gives-zero-boundary-values.md): the "if" direction, applied to $v$, whose restriction to $\Omega$ equals $u$ almost everywhere.
- [Uniform limits of continuous functions are continuous](../../../../Topology/uniform-spaces/uniform-limit-theorem.md): quasiuniform convergence of the zero-extended test functions yields continuity on good complements.
- [Meyers–Serrin theorem (H = W)](../../../function-spaces/sobolev-spaces-and-variational-foundations/meyers-serrin-density-theorem.md): compactly supported Sobolev approximants inside the open set can be smoothed there.
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): controls the gradient terms when the capacitary cutoffs are removed.
- [Quasiuniformly convergent Sobolev subsequence](../../quasicontinuity-of-sobolev-functions/quasiuniformly-convergent-sobolev-subsequence.md): applied to the zero-extended test functions, it gives uniform convergence off open sets of arbitrarily small capacity.
- [Compact support after a capacitary cutoff](compact-support-after-a-capacitary-cutoff.md): the cutoff makes the positive-part truncation vanish almost everywhere outside a compact subset of the open set.

## Expansion

The two directions have pages, listed above, derived here along the outline of Kinnunen's proof (zero extension of smooth approximants and the quasiuniform subsequence for necessity; the capacitary cutoff, the reduction to bounded, nonnegative, compactly supported functions and the Sobolev-norm estimates for sufficiency). It remains to compare them with Theorems 4.33 and 4.34 of Kinnunen's notes.

## Sources

- Juha Kinnunen, *Sobolev Spaces* (Aalto University, 2026), [§4.5, Theorems 4.33–4.34 and proofs, pp. 114–117](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=117), and [Corollary 4.35, p. 117](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=120); [§1.9, Definition 1.23, p. 21](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=24), [§4.1, Definition 4.1, p. 92](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=95) and [§4.3, Definition 4.23 and Remark 4.24, p. 107](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=110) for conventions. The bounded-truncation reduction in step (1) of the proof of Theorem 4.34, p. 115, is posed as an exercise in that proof; the subsequent positive-part cutoff estimates on pp. 115–117 are worked out.
- Pinned Mathlib supplies the passage from [convergence in the $L^p$ seminorm to convergence in measure](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Function/ConvergenceInMeasure.lean#L449-L451) and [extraction of an almost-everywhere convergent subsequence](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Function/ConvergenceInMeasure.lean#L268-L271); these are inputs to the cutoff estimate, not a formalization of capacity removability.
