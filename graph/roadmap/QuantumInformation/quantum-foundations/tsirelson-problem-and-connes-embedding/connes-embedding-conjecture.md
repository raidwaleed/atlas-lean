# The Connes embedding conjecture

The *Connes embedding conjecture* asserts that, for every hyperfinite $\mathrm{II}_1$ factor $\mathcal{R}$ on a separable complex Hilbert space, with trace $\tau_{\mathcal{R}}$, and every free ultrafilter $\omega$ on $\mathbb{N}$, every [von Neumann algebra](../../../Analysis/operator-algebras/von-neumann-algebras/concrete-von-neumann-algebras/a-star-subalgebra-equal-to-its-double-commutant.md) $M$ on a separable complex Hilbert space, with a faithful normal tracial state $\tau$, admits a trace-preserving embedding into the [tracial ultrapower](../../../Analysis/operator-algebras/von-neumann-algebras/generation-and-invariants-of-finite-von-neumann/ultraproduct-factor-questions/tracial-ultrapower.md) $(\mathcal{R}^\omega, \tau_\omega)$.

The terms have the following meaning.

- A linear functional $\tau : M \to \mathbb{C}$ is a [faithful normal tracial state](../../../Analysis/operator-algebras/von-neumann-algebras/generation-and-invariants-of-finite-von-neumann/faithful-normal-tracial-state.md) if $\tau(x^*x) \ge 0$ and $\tau(xy) = \tau(yx)$ for all $x, y \in M$, $\tau(1) = 1$, $\tau(x^*x) = 0$ only for $x = 0$, and $\tau(a)$ is the supremum of $\tau(S)$ whenever $S$ is a nonempty upward directed set of positive elements of $M$ with least upper bound $a$ in $M$.
- $\mathcal{R}$ with the trace $\tau_{\mathcal{R}}$ is a hyperfinite $\mathrm{II}_1$ factor if $\tau_{\mathcal{R}}$ is a faithful normal tracial state on $\mathcal{R}$, the center of $\mathcal{R}$ consists of the scalar multiples of the identity, $\mathcal{R}$ is infinite-dimensional, and $\mathcal{R}$ is [generated](../../../Analysis/operator-algebras/von-neumann-algebras/generated/generated-by.md), as a von Neumann algebra, by the union of an increasing sequence of finite-dimensional unital $*$-subalgebras.
- The ultrafilter $\omega$ is free if it contains the complement of every finite set.
- $\mathcal{R}^\omega$ is the quotient of the $*$-algebra of the bounded sequences $(x_n)_{n \in \mathbb{N}}$ in $\mathcal{R}$ by the two-sided ideal of those with $\lim_{n \to \omega} \tau_{\mathcal{R}}(x_n^* x_n) = 0$, and $\tau_\omega$ takes the class of $(x_n)$ to $\lim_{n \to \omega} \tau_{\mathcal{R}}(x_n)$.
- A trace-preserving embedding of $(M, \tau)$ is an injective unital $*$-homomorphism $\Phi : M \to \mathcal{R}^\omega$ with $\tau_\omega(\Phi(x)) = \tau(x)$ for every $x \in M$.

## Remarks

**The source's claims beyond the statement above.** The conjecture is equivalent to the following: for every $M$ and $\tau$ as above, the moments of self-adjoint elements of $M$ are approximated by moments of self-adjoint matrices; see [Matrix form of the Connes embedding conjecture](../../../Analysis/operator-algebras/von-neumann-algebras/generation-and-invariants-of-finite-von-neumann/matrix-form-of-the-connes-embedding-conjecture.md).

The conjecture is usually stated for one hyperfinite $\mathrm{II}_1$ factor $\mathcal{R}$ and one free ultrafilter $\omega$. The same equivalence holds for each fixed choice of $\mathcal{R}$ and $\omega$. The condition on moments mentions neither of them, so the choice does not matter; this last step is derived here.

The [negation of the Connes embedding conjecture](negation-of-the-connes-embedding-conjecture.md) has been claimed in a preprint, "MIP* = RE" by Ji, Natarajan, Vidick, Wright and Yuen (arXiv:2001.04383v4, 16 October 2026; see Sources), which states that, by an implication of Fritz and Junge et al., Connes' embedding problem is false (p. 6). The deduction runs through Fritz (Theorem 4.1, p. 17) and the equivalence of the QWEP conjecture with the Connes embedding conjecture (Fritz, p. 8, crediting Kirchberg; Ozawa, Theorem 1.1). The source is a preprint; no published version is listed.

Ji, Natarajan, Vidick, Wright and Yuen, arXiv:2001.04383v4 (dated 16 October 2026), abstract: building on (Fritz, Rev. Math. Phys. 2012) and (Junge et al., J. Math. Phys. 2011), their results disprove Connes' embedding conjecture, a conjecture of von Neumann algebra theory. The arXiv listing states the paper was accepted to Annals of Mathematics (arXiv:2001.04383v4, listing read 8 December 2026).

## Sources

- Alain Connes, "Classification of injective factors. Cases II_1, II_infinity, III_lambda, lambda not 1", Annals of Mathematics 104 (1976).
- Narutaka Ozawa, "About the Connes embedding conjecture: algebraic approaches", Japanese Journal of Mathematics 8 (2013).
- Zhengfeng Ji, Anand Natarajan, Thomas Vidick, John Wright, Henry Yuen, "MIP* = RE", arXiv:2001.04383v4 (dated 16 October 2026), abstract, <https://arxiv.org/abs/2001.04383v4>. The arXiv listing states the paper was accepted to Annals of Mathematics (arXiv:2001.04383v4, listing read 8 December 2026). The source is a preprint; no published version is listed.
- Zhengfeng Ji, Anand Natarajan, Thomas Vidick, John Wright, Henry Yuen, "MIP* = RE", Communications of the ACM 64(11) (2021), Research Highlights, <https://cacm.acm.org/research/mip-re/>: a summary of the paper, under the co-chairs' note "The following paper is unusual in that it is still under review." (emphasis not reproduced).
- Tobias Fritz, "Tsirelson's problem and Kirchberg's conjecture", Reviews in Mathematical Physics 24 (2012), <https://doi.org/10.1142/S0129055X12500122>: Appendix D (p. 49), Theorem 4.1 (p. 17) and the entry on Connes' embedding conjecture in the list of relevant literature (p. 8). Locators are those of arXiv:1008.1168v6, <https://arxiv.org/abs/1008.1168v6>.
- Narutaka Ozawa, "About the QWEP conjecture", International Journal of Mathematics 15(5) (2004), 501–530, <https://doi.org/10.1142/S0129167X04002417>: Theorem 1.1. Locators are those of arXiv:math/0306067v2, <https://arxiv.org/abs/math/0306067v2>.
