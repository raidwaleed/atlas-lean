# Efficient influence function as the orthogonal projection onto the tangent space

For a pathwise differentiable functional on a semiparametric model, all influence functions have the same orthogonal projection onto the tangent space. This projection is itself an influence function, and it has the least variance among all influence functions.

Let $\mathcal{P}$ be a family of probability distributions on a measurable space that contains $P_0$, let $\mathcal{T} \subseteq L^2_0(P_0)$ be its [tangent space](parametric-submodels-and-semiparametric-tangent-space.md) at $P_0$, the closed linear span of the scores of the regular submodels through $P_0$, and let $\psi : \mathcal{P} \to \mathbb{R}$ be pathwise differentiable at $P_0$. Elements of $L^2_0(P_0)$ that are equal $P_0$-almost surely are identified.

**Theorem (Newey 1990; van der Vaart 1998, Lemma 25.19).**

1. **Existence and uniqueness:** There exists a unique influence function $\tilde{\psi}$ of $\psi$ at $P_0$ that lies in $\mathcal{T}$ (the **efficient influence function** or canonical gradient). It is the $L^2(P_0)$-orthogonal projection $\tilde{\psi} = \Pi(\phi \mid \mathcal{T})$ of every influence function $\phi \in L^2_0(P_0)$ of $\psi$ at $P_0$ onto $\mathcal{T}$.
2. **Minimum-variance property:** For every influence function $\phi \in L^2_0(P_0)$ of $\psi$ at $P_0$, $\phi - \tilde{\psi} \perp \mathcal{T}$ and

    $$
    \operatorname{Var}_{P_0}(\phi) = \operatorname{Var}_{P_0}(\tilde{\psi}) + \operatorname{Var}_{P_0}(\phi - \tilde{\psi}) \ge \operatorname{Var}_{P_0}(\tilde{\psi}),
    $$

    with equality $\operatorname{Var}_{P_0}(\phi) = \operatorname{Var}_{P_0}(\tilde{\psi})$ if and only if $\phi = \tilde{\psi}$ $P_0$-almost surely.

## Proof sketch

By Hilbert-space projection onto the closed subspace $\mathcal{T} \subseteq L^2_0(P_0)$, any influence function $\phi$ splits uniquely as $\phi = \tilde{\psi} + r$ with $\tilde{\psi} \in \mathcal{T}$ and $r \perp \mathcal{T}$. For every $s \in \mathcal{T}$, $\mathbb{E}[\tilde{\psi} s] = \mathbb{E}[\phi s]$, so $\tilde{\psi}$ is also an influence function. If $\tilde{\psi}_1, \tilde{\psi}_2 \in \mathcal{T}$ are both influence functions, their inner products with every element of $\mathcal{T}$ agree, so their difference lies in $\mathcal{T} \cap \mathcal{T}^\perp = \{0\}$, proving uniqueness; the Pythagorean identity adds the nonnegative variance of $r$ to $\operatorname{Var}(\tilde{\psi})$, proving $\operatorname{Var}(\phi) \ge \operatorname{Var}(\tilde{\psi})$.

The proof uses [Parametric submodels, tangent space, and pathwise differentiability](parametric-submodels-and-semiparametric-tangent-space.md).

## Sources

- A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press, 1998, [doi:10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256), Chapter 25, Lemma 25.19 (p. 363).
- Whitney K. Newey, "Semiparametric efficiency bounds", *Journal of Applied Econometrics* 5(2):99–135, 1990, [doi:10.1002/jae.3950050202](https://doi.org/10.1002/jae.3950050202), Section 2 (Theorem 2.1, pp. 103–105).
