# Moment invariant ideal of a probabilistic loop with convergent moments

**Probabilistic loops.** A *probabilistic polynomial loop* over the variables $\vec{x} = (x_1, \dots, x_k)$ has two locations $q_0$ and $q_1$ and is given by the following data.

- One transition leads from $q_0$ to $q_1$. It has probability $1$ and an update $f_0 \in \mathbb{Q}[x_1, \dots, x_k]^k$.
- A finite or countably infinite family of transitions, indexed by a set $J$, leads from $q_1$ to $q_1$. The transition $j \in J$ has an update $f_j \in \mathbb{Q}[x_1, \dots, x_k]^k$ and a probability $p_j \in (0, 1]$. It may have a guard, which is one condition $g = h$, $g \ne h$, $g < h$ or $g \le h$ between two polynomials $g, h \in \mathbb{Q}[x_1, \dots, x_k]$.

A transition from $q_1$ is *enabled* at a valuation $\vec{x} \in \mathbb{Q}^k$ if it has no guard or its guard holds at $\vec{x}$. For every $\vec{x} \in \mathbb{Q}^k$ the probabilities of the transitions enabled at $\vec{x}$ must sum to $1$.

**Moments.** Execution starts at $q_0$ with $\vec{x} = \vec{0}$. The first transition replaces $\vec{x}$ by $f_0(\vec{x})$. Each later transition is chosen among those enabled at the current valuation $\vec{x}$, with the given probabilities, and replaces $\vec{x}$ by $f_j(\vec{x})$. Let $\mathbb{P}_n(\vec{x})$ be the probability that the valuation is $\vec{x}$ after exactly $n$ transitions, for $n \ge 0$. For a monomial $M$ in the program variables for which the series converges absolutely let

$$
\mathbb{E}[M_n] = \sum_{\vec{x} \in \mathbb{Q}^k} \mathbb{P}_n(\vec{x})\, M(\vec{x}).
$$

**Definition (Müllner, Moosbrugger and Kovács).** Let $\ell$ be a positive integer, and let $M^{(1)}, \dots, M^{(m)}$ be the monomials $x_1^{\alpha_1} \cdots x_k^{\alpha_k}$ with $1 \le \alpha_1 + \dots + \alpha_k \le \ell$. Suppose that the series for $\mathbb{E}[M^{(i)}_n]$ converges absolutely for every $i$ and every $n \ge 0$. Let $\mathbb{E}^{\le \ell} = \{\mathbb{E}[M^{(1)}], \dots, \mathbb{E}[M^{(m)}]\}$ be a set of $m$ formal variables, and let $\overline{\mathbb{Q}} \subseteq \mathbb{C}$ be the field of algebraic numbers. The *moment invariant ideal* of order $\ell$ of the loop is the ideal

$$
\mathbb{I}^{\le \ell} = \Bigl\{ p \in \overline{\mathbb{Q}}\bigl[\mathbb{E}^{\le \ell}\bigr] \;:\; p\bigl(\mathbb{E}[M^{(1)}_n], \dots, \mathbb{E}[M^{(m)}_n]\bigr) = 0 \text{ for all } n \ge 0 \Bigr\}
$$

of the polynomial ring $\overline{\mathbb{Q}}[\mathbb{E}^{\le \ell}]$. Its elements are called the *polynomial moment invariants* of the loop.

## Remarks

See [Moment invariant ideal of a probabilistic loop](moment-invariant-ideal.md) for probabilistic programs with more locations, and [The moment invariant ideal is finitely generated](moment-invariant-ideal-is-finitely-generated.md).

## Sources

- Julian Müllner, Marcel Moosbrugger and Laura Kovács, "Strong Invariants Are Hard: On the Hardness of Strongest Polynomial Invariants for (Probabilistic) Programs", Proceedings of the ACM on Programming Languages 8(POPL), pp. 882–910, 2024, <https://doi.org/10.1145/3632872>; Section 2.1 (program models), Definitions 5.1 and 5.2 and Lemma 5.5 of arXiv:2307.10902v2, <https://arxiv.org/abs/2307.10902v2>.
