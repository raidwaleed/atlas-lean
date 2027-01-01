# Occupancy probabilities of the neutral types in multistage carcinogenesis

**Model.** A continuous-time multitype branching process follows a linear pathway $0 \to 1 \to \cdots \to q+1$ from healthy cells (type $0$) to the malignant type $q+1$. A type-$i$ cell divides at rate $b_i$, dies at rate $d_i$ and mutates into type $i+1$ at rate $u_i$ (the mutating cell changes type). The process starts from $N$ healthy cells. Types $0, \dots, k$ are at homeostasis, with $b_i = d_i = 0$, and their mutation rates $u_0, \dots, u_k$ are positive and pairwise distinct.

Without division or death in the homeostatic phase, the lineage of each founder $n$ is a single cell. It stays in type $i \le k$ for a time $W_{n,i}$, exponential with rate $u_i$, and then moves to type $i+1$. Within each lineage the times $W_{n,0}, \dots, W_{n,k}$ are independent, and the lineages of the $N$ founders are independent. The lineage of founder $n$ reaches type $l$ at the arrival time $\tau'_l = W_{n,0} + \cdots + W_{n,l-1}$, with $\tau'_0 = 0$.

**Proposition (occupancy of the neutral types).** For every $0 \le l \le k$ and every time $t \ge 0$, each lineage is in type $l$ at time $t$ with probability

$$p_l(t) = P(\tau'_l \le t < \tau'_{l+1}) = \Big(\prod_{i=0}^{l-1} u_i\Big) \sum_{i=0}^{l} \frac{e^{-u_i t}}{\prod_{j \ne i,\, j \le l} (u_j - u_i)} .$$

For $l = 0$ the empty products equal $1$, and $p_0(t) = e^{-u_0 t}$.

## Remarks

The source's claims beyond the statement above. For $1 \le l \le k$ and a fixed time $t$, the type-$l$ population is binomial with parameters $N$ and $p_l(t)$, because the founders' lineages are independent, so its mean is $N p_l(t)$. When $t \max_{0 \le i \le l} u_i$ is small, $p_l(t)$ is approximately $\big(\prod_{i=0}^{l-1} u_i\big)\, t^l/l!$ and the mean approximately $N \big(\prod_{i=0}^{l-1} u_i\big)\, t^l/l!$ (Zhang and Bozic, Results, "Population Sizes", Equation (2)).

The arrival time $\tau'_{l+1}$, for $0 \le l \le k$, has the [hypoexponential law](../../../../Probability/distributions/continuous/exponential-laws-hypoexponential-sums-competing-clocks/has-law-sum-hypoexp-measure.md) with rates $u_0, \dots, u_l$ (Appendix A.2). The approximation of $p_l(t)$ is the Armitage–Doll power law, which holds [with an explicit error bound](../../../../Probability/distributions/continuous/exponential-laws-hypoexponential-sums-competing-clocks/hypoexp-occupancy-armitage-doll.md).

For the first growing type the source works under its Assumptions 1–4, which include $d_i = 0$ for $k+1 \le i \le q$. So type-$(k+1)$ cells do not die, and they divide at rate $\lambda = b_{k+1} > 0$, the source's growth rate $\lambda_{k+1}$. In the source's limit of large times and small mutation rates, further mutation of these cells, which in the model removes them from the type-$(k+1)$ count, is neglected. Let $Y(s)$ be the resulting pure birth process: it starts from one type-$(k+1)$ cell, and each cell divides at rate $\lambda$. Then $V = V_{k+1} := \lim_{s \to \infty} e^{-\lambda s}\, Y(s)$ exists almost surely, with Laplace transform $\mathbb E[e^{-\theta V}] = 1/(1+\theta)$ for $\theta \ge 0$ (Equation (A2)), and the source approximates $Y(s)$ by $Z^*_{k+1}(s) = e^{\lambda s} V$ (Appendix A.1). In a lineage this growth starts at the arrival time $\tau = \tau'_{k+1}$ of type $k+1$ and is independent of $\tau$. The limit

$$X := \lim_{t \to \infty} e^{-\lambda t} Z^*_{k+1}(t - \tau) = V e^{-\lambda \tau}$$

exists almost surely in this approximation (Appendix A.2, Lemma 1). Since $V$ and $\tau$ are independent, the Laplace transform of $X$ is, for $\theta \ge 0$,

$$\mathbb E\big[e^{-\theta X}\big] = \sum_{i=0}^{k} \Big(\prod_{j \ne i,\, j \le k} \frac{u_j}{u_j - u_i}\Big)\, {}_2F_1\Big(1, \frac{u_i}{\lambda};\, 1 + \frac{u_i}{\lambda};\, -\theta\Big),$$

where ${}_2F_1$ is the Gauss hypergeometric function (Appendix A.2, Equation (A7)).

The source applies the model to the initiation of colorectal cancer (abstract; Results, the paragraph before Figure 4, and Figure 4a–b) and to the incidence of chronic myeloid leukemia (abstract; Results, Equation (7) and Figure 5). For the leukemia, the curve that it fits is the prevalence by age and not an incidence rate.

## Proof sketch

Being in type $l$ at time $t$ means having made exactly $l$ of the steps. Subtracting $P(\tau'_{l+1} \le t)$ from $P(\tau'_l \le t)$, both given by partial-fraction sums of exponentials, gives $p_l$.

## Sources

- R. Zhang, I. Bozic, "Accumulation of Oncogenic Mutations During Progression from Healthy Tissue to Cancer", Bulletin of Mathematical Biology 86(12) (2024) 142: model (1); Results, "Population Sizes", Equation (2); Appendix A, Assumptions 1–4; Appendix A.1, Equation (A2); Appendix A.2, Equations (A5)–(A7) and Lemma 1. <https://doi.org/10.1007/s11538-024-01372-3>, PMCID PMC11522190.
