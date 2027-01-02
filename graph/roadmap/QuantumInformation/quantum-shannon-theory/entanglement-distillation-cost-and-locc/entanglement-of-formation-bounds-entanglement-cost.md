# Entanglement of formation bounds entanglement cost

Let $\mathcal H_A,\mathcal H_B$ be finite-dimensional complex [Hilbert spaces](../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md) of positive dimensions, and let $\rho$ be a [density operator](../../quantum-states-distances-and-entropy/density-matrices-and-fidelity/density-matrices-and-reduced-states.md) on $\mathcal H_A\otimes\mathcal H_B$.

The asymptotic [LOCC](local-operations-and-classical-communication-locc.md) [entanglement cost](distillable-entanglement-and-entanglement-cost.md) $E_C(\omega)$ of a bipartite density operator $\omega$ uses inputs $|\Psi_-\rangle\langle\Psi_-|^{\otimes m}$, where $|\Psi_-\rangle=(|01\rangle-|10\rangle)/\sqrt2\in\mathbb C^2\otimes\mathbb C^2$ is the singlet (with $|0\rangle,|1\rangle$ the standard basis of $\mathbb C^2$) and $m$ is a nonnegative integer counting the input singlets; $m=0$ means no input singlets.

Suppose a finite ensemble $\{p_i,|\psi_i\rangle\}_{i=1}^{q}$ attains the entanglement of formation of $\rho$, so that

$$
\rho=\sum_{i=1}^{q}p_i|\psi_i\rangle\langle\psi_i|,\qquad
E_F(\rho)=\sum_{i=1}^{q}p_iE_F(|\psi_i\rangle\langle\psi_i|).
$$

Then

$$
E_C(\rho)\leq E_F(\rho).
$$

The hypothesis permits $q=1$ and zero weights. Every $\rho$ has an ensemble of this kind, because in finite dimensions the infimum that defines $E_F$ is attained. So the bound holds for every $\rho$, and for every tensor power $\rho^{\otimes k}$ in place of $\rho$.

## Depends on

- [Distillable entanglement, entanglement cost and extremal monotone bounds](distillable-entanglement-and-entanglement-cost.md)
- [Local operations and classical communication (LOCC) and separable operations](local-operations-and-classical-communication-locc.md)
- [Von Neumann entropy and Holevo information](../classical-quantum-information/von-neumann-entropy-and-holevo-information.md)
- [Hilbert space](../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Density matrices, pure states and reduced states](../../quantum-states-distances-and-entropy/density-matrices-and-fidelity/density-matrices-and-reduced-states.md)
- [Fidelity of positive semidefinite matrices](../../quantum-states-distances-and-entropy/density-matrices-and-fidelity/root-fidelity.md)

## Proof depends on

- [Tensor-power additivity of entanglement cost](tensor-power-additivity-of-entanglement-cost.md)
- [Asymptotic reversibility of pure-state entanglement under LOCC (BBPS theorem)](asymptotic-reversibility-for-pure-bipartite-states.md)
- [Convex hull of a compact set is compact](../../../Geometry/convex-geometry/exposed-and-extreme-faces/straszewicz-s-theorem/convex-hull-of-compact.md)

## Expansion

- Define the entanglement of formation $E_F(\omega)$ of a bipartite density operator $\omega$ by $E_F(\omega)=\inf_{\{p_i,|\psi_i\rangle\}_{i=1}^{q}} \sum_{i=1}^{q}p_i S\!\left(\operatorname{Tr}_B|\psi_i\rangle\langle\psi_i|\right)$, where $q$ is a positive integer, the vectors $|\psi_i\rangle$ are unit vectors, $p_i\geq0$, $\sum_{i=1}^{q}p_i=1$, and $\omega=\sum_{i=1}^{q}p_i|\psi_i\rangle\langle\psi_i|$, with $\operatorname{Tr}_B$ the [partial trace](../../quantum-states-distances-and-entropy/density-matrices-and-fidelity/density-matrices-and-reduced-states.md) over the second subsystem and $S$ the [von Neumann entropy](../classical-quantum-information/von-neumann-entropy-and-holevo-information.md) of the reduced density operator, with logarithms to base $2$ (Hayden, Horodecki and Terhal, 2001, Section 1).
- Prove that a finite ensemble attains this infimum for every bipartite density operator $\omega$ on finite-dimensional spaces, in particular for $\rho^{\otimes k}$ with any $k\geq1$. The pairs $\left(|\psi\rangle\langle\psi|,S(\operatorname{Tr}_B|\psi\rangle\langle\psi|)\right)$ with $|\psi\rangle$ a unit vector form a compact set, the continuous image of the unit sphere, and [its convex hull is compact](../../../Geometry/convex-geometry/exposed-and-extreme-faces/straszewicz-s-theorem/convex-hull-of-compact.md) because it lies in a finite-dimensional space. $E_F(\omega)$ is the least $s$ for which $(\omega,s)$ belongs to this hull.
- Define the Bures distance $D(\omega,\tau)=2\sqrt{1-F(\omega,\tau)}$ with $F(\omega,\tau)=\operatorname{Tr}\sqrt{\omega^{1/2}\tau\omega^{1/2}}$ for density operators $\omega,\tau$ on the same Hilbert space, where $F$ is [square-root fidelity](../../quantum-states-distances-and-entropy/density-matrices-and-fidelity/root-fidelity.md) (Hayden, Horodecki and Terhal, 2001, Section 1).
- Let $J=\{i:p_i>0\}$ and let $H=\sum_{i\in J}p_i\log_2(1/p_i)$ be the entropy of the weights. Given $\delta>0$, choose tolerances $e_i>0$ for $i\in J$ with $\sum_{i\in J}e_i\log_2(1/p_i)\leq\delta$, and call a word of length $n$ over $J$ *typical* if for every $i\in J$ the relative frequency of $i$ in the word differs from $p_i$ by at most $e_i$. Prove that the typical words have probability tending to $1$ for an i.i.d. index sequence with law $(p_i)$, and that there are at most $2^{n(H+\delta)}$ of them, since each has probability at least $2^{-n(H+\delta)}$ (used without proof in Hayden, Horodecki and Terhal, 2001, Section 2, proof of Lemma 2, citing Cover and Thomas, Elements of Information Theory, 1991).
- Prove that square-root fidelity is jointly concave (used without proof in Hayden, Horodecki and Terhal, 2001, Section 2, proof of Lemma 2, citing Uhlmann, The ‘transition probability’ in the state space of a ∗-algebra, 1976).
- Prove that the Bures distance satisfies the triangle inequality (used without proof in Hayden, Horodecki and Terhal, 2001, Section 2, proof of Lemma 2).
- Prove that if each state of a finite family can be obtained by LOCC from the same supply of singlets, then so can every convex combination of them (used without proof in Hayden, Horodecki and Terhal, 2001, Section 2, proof of Lemma 2, citing Jonathan and Plenio, 1999).
- Combine these steps into one protocol. For $i\in J$ put $s_i=S(\operatorname{Tr}_B|\psi_i\rangle\langle\psi_i|)$ and $N_i=\lceil n(p_i+e_i)\rceil$, and [dilute](asymptotic-reversibility-for-pure-bipartite-states.md) $\lceil N_i(s_i+\delta)\rceil$ singlets into approximately $N_i$ copies of $|\psi_i\rangle$. A typical word of length $n$ contains $i$ at most $N_i$ times, so the supply of singlets is the same for all typical words; divided by $n$ it tends to $\sum_{i\in J}(p_i+e_i)(s_i+\delta)$. One party draws a word of length $n$ with independent letters of law $(p_i)$ and tells it to the other. If the word is typical, they arrange copies of the $|\psi_i\rangle$ in its order and discard the rest; if not, they prepare one fixed product state. When the word is forgotten, the trace distance to $\rho^{\otimes n}$ is at most the probability of the words that are not typical plus the sum over $i\in J$ of the errors of the dilutions, and it tends to $0$. As $\delta$ and the $e_i$ tend to $0$, the rate tends to $\sum_{i\in J}p_is_i=E_F(\rho)$.
- Deduce the bound by the regularized quantity. For every $k\geq1$ the bound applies to $\rho^{\otimes k}$, whose copies are blocks of $k$ copies of $\rho$, and [tensor-power additivity](tensor-power-additivity-of-entanglement-cost.md) gives $kE_C(\rho)=E_C(\rho^{\otimes k})\leq E_F(\rho^{\otimes k})$. Divide by $k$ and let $k\to\infty$: $E_C(\rho)\leq\lim_{k\to\infty}E_F(\rho^{\otimes k})/k$ (Hayden, Horodecki and Terhal, 2001, Section 2, the paragraph after Lemma 2).

## Sources

- P. M. Hayden, M. Horodecki and B. M. Terhal, *The asymptotic entanglement cost of preparing a quantum state*, Journal of Physics A: Mathematical and General 34 (2001), no. 35, 6891–6898, Lemma 2 and the paragraph immediately following Lemma 2. <https://doi.org/10.1088/0305-4470/34/35/314>
- Authors' open copy of the same paper, arXiv:quant-ph/0008134, Section 2, Lemma 2 and the paragraph immediately following Lemma 2; Section 1 for the distance convention and the singlet. <https://arxiv.org/abs/quant-ph/0008134>
