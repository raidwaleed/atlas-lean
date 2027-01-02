# Translation of sentences along a parameter-free interpretation

Let $\mathcal L_1$ and $\mathcal L_2$ be finite first-order languages and $n\ge1$. Take $\mathcal L_2$-formulas without parameters, in tuples $\bar x,\bar y,\bar x_1,\dots$ of $n$ variables each: $\delta(\bar x)$, $\varepsilon(\bar x,\bar y)$, a formula $\rho_R(\bar x_1,\dots,\bar x_k)$ for each $k$-ary relation symbol $R$ of $\mathcal L_1$ and a formula $\varphi_f(\bar x_1,\dots,\bar x_k,\bar y)$ for each $k$-ary function symbol $f$ of $\mathcal L_1$, $k\ge0$.

Guard them by $\delta$: put $\varepsilon^\circ(\bar x,\bar y)=\varepsilon(\bar x,\bar y)\wedge\delta(\bar x)\wedge\delta(\bar y)$, $\rho^\circ_R=\rho_R\wedge\bigwedge_i\delta(\bar x_i)$ and $\varphi^\circ_f=\varphi_f\wedge\bigwedge_i\delta(\bar x_i)\wedge\delta(\bar y)$.

1. **The axioms.** There is a finite set $\Delta$ of $\mathcal L_2$-sentences saying that $\delta$ is not empty, that $\varepsilon^\circ$ is an equivalence relation on $\delta$, that each $\rho^\circ_R$ and each $\varphi^\circ_f$ respects $\varepsilon^\circ$, and that each $\varphi^\circ_f$ is, modulo $\varepsilon^\circ$, the graph of a map from $\delta^k$ to $\delta$; for $k=0$ this says that $\varphi^\circ_f$ holds for some tuple in $\delta$, unique up to $\varepsilon^\circ$. In a model $N$ of $\Delta$ the guarded formulas define an $\mathcal L_1$-structure $N_1$ on the classes of $(\varepsilon^\circ)^N$ in $\delta^N$.
2. **The translation.** There is a computable map $\sigma\mapsto\sigma^*$ from $\mathcal L_1$-sentences to $\mathcal L_2$-sentences such that $N\models\sigma^*$ if and only if $N_1\models\sigma$, for every model $N$ of $\Delta$ and every $\mathcal L_1$-sentence $\sigma$.
3. **Interpretations.** Let $M_1$ be an $\mathcal L_1$-structure and $M_2$ an $\mathcal L_2$-structure, and let $\pi:D\to M_1$ be a surjective map from a set $D\subseteq M_2^n$. Suppose that $\delta$ defines $D$ in $M_2$, and that for tuples in $D$ the formulas $\varepsilon$, $\rho_R$ and $\varphi_f$ hold in $M_2$ exactly when $\pi(\bar a)=\pi(\bar b)$, when $R^{M_1}(\pi(\bar a_1),\dots,\pi(\bar a_k))$ and when $f^{M_1}(\pi(\bar a_1),\dots,\pi(\bar a_k))=\pi(\bar b)$, respectively. Off $D$ the formulas may hold or not. Then $M_2\models\Delta$, and $[\bar a]\mapsto\pi(\bar a)$ is an isomorphism from $(M_2)_1$ onto $M_1$. So $M_2\models\sigma^*$ exactly when $M_1\models\sigma$.

## Depends on

- [Essentially undecidable theory](essentially-undecidable-theory.md), for languages, sentences and their codes

## Proof depends on

- [Multi-stack decidable predicates are exactly the computable predicates](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable-iff-computable-pred.md), for the computability of the translation

## Expansion

The statement and its proof are derived here; no further steps need pages.

## Sources

The statement in this form and its proof are derived here.
