# Self-consistent e-value linear program for non-redundant discoveries

Let $\mathcal A$ be a collection of groups $A \subseteq \{1, \dots, p\}$ of individual hypotheses (e.g. variants) at several resolutions, with group null hypotheses $H_A$, real weights $w(A)$ (typically positive and decreasing in $|A|$), real statistics $e_A$ (the e-values) and a real level $\alpha$. Write $n = |\mathcal A|$.

**Testing setting.** Every $e_A \ge 0$ and $0 < \alpha < 1$; the weights may still be any real numbers. The statistics are **relaxed e-values** if $\sum_{A: H_A \text{ null}} \mathbb{E}[e_A] \le n$. A rejection set $\mathcal R$ is **self-consistent at level $\alpha$** if every $A \in \mathcal R$ satisfies $e_A \ge n/(\alpha|\mathcal R|)$.

**Theorem.** Any self-consistent e-testing procedure at level $\alpha$ applied to relaxed e-values controls the false discovery rate at level $\alpha$, under arbitrary dependence among the e-values (Gablenz and Sabatti 2025, Theorem 1, generalizing Wang and Ramdas).

**eLP procedure.** With indicators $x_A \in \{0,1\}$, the e-value linear program is

$$\max \sum_{A\in\mathcal A} w(A)\,x_A \quad\text{s.t.}\quad n - \alpha e_A\sum_{B\in\mathcal A} x_B \le n(1 - x_A)\ \ \forall A, \qquad \sum_{A \ni j} x_A \le 1\ \ \forall j$$

(Procedure 1, Eqs. 7a–7d). A rejection set is $\mathcal R = \{A : x_A = 1\}$. The first constraint is, for every rejected group, the inequality $n \le \alpha |\mathcal R| e_A$, which in the testing setting is self-consistency at level $\alpha$. For a group that is not rejected it is $\alpha |\mathcal R| e_A \ge 0$, which is vacuous in the testing setting but can fail for other signs of $\alpha$ and $e_A$. The second forces the rejected groups to be pairwise disjoint, so only non-redundant discoveries are reported. The solutions of the program are the feasible rejection sets (those satisfying both constraints) of largest total weight $\sum_{A \in \mathcal R} w(A)$; there can be several.

The goal (3)–(5) of Section 2 of the source is to maximize the weighted number of disjoint discoveries subject to FDR $\le \alpha$. In the testing setting every feasible rejection set is self-consistent at level $\alpha$, so by the Theorem eLP applied to relaxed e-values has FDR $\le \alpha$. It maximizes the total weight over the feasible rejection sets, not over all procedures with FDR $\le \alpha$. With a single resolution whose groups are pairwise disjoint, and with all weights positive, it reduces to the e-BH procedure.

## Expansion

If $n = 0$, nothing can be rejected and the FDR is $0$, so let $n \ge 1$. For a self-consistent $\mathcal R$, $\mathbf 1\{A \in \mathcal R\}/\max(1,|\mathcal R|) \le \alpha e_A/n$ for each $A$ (if $A \notin \mathcal R$, because $e_A \ge 0$), so $\mathrm{FDR} = \mathbb{E}\sum_{A \text{ null}} \mathbf 1\{A\in\mathcal R\}/\max(1,|\mathcal R|) \le (\alpha/n)\sum_{A\text{ null}}\mathbb{E}[e_A] \le \alpha$. No dependence assumption is used, which is why e-values suit groups at different resolutions built from the same data.

## Remarks

The source's claims beyond the statement above. Section 3, first paragraph, and Section 3, before Procedure 1: the source says that its multiple testing procedure reaches the goal (3)–(5), and that a linear program attains this goal, as in Spector and Janson (2024).

## Sources

- P. Gablenz and C. Sabatti, *Catch me if you can: signal localization with knockoff e-values*, Journal of the Royal Statistical Society Series B 87(1) (2025), 56–73, Eqs. (3)–(7), Procedure 1 and Theorem 1; for the goal, Section 2, Eqs. (3)–(5), and for the program, Section 3, Procedure 1 with Eqs. (7a)–(7d). <https://doi.org/10.1093/jrsssb/qkae042> (PMCID: PMC11809227)
