# Minority reserves and matchings stable under majority quotas

Take the school-choice model of the page [School choice with majority quotas and minority reserves](school-choice-with-minority-reserves.md), with minority students $S^m$, majority students $S^M$ and capacities $q_c$. Let majority quotas $q^M$ and minority reserves $r^m$ satisfy $r^m_c = q_c - q^M_c$ for every school $c$. Stability under the majority quotas, individual rationality and Pareto domination are those of that page.

A matching $\mu$ is called stable under the minority reserves $r^m$ here if it is individually rational and, for every student $s$ and every school $c$ with $c \succ_s \mu(s)$, $|\mu(c)| = q_c$ and one of the following holds:

- (i) $s \in S^m$, $s' \succ_c s$ for all $s' \in \mu(c)$, and either $|\mu(c) \cap S^m| \ge r^m_c$ or $\mu(c) \subseteq S^m$;
- (ii) $s \in S^M$, $|\mu(c) \cap S^m| > r^m_c$ and $s' \succ_c s$ for all $s' \in \mu(c)$;
- (iii) $s \in S^M$, $|\mu(c) \cap S^m| \le r^m_c$ and $s' \succ_c s$ for all $s' \in \mu(c) \cap S^M$.

**Theorem.** If a matching $\mu$ is stable under the majority quotas $q^M$, then either $\mu$ is stable under the minority reserves $r^m$, or some matching that is stable under the minority reserves $r^m$ Pareto dominates $\mu$ (every student weakly prefers it, and some student strictly).

## Remarks

The source's claims beyond the statement above. The theorem also holds for stability under the minority reserves as on the page on the model, whose condition (i) does not have the last clause, that $|\mu(c) \cap S^m| \ge r^m_c$ or $\mu(c) \subseteq S^m$. The source proves it with an improvement algorithm that starts from $\mu$ and repeatedly fills an empty seat that some student prefers, giving minority applicants precedence up to the reserve, and shows that the result is stable under the minority reserves in the sense of the page on the model.

Derived here: a matching that is stable under the minority reserves in the sense above is also stable in the sense of the page on the model, so this form follows from the theorem above.

## Sources

- Isa E. Hafalir, M. Bumin Yenmez and Muhammed A. Yildirim, "Effective affirmative action in school choice", Theoretical Economics 8 (2013), 325–363, Theorem 1 (Section 3) and its proof (Appendix A). <https://doi.org/10.3982/TE1135>
