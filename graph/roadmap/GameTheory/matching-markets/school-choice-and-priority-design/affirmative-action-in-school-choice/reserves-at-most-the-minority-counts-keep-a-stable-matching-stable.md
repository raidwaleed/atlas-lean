# Reserves at most the minority counts keep a stable matching stable

Take the school-choice model of the page [School choice with majority quotas and minority reserves](school-choice-with-minority-reserves.md), with minority students $S^m$, majority students $S^M$ and capacities $q_c$. Stability under no affirmative action and individual rationality are those of that page.

A matching $\mu$ is called stable under the minority reserves $r^m$ here if it is individually rational and, for every student $s$ and every school $c$ with $c \succ_s \mu(s)$, $|\mu(c)| = q_c$ and one of the following holds:

- (i) $s \in S^m$, $s' \succ_c s$ for all $s' \in \mu(c)$, and either $|\mu(c) \cap S^m| \ge r^m_c$ or $\mu(c) \subseteq S^m$;
- (ii) $s \in S^M$, $|\mu(c) \cap S^m| > r^m_c$ and $s' \succ_c s$ for all $s' \in \mu(c)$;
- (iii) $s \in S^M$, $|\mu(c) \cap S^m| \le r^m_c$ and $s' \succ_c s$ for all $s' \in \mu(c) \cap S^M$.

**Theorem.** Let $\mu$ be a matching that is stable under no affirmative action, and let minority reserves satisfy $r^m_c \le |\mu(c) \cap S^m|$ for every school $c$. Then $\mu$ is stable under the minority reserves $r^m$.

## Remarks

The source's claims beyond the statement above. The theorem also holds for stability under the minority reserves as on the page on the model, whose condition (i) does not have the last clause, that $|\mu(c) \cap S^m| \ge r^m_c$ or $\mu(c) \subseteq S^m$.

Derived here: a matching that is stable under the minority reserves in the sense above is also stable in the sense of the page on the model, so this form follows from the theorem above.

## Proof sketch

The matching $\mu$ is individually rational, since this is part of stability under no affirmative action, and every reserve is already filled at $\mu$. Let a student $s$ prefer a school $c$ to $\mu(s)$. Since $s$ and $c$ do not block $\mu$ under no affirmative action, $|\mu(c)| = q_c$ and $s' \succ_c s$ for all $s' \in \mu(c)$. If $s \in S^m$, then (i) holds, because $|\mu(c) \cap S^m| \ge r^m_c$. If $s \in S^M$, then (ii) holds when $|\mu(c) \cap S^m| > r^m_c$, and (iii) holds otherwise.

## Sources

- Isa E. Hafalir, M. Bumin Yenmez and Muhammed A. Yildirim, "Effective affirmative action in school choice", Theoretical Economics 8 (2013), 325–363, Proposition 3 (Section 3). <https://doi.org/10.3982/TE1135>
