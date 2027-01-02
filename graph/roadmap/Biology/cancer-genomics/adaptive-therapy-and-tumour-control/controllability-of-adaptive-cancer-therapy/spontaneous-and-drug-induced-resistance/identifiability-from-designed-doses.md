# Identifiability of the sensitive-resistant model from designed doses

Take the [sensitive-resistant model with drug-induced resistance](well-posedness-of-the-sensitive-resistant-model.md), and let treatment start from a purely sensitive tumour: $S(0) = S_0 \in (0, 1)$ and $R(0) = 0$. For a dose $u$ let $V = S + R$ be the volume of the [solution](../solution-pair.md), and take its derivatives at $t = 0$ within $[0, \infty)$. Consider these [eight numbers](../observations.md):

- $V(0)$, $\dot V(0)$, $\ddot V(0)$ and $\dddot V(0)$ for $u = 0$;
- $\dot V(0)$ and $\ddot V(0)$ for the constant dose $u = 1$;
- $\ddot V(0)$ for the constant dose $u = 2$;
- $\dddot V(0)$ for the dose $u(t) = t$.

**Theorem (structural identifiability).** Let $(\epsilon, \alpha, d, p_r)$ and $(\epsilon', \alpha', d', p_r')$ be two sets of parameters with $\epsilon, \epsilon' > 0$, $\alpha, \alpha' \ge 0$, $d, d' > 0$ and $0 < p_r, p_r' < 1$, as in the source's model, and let $S_0, S_0' \in (0, 1)$. If the eight numbers for the first set and $S_0$ are equal to those for the second set and $S_0'$, then the two sets of parameters are equal.

So the volume and its time derivatives at $t=0$ under these doses determine $d$, $\epsilon$, $p_r$ and $\alpha$.

## Depends on

- [Admissible parameters of the resistance model](../admissible-2.md)
- [Chosen solution of the resistance model](../solution-pair.md)
- [Identifiability data of designed dosing experiments](../observations.md)

## Proof depends on

- [Well-posedness of the sensitive-resistant model with drug-induced resistance](well-posedness-of-the-sensitive-resistant-model.md), for the solutions under the constant doses. The dose $u(t) = t$ is not bounded on $[0, \infty)$; for it the page is applied to the bounded doses $\min(t, T)$, $T > 0$, whose solutions agree on common intervals.

## Expansion

The eight numbers give $S_0$, $d$, $\alpha$, $\epsilon$ and $p_r$ in this order by elementary formulas, so no further steps need pages. It remains to compare the four doses, the eight numbers and the conditions on the parameters with Eqs. (A13)–(A17) of the source. The declaration recorded as the counterpart needs neither $p_r < 1$ nor $d' > 0$, and it also gives $S_0 = S_0'$.

## Sources

- J. M. Greene, J. L. Gevertz, E. D. Sontag, "Mathematical approach to differentiate spontaneous and induced evolution to drug resistance during cancer treatment", JCO Clinical Cancer Informatics 3 (2019) 1–20, the structural identifiability appendix (Eqs. (A13)–(A17)), <https://doi.org/10.1200/cci.18.00087>, PMCID PMC6873992.
