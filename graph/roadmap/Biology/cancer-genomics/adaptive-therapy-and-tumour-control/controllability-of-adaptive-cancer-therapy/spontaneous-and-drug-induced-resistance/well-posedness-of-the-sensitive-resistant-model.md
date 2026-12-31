# Well-posedness of the sensitive-resistant model with drug-induced resistance

Let $S(t), R(t) \ge 0$ be the sensitive and resistant tumour fractions, nondimensionalized so that the carrying capacity is $1$ and the sensitive growth rate is $1$. Let $u : [0,\infty) \to [0, u_{\max}]$ be a bounded measurable drug dose. With spontaneous resistance rate $\epsilon > 0$, induction rate $\alpha \ge 0$, cytotoxicity $d \ge 0$ against sensitive cells and relative resistant growth rate $p_r > 0$, consider

$$
\begin{aligned}
\dot S &= \big(1 - (S + R)\big) S - \big(\epsilon + \alpha u(t)\big) S - d\, u(t)\, S,\\
\dot R &= p_r\big(1 - (S + R)\big) R + \big(\epsilon + \alpha u(t)\big) S .
\end{aligned}
$$

Resistance thus arises spontaneously at rate $\epsilon$ and is induced by the drug at rate $\alpha u(t)$; $\alpha = 0$ is the purely selective (Luria–Delbrück) case.

A solution on $[0,\infty)$ is a pair of functions $(S, R)$ that is continuous there and satisfies the integrated equations for all $t \ge 0$ (a [Carathéodory solution](../is-solution-2.md)).

**Theorem (well-posedness and invariance).** Let $\mathcal{T} = \{(S,R) : S, R \ge 0,\ S + R \le 1\}$. For every such $u$ and every initial condition in $\mathcal{T}$ there is a solution on $[0,\infty)$. Any two solutions with this initial condition agree for all $t \ge 0$, and every such solution stays in $\mathcal{T}$. So $\mathcal{T}$ is forward invariant.

## Related results

- [Eventual resistance in the sensitive-resistant model](eventual-resistance-under-every-dose.md)
- [The tumour-free state is an equilibrium of the sensitive-resistant model](the-tumour-free-state-is-an-equilibrium.md)
- [Identifiability of the sensitive-resistant model from designed doses](identifiability-from-designed-doses.md)
- [Constant and pulsed dosing in the sensitive-resistant model](constant-and-pulsed-dosing-under-induced-resistance.md)

## Sources

- J. M. Greene, J. L. Gevertz, E. D. Sontag, "Mathematical approach to differentiate spontaneous and induced evolution to drug resistance during cancer treatment", JCO Clinical Cancer Informatics 3 (2019) 1–20, Eqs. (1)–(5), Appendix Eqs. (A1)–(A3) and Theorem 1, <https://doi.org/10.1200/cci.18.00087>, PMCID PMC6873992.
