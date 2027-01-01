# Hopf bifurcation in a predator–prey model with inducible defence

In the [predator–prey model with inducible defence](predator-prey-model-with-inducible-defence.md), let $m_H > 0$ and let $m \mapsto E^*(m)$ be a continuously differentiable map, defined near $m_H$, such that $E^*(m)$ is an equilibrium of the system with half-saturation constant $m$ and has positive coordinates. Let $J(m)$ be the Jacobian matrix of the right-hand side at $E^*(m)$. Suppose that $\operatorname{tr} J(m_H) = 0$, $\det J(m_H) > 0$, and that $m \mapsto \operatorname{tr} J(m)$ has a nonzero derivative at $m_H$. Then a Hopf bifurcation occurs at $m_H$: for every $\varepsilon > 0$ there are $m$ with $|m - m_H| < \varepsilon$ and a nonconstant periodic solution of the system with half-saturation constant $m$ that stays within distance $\varepsilon$ of $E^*(m_H)$ and has a period within $\varepsilon$ of $2\pi/\sqrt{\det J(m_H)}$.

See also [Coexistence equilibrium in a predator–prey model with inducible defence](coexistence-equilibrium-under-inducible-defence.md).

## Depends on

- [Predator–prey model with inducible defence](predator-prey-model-with-inducible-defence.md)

## Proof depends on

- [Statement of the local Hopf bifurcation theorem on ℝᴺ](../../../../../systems-biology/regulatory-and-signalling-circuits/three-variable-repressilator/hopf-bifurcation-theorem.md), for $N = 2$

## Expansion

- The conditions on the branch and on the derivative of the trace are derived here. A good expansion compares them with the statement in the source.

## Remarks

For $\omega = 0$ and $\xi > \delta$ the trace of the Jacobian matrix at the coexistence equilibrium vanishes at exactly one $m$, $m_H = (\xi - \delta)/(\xi + \delta)$, its derivative in $m$ there is not $0$, and the Hopf bifurcation occurs (derived here).

The source's claims beyond the statement above. When $E^*$ is feasible, there is an $m=m_H$ with $0<m_H<m_{tc}=\xi/\delta-1$ where the trace of the Jacobian at $E^*$ vanishes.

The following are numerical observations of the source. Stronger defence ($\omega$ larger) stabilizes coexistence. In the reaction–diffusion version it shrinks the Turing region. Nonlocal intraspecific prey competition enlarges the Turing domain compared with the local model, and a larger nonlocal range $\sigma$ lowers the Turing curve; more defence still shrinks the Turing domain, since for larger $\sigma$ a spatial-Hopf curve rises with the level of defence and cuts into it (Sections 5 and 6 of the source).

## Proof sketch

For the Hopf point, the characteristic polynomial at $E^*$ is $\lambda^2-C_1(m)\lambda+C_2(m)$, with $C_1$ the trace and $C_2$ the determinant of $J(m)$. A simple root $m_H$ of $C_1$ with $C_2(m_H)>0$, and transversal crossing, gives the bifurcation.

## Sources

- Sangeeta Saha, Swadesh Pal and Roderick Melnik, "The Role of Inducible Defence in Ecological Models: Effects of Nonlocal Intraspecific Competition", *Studies in Applied Mathematics* 156 (2026), e70253, <https://doi.org/10.1111/sapm.70253>. Preprint version: arXiv:2411.10551 (2024), Section 2 (system (eq:det1), Theorems 2.1–2.2), Sections 3–6, <https://doi.org/10.48550/arXiv.2411.10551>.
