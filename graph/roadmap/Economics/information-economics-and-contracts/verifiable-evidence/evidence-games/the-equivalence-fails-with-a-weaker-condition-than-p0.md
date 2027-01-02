# An evidence game equilibrium with conditional values at unused messages

Consider an [evidence game](evidence-game.md) with types $T = \{0, 3, 10, 11\}$, the uniform prior on $T$, the message sets $L(0) = T$, $L(3) = \{3\}$, $L(10) = \{3, 10\}$ and $L(11) = \{3, 11\}$, and the principal's payoffs $h_t(x) = -(x - t)^2$ for $t \in T$ and $x \in \mathbb R$. Reward schemes and outcomes list the types in increasing order. For a nonempty set $R \subseteq T$, write $v(R)$ for the peak of the principal's payoff under the prior conditioned on $R$.

1. There is a unique [equilibrium](equilibrium-of-an-evidence-game.md) that satisfies both [(A0)](condition-a0-in-an-evidence-game.md) and [(P0)](condition-p0-in-an-evidence-game.md): type $0$ sends $10$ with probability $\tfrac37$ and $11$ with probability $\tfrac47$, every other type sends its own message with probability $1$, and $\rho = (0, 3, 7, 7)$.
2. The outcome of this equilibrium is $(7, 3, 7, 7)$, and it is the unique [optimal mechanism outcome](optimal-mechanism-outcome-of-an-evidence-game.md).
3. The pair in which every type sends $3$ with probability $1$ and $\rho = (0, 6, 5, \tfrac{11}2)$ is an equilibrium that satisfies (A0). For every message $s$ that no type sends, it has $\rho(s) = v(\{r \in T : s \in L(r)\})$. Its outcome is $(6, 6, 6, 6)$.

See [Truth-leaning equilibria give the optimal mechanism outcome in evidence games](commitment-does-not-help-in-evidence-games.md) for equilibria that satisfy both (A0) and (P0).

## Sources

- S. Hart, I. Kremer and M. Perry, "Evidence games: truth and commitment", *American Economic Review* 107(3) (2017), 690–713: Appendix B.5, Example 7, p. 710.
