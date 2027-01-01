# An evidence game equilibrium that fails (A0)

Consider an [evidence game](evidence-game.md) with types $T = \{0, 2, 4\}$, the uniform prior on $T$, the message sets $L(0) = \{0\}$, $L(2) = \{0, 2, 4\}$ and $L(4) = \{0, 4\}$, and the principal's payoffs $h_t(x) = -(x - t)^2$ for $t \in T$ and $x \in \mathbb R$. Reward schemes and outcomes list the types in increasing order. The principal's expected payoff at an outcome $\pi$ is

$$
H(\pi) = -\tfrac13 \sum_{t \in T} (\pi_t - t)^2.
$$

1. The unique [optimal mechanism outcome](optimal-mechanism-outcome-of-an-evidence-game.md) is $(0, 3, 3)$.
2. There is a unique [equilibrium](equilibrium-of-an-evidence-game.md) that satisfies both [(A0)](condition-a0-in-an-evidence-game.md) and [(P0)](condition-p0-in-an-evidence-game.md): type $0$ sends $0$, types $2$ and $4$ send $4$, each with probability $1$, and $\rho = (0, 2, 3)$.
3. The pair in which types $0$ and $4$ send $0$ and type $2$ sends $4$, each with probability $1$, and $\rho = (2, 2, 2)$ is an equilibrium that satisfies (P0) but not (A0). Its outcome is $(2, 2, 2)$, and $H(2, 2, 2) < H(0, 3, 3)$.

See [Truth-leaning equilibria give the optimal mechanism outcome in evidence games](commitment-does-not-help-in-evidence-games.md) for equilibria that satisfy both (A0) and (P0).

## Sources

- S. Hart, I. Kremer and M. Perry, "Evidence games: truth and commitment", *American Economic Review* 107(3) (2017), 690–713: Appendix B.4, Example 6, pp. 709–710. The source calls the equilibrium in item 3 a sequential equilibrium.
