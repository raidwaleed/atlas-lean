# Limits of equilibria of perturbed evidence games with one zero bonus or minimum probability

Consider an [evidence game](evidence-game.md) with types $T = \{0, 2, 4, 6\}$, the uniform prior on $T$, the message sets $L(0) = \{0, 4\}$, $L(2) = T$, $L(4) = \{4\}$ and $L(6) = \{4, 6\}$, and the principal's payoffs $h_t(x) = -(x - t)^2$ for $t \in T$ and $x \in \mathbb R$. Outcomes list the types in increasing order.

For a number $0 < \varepsilon \le 1$, let $\Gamma^\varepsilon$ be the perturbed game of [Truth-leaning equilibrium of an evidence game](truth-leaning-equilibrium-of-an-evidence-game.md) with one of the following two choices of the bonuses $\varepsilon_t$ and the minimum probabilities $\varepsilon_{t \mid t}$, the value $0$ also being allowed where it is named:

- $\varepsilon_6 = 0$, and all other bonuses and all minimum probabilities equal $\varepsilon$;
- $\varepsilon_{6 \mid 6} = 0$, and all other minimum probabilities and all bonuses equal $\varepsilon$.

An equilibrium of $\Gamma^\varepsilon$ is a pair $(\sigma, \rho)$ that satisfies the two conditions stated on that page, the second one for every message $s$ with $\bar\sigma(s) > 0$. In the second case message $6$ may be sent by no type; it then has no posterior, and its reward is not restricted, as in (P) of [Equilibrium of an evidence game](equilibrium-of-an-evidence-game.md).

For each of the two choices, the games $\Gamma^\varepsilon$ with sufficiently small $\varepsilon$ have equilibria $(\sigma^\varepsilon, \rho^\varepsilon)$ whose outcomes, with entries $\max_{s \in L(t)} \rho^\varepsilon(s)$, converge to $(3, 3, 3, 3)$ as $\varepsilon \to 0$. The vector $(3, 3, 3, 3)$ is not an [optimal mechanism outcome](optimal-mechanism-outcome-of-an-evidence-game.md) of the unperturbed game.

See [Optimal mechanism outcome of a four-type evidence game](optimal-mechanism-outcome-of-a-four-type-evidence-game.md) for the optimal mechanism outcome of this game, and [Truth-leaning equilibria give the optimal mechanism outcome in evidence games](commitment-does-not-help-in-evidence-games.md) for truth-leaning equilibria.

## Depends on

- [Evidence game](evidence-game.md)
- [Equilibrium of an evidence game](equilibrium-of-an-evidence-game.md)
- [Truth-leaning equilibrium of an evidence game](truth-leaning-equilibrium-of-an-evidence-game.md)
- [Optimal mechanism outcome of an evidence game](optimal-mechanism-outcome-of-an-evidence-game.md)

## Proof depends on

- [Optimal mechanism outcome of a four-type evidence game](optimal-mechanism-outcome-of-a-four-type-evidence-game.md)

## Sources

- S. Hart, I. Kremer and M. Perry, "Evidence games: truth and commitment", *American Economic Review* 107(3) (2017), 690–713: Appendix B.6, Example 8, pp. 710–711.
