# Noisy cheap talk

A sender privately observes her type $\theta \in [0, 1]$, drawn from a distribution $F$ with an everywhere positive density, and sends a message $m \in M = [0, 1]$; a receiver then takes an action $a \in \mathbb{R}$. Payoffs are $U^S(a, \theta, b)$ for the sender and $U^R(a, \theta) = U^S(a, \theta, 0)$ for the receiver, twice continuously differentiable, with ideal actions that exist for every $\theta$ and $b$, $U^S_{11} < 0 < U^S_{12}$, $U^R_{11} < 0 < U^R_{12}$, and $U^S_{13} > 0$; the bias satisfies $b > 0$. In the *noise model* with error probability $\varepsilon \in (0, 1)$ and an error distribution $G$ on $M$ with everywhere positive density $g$, independent of the type and of the message sent, the receiver observes the sent message with probability $1 - \varepsilon$ and otherwise a draw from $G$, and cannot tell which happened. With $\varepsilon = 0$ this is the Crawford–Sobel (CS) model. Equilibrium means perfect Bayesian equilibrium, with sender behavior strategies $\sigma : [0, 1] \to \Delta(M)$ and receiver pure strategies $\rho : M \to \mathbb{R}$.

In the *uniform–quadratic case*, $F$ and $G$ are uniform on $[0, 1]$, $U^S(a, \theta, b) = -(\theta + b - a)^2$ and $U^R(a, \theta) = -(\theta - a)^2$. Equilibria are compared by ex ante expected payoffs; in this case $\mathbb{E}U^S = \mathbb{E}U^R - b^2$ in every equilibrium, so a higher receiver payoff is a Pareto improvement.

**Theorem.** In the uniform–quadratic case, if $b < 1/2$ and $b \ne 1/(2N^2)$ for every integer $N > 1$, there is $\bar\varepsilon > 0$ such that for every $\varepsilon \in (0, \bar\varepsilon)$ the noise model has an equilibrium that is Pareto superior to every equilibrium of the CS model.

## Remarks

In the constructed equilibrium the lowest interval of types spreads its messages uniformly over the whole message space and each higher interval sends one message of its own; after any other message, the small chance that messages are garbled pulls the receiver's action from the midpoint of the lowest interval towards the prior mean.

## Depends on

None: the statement introduces every object it uses.

## Proof depends on

- [Intermediate value theorem](../../../Analysis/real-functions/continuity-and-functional-equations/continuity-on-intervals/intermediate-value-theorem.md)

## Sources

- A. Blume, O. J. Board and K. Kawamura, "Noisy talk", *Theoretical Economics* 2(4) (2007), 395–440: Section 2.1 (setup and assumptions), Section 2.2 (equilibrium), the uniform–quadratic specification at the start of Section 3, the payoff identity in Section 4 and Proposition 9 with its proof in the Appendix. Read in the published version (open access).
