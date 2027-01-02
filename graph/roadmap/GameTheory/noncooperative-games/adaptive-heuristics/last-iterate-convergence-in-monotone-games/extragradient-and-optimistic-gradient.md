# Extragradient method

Let $E$ be a real inner product space, $F : E \to E$ an operator, $\mathcal{Z} \subseteq E$ a set and $\eta$ a real number, the step size. Let $\Pi_{\mathcal{Z}}$ be the [nearest-point projection](../../../../Analysis/hilbert-spaces/hilbert-projection-theorem/convex-projection.md) onto $\mathcal{Z}$: when $\mathcal{Z}$ is nonempty, complete and convex, $\Pi_{\mathcal{Z}}(x)$ is the unique point of $\mathcal{Z}$ nearest to $x$; for any other set $\mathcal{Z}$ its value is an unspecified point of $E$. The *extragradient step* maps a point $z \in E$ to

$$
\Pi_{\mathcal{Z}}\bigl(z - \eta F(z_{1/2})\bigr), \qquad \text{where } z_{1/2} = \Pi_{\mathcal{Z}}\bigl(z - \eta F(z)\bigr).
$$

For a nonempty, complete and convex set $\mathcal{Z}$ and $\eta > 0$, iterating this step from a starting point $z_0 \in \mathcal{Z}$ is the *extragradient method*:

$$
z_{t + 1/2} = \Pi_{\mathcal{Z}}\bigl(z_t - \eta F(z_t)\bigr), \qquad z_{t+1} = \Pi_{\mathcal{Z}}\bigl(z_t - \eta F(z_{t+1/2})\bigr), \qquad t = 0, 1, 2, \dots
$$

See [Optimistic gradient descent-ascent](optimistic-gradient-descent-ascent.md) for the method with one new operator evaluation per step, and [Smooth monotone game and monotone variational inequality](smooth-monotone-game-variational-inequality.md) for the operators of games.

## Remarks

The source's claims beyond the statement above. For a nonempty closed convex set $\mathcal{Z} \subseteq \mathbb{R}^d$ and $\eta > 0$, $\Pi_{\mathcal{Z}}$ is the Euclidean projection, and the method started at a point of $\mathcal{Z}$ evaluates $F$ only at points of $\mathcal{Z}$.

## Sources

- G. M. Korpelevich, "The extragradient method for finding saddle points and other problems", Ekonomika i Matematicheskie Metody 12 (1976).
