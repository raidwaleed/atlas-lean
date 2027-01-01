# Optimistic gradient descent-ascent

Let $E$ be a real inner product space, $F : E \to E$ an operator, $\mathcal{Z} \subseteq E$ a set and $\eta$ a real number, the step size. Let $\Pi_{\mathcal{Z}}$ be the [nearest-point projection](../../../../Analysis/hilbert-spaces/hilbert-projection-theorem/convex-projection.md) onto $\mathcal{Z}$: when $\mathcal{Z}$ is nonempty, complete and convex, $\Pi_{\mathcal{Z}}(x)$ is the unique point of $\mathcal{Z}$ nearest to $x$; for any other set $\mathcal{Z}$ its value is an unspecified point of $E$. The *optimistic gradient descent-ascent step* maps a pair $(w, z)$ of points of $E$ to the pair

$$
\bigl(w',\ \Pi_{\mathcal{Z}}(w' - \eta F(z))\bigr), \qquad \text{where } w' = \Pi_{\mathcal{Z}}\bigl(w - \eta F(z)\bigr).
$$

It evaluates $F$ only at $z$. For a nonempty, complete and convex set $\mathcal{Z}$ and $\eta > 0$, iterating this step from a starting pair $(w_0, z_0)$ with $z_0 \in \mathcal{Z}$ is *optimistic gradient descent-ascent*, also called Popov's method:

$$
w_{t+1} = \Pi_{\mathcal{Z}}\bigl(w_t - \eta F(z_t)\bigr), \qquad z_{t+1} = \Pi_{\mathcal{Z}}\bigl(w_{t+1} - \eta F(z_t)\bigr), \qquad t = 0, 1, 2, \dots
$$

See [Extragradient method](extragradient-and-optimistic-gradient.md) for the method with two operator evaluations per step, and [Smooth monotone game and monotone variational inequality](smooth-monotone-game-variational-inequality.md) for the operators of games.

## Remarks

The source's claims beyond the statement above. The method needs only one new operator evaluation per step. For a nonempty closed convex set $\mathcal{Z} \subseteq \mathbb{R}^d$ and $\eta > 0$, $\Pi_{\mathcal{Z}}$ is the Euclidean projection, and the method started at a pair with $z_0 \in \mathcal{Z}$ evaluates $F$ only at points of $\mathcal{Z}$.

## Sources

- L. D. Popov, "A modification of the Arrow-Hurwicz method for search of saddle points", Mathematical Notes of the Academy of Sciences of the USSR 28(5) (1980).
