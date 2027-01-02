# Constant consumption with nonzero net investment in the one-good Ramsey model

Let $f \colon [0, \infty) \to \mathbb R$ be continuous with $f(0) = 0$, twice differentiable on $(0, \infty)$ with $f' > 0$ and $f'' < 0$ there, and with the Inada conditions $f'(k) \to \infty$ as $k \to 0$ and $f'(k) \to 0$ as $k \to \infty$. In the *one-good Ramsey model*, consumption $c$ and capital $k$ are real numbers and the technology is

$$
F = \{(c, k, \dot k) : c \ge 0,\ k \ge 0,\ c + \dot k \le f(k)\}.
$$

Let the utility function $u$ be real, strictly increasing, concave and differentiable on $(0, \infty)$, with $u(0) = \lim_{c \to 0} u(c)$, which may be $-\infty$, as for $u(c) = \log c$. Take feasible paths, competitive paths and the two investment rules as in [competitive paths and the Hartwick investment rule](competitive-paths-and-the-hartwick-investment-rule.md), where $c(t)$ maximizes $\mu(t) u(c) - p(t) c$ over all $c \ge 0$.

**Theorem.** Let $k_0 > 0$ and $c^\ast > 0$ with $c^\ast \ne f(k_0)$. Then there are $T > 0$, a path $(c, k)$ feasible from $k_0$, discount factors $\mu$ and prices $(p, q)$ such that

1. the path is competitive during $(0, T)$ at $\mu$ and $(p, q)$, and $c$ and $\dot k$ are differentiable on $(0, T)$;
2. $c(t) = c^\ast$ for every $t \in (0, T)$, so utility is constant on $(0, T)$;
3. $q(t)\dot k(t) = \nu$ for every $t \in (0, T)$, where $\nu$ is a nonzero constant with the sign of $f(k_0) - c^\ast$.

In particular, constant utility on an interval does not imply that the Hartwick investment rule $q\dot k = 0$ is followed there: the converse of the ordinary [Hartwick result](hartwick-result-and-its-converse.md) fails.

## Remarks

The source's claims beyond the statement above. In the source's Ramsey example, $\nu < 0$ and consumption exceeds output for a while.

See part 4 of [The Hartwick result and its converse](hartwick-result-and-its-converse.md) for the converse of the generalized Hartwick result.

## Depends on

- [Competitive paths and the Hartwick investment rule](competitive-paths-and-the-hartwick-investment-rule.md)

## Proof depends on

- [Picard–Lindelöf theorem with an explicit existence interval](../../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/picard-iteration/picard-lindelof-theorem.md): the solution of $\dot k = f(k) - c^\ast$ near $t = 0$, and its uniqueness.

## Expansion

- Solve $\dot k = f(k) - c^\ast$ from $k_0$ as long as $k > 0$, and continue the path after $T$ with positive capital.
- Take $q = p = \exp(-\int_0^t f'(k))$ and $\mu = p/u'(c^\ast)$, and check the two maximizations by concavity of $u$ and $f$.

## Sources

- G. B. Asheim, W. Buchholz and C. Withagen, "The Hartwick rule: myths and facts", *Environmental and Resource Economics* 25(2):129–150, 2003, <https://doi.org/10.1023/A:1023909217989>; discussion paper version, CentER Discussion Paper 2002-52, Tilburg University, 22 May 2002: Incorrect Claim 1 with its Ramsey counterexample. The theorem, with its hypotheses on $k_0$ and $c^\ast$ and its explicit prices, is derived here.
