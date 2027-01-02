# Demand and common slope from the Gorman polar form

Let $n \ge 0$ be an integer, $P \subseteq \mathbb{R}^n_{++}$ a nonempty open set of prices and $J \subseteq (0, \infty)$ a nonempty open income interval. Let $u : \mathbb{R}^n_{+} \to \mathbb{R}$ be a utility function, and for $(p, m) \in P \times J$ let $x(p, m)$ maximize $u$ over the $z \in \mathbb{R}^n_{+}$ with $p \cdot z \le m$. Suppose that there are differentiable functions $c, d : P \to \mathbb{R}$ with $d > 0$, and a differentiable function $F$ with $F' > 0$ on an open interval containing the values $c(p) + d(p)\, m$, such that

$$
u\bigl(x(p, m)\bigr) = F\bigl(c(p) + d(p)\, m\bigr), \qquad (p, m) \in P \times J.
$$

Then, for every $(p, m) \in P \times J$,

$$
x(p, m) = -\frac{\nabla c(p) + m\, \nabla d(p)}{d(p)}.
$$

In particular $x$ is affine in $m$ with slope $-\nabla \log d(p)$. So consumers with the same function $d$ have the same slope, which is the slope $b(p)$ in [Gorman's aggregation theorem](gorman-polar-form-aggregation.md).

The statement is derived here.

## Proof depends on

- [Roy's identity](../duality-of-expenditure-and-indirect-utility/roy-s-identity.md): the demand as a quotient of derivatives of the indirect utility.

## Proof sketch

The indirect utility is $v(p, m) = F(c(p) + d(p)\, m)$ on the open set $P \times J$. It is differentiable there, with $\partial v/\partial m = F'\, d > 0$ and $\nabla_p v = F'\, (\nabla c + m\, \nabla d)$. Roy's identity gives $x = -\nabla_p v / (\partial v/\partial m)$, and $F'$ cancels.

## Expansion

- Compare the formula with Exercise 4.B.1 of the source below.

## Sources

- Andreu Mas-Colell, Michael D. Whinston and Jerry R. Green, *Microeconomic Theory*, Oxford University Press, 1995, Section 4.B, Proposition 4.B.1 with Exercise 4.B.1 (p. 107, sufficiency of the Gorman polar form via Roy's identity).
