# Goodwin's growth cycle and its conserved quantity

An economy produces output $Y = K / \kappa$ from capital $K$, with a constant capital–output ratio $\kappa > 0$. Output per worker grows at the constant rate $a$ and the labour supply at the constant rate $b$. Wages are consumed and profits are invested, without depreciation, so that $K' = (1 - u) Y$, where $u$ is the share of wages in output. The real wage grows at the rate $-g + hv$, where $v$ is the employment rate, that is, employment divided by the labour supply. Here $a, b, g, h$ are real constants with $h > 0$, $a + g > 0$ and $1/\kappa > a + b$. These assumptions give

$$v' = v \Bigl( \frac{1 - u}{\kappa} - a - b \Bigr), \qquad u' = u \, (h v - a - g).$$

Let $(u, v)$ be a solution for $t \ge 0$ with $u(0) > 0$ and $v(0) > 0$. Then $u(t) > 0$ and $v(t) > 0$ for every $t \ge 0$, and the quantity

$$H(u, v) = h v - (a + g) \ln v + \frac{u}{\kappa} - \Bigl( \frac{1}{\kappa} - a - b \Bigr) \ln u$$

is constant along the solution. If the solution is not the equilibrium

$$u^* = 1 - \kappa (a + b), \qquad v^* = \frac{a + g}{h},$$

then it is periodic: there is $T > 0$ with $(u, v)(t + T) = (u, v)(t)$ for every $t \ge 0$.

## Remarks

These are the equations of the Lotka–Volterra system, with $v$ in the place of the prey and $u$ in the place of the predator, and $H$ is its [first integral](../../../Biology/population-dynamics/lotka-volterra-predator-prey-model/first-integral.md). They do not keep $u$ and $v$ below $1$, although an employment rate above $1$ has no economic meaning.

## Expansion

Growth rates add up: $v = Y / (\text{output per worker} \times \text{labour supply})$ grows at the rate $K'/K - a - b$, and $u$, the real wage divided by output per worker, grows at the rate $-g + hv - a$. Along a solution, $H' = (h - (a + g)/v)\, v' + (1/\kappa - (1/\kappa - a - b)/u)\, u' = 0$. The function $H$ is strictly convex on the positive quadrant and tends to infinity at its boundary and at infinity, so its level sets above the minimum are closed curves without an equilibrium, and the solutions run around them. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Goodwin's article for the equations of the employment rate and the wage share and for the closed orbits, compare the statement with it and give the place.

## Depends on

None.

## Proof depends on

- [Positive initial populations stay positive for t ≥ 0](../../../Biology/population-dynamics/lotka-volterra-predator-prey-model/pos-of-pos.md)
- [Positive solutions lie on level curves](../../../Biology/population-dynamics/lotka-volterra-predator-prey-model/first-integral-eq.md)
- [Non-equilibrium positive solutions are periodic with a least period](../../../Biology/population-dynamics/lotka-volterra-predator-prey-model/exists-minimal-period.md)

## Sources

- R. M. Goodwin, "A growth cycle", in C. H. Feinstein (ed.), *Socialism, Capitalism and Economic Growth*, Cambridge University Press, 1967 (not read; unverified).
