# Limit cycles in Kaldor's trade cycle model with linear saving and investment that is a bounded function of output minus a multiple of the capital stock

Let $Y$ be output and $K$ the capital stock. Saving is $sY$. Investment is $\varphi(Y) - cK$, where $\varphi : \mathbb{R} \to \mathbb{R}$ is continuously differentiable and bounded. Output adjusts at the speed $\alpha$ to the difference between investment and saving, and capital depreciates at the rate $\delta$:

$$Y' = \alpha \bigl( \varphi(Y) - cK - sY \bigr), \qquad K' = \varphi(Y) - cK - \delta K,$$

with constants $\alpha, s, c, \delta > 0$. No sign is imposed on $Y$ and $K$. Suppose that the equation $\delta \varphi(Y) = s (c + \delta) Y$ has exactly one real solution $Y^*$, and that

$$s + \frac{c + \delta}{\alpha} < \varphi'(Y^*) < \frac{s (c + \delta)}{\delta}.$$

Then $(Y^*, K^*)$ with $K^* = s Y^* / \delta$ is the only equilibrium. Every solution with another initial point exists for all $t \ge 0$, and its [forward limit set](../../../Dynamics/low-dimensional-dynamics/poincar-bendixson-theorem/forward-limit-set.md) is the orbit of a nonconstant periodic solution. Moreover, at least one such periodic orbit is a limit cycle: it is the forward limit set of a solution that starts outside it.

## Expansion

Every point lies in a large rectangle at whose edges the vector field points strictly inwards, because $\varphi$ is bounded; so solutions exist and stay bounded for $t \ge 0$. At the equilibrium the trace of the Jacobian matrix is $\alpha(\varphi'(Y^*) - s) - (c + \delta) > 0$ and its determinant is $\alpha (s(c + \delta) - \delta \varphi'(Y^*)) > 0$. So the equilibrium is a source, and no other solution has it in its forward limit set. The Poincaré–Bendixson theorem then gives the periodic orbit. A solution that starts on the edge of such a rectangle never returns there, so it does not lie on its limit orbit. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Chang and Smyth for the existence of a limit cycle in Kaldor's model, compare the assumptions on saving and investment with those of the statement and give the place.

## Depends on

- [Forward limit set of an integral curve](../../../Dynamics/low-dimensional-dynamics/poincar-bendixson-theorem/forward-limit-set.md)

## Proof depends on

- [Poincaré–Bendixson theorem](../../../Dynamics/low-dimensional-dynamics/poincar-bendixson-theorem/poincare-bendixson.md)

## Sources

- N. Kaldor, "A model of the trade cycle", *The Economic Journal* 50 (1940), 78–92 (not read; unverified).
- W. W. Chang and D. J. Smyth, "The existence and persistence of cycles in a non-linear model: Kaldor's 1940 model re-examined", *The Review of Economic Studies* 38 (1971), 37–44 (not read; unverified).
