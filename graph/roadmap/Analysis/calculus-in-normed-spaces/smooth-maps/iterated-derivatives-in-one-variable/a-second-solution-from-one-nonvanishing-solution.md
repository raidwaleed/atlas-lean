# A second solution from one nonvanishing solution

Let $p,q:\mathbb{R}\to\mathbb{R}$ be continuous on an open interval $I\subseteq\mathbb{R}$, possibly unbounded. Suppose that $y_1:\mathbb{R}\to\mathbb{R}$ belongs to $C^2(I)$, is a known solution of $y''+p(x)y'+q(x)y=0$ throughout $I$, and is nowhere zero on $I$. Fix $a\in I$. Define, for $x\in I$,

$$
y_2(x)=y_1(x)\int_a^x \frac{\exp\!\left(-\int_a^t p(s)\,ds\right)}{y_1(t)^2}\,dt,
$$

where both integrals are oriented Lebesgue integrals. Then $y_2\in C^2(I)$ and solves $y''+p(x)y'+q(x)y=0$ throughout $I$. The restrictions of $y_1$ and $y_2$ to $I$ are linearly independent over $\mathbb{R}$.

## Proof sketch

Write $y_2=y_1v$. The coefficient of $v$ vanishes because $y_1$ solves the homogeneous equation. Setting $w=v'$ leaves the first-order equation $y_1w'+(2y_1'+p y_1)w=0$.

Thus $(y_1^2w)'=-p y_1^2w$. Multiplying by $\exp(\int_a^x p)$ makes the derivative of the product zero. Choose the product constant to be one and integrate $w$ to obtain the displayed formula. Since $w>0$, $v=y_2/y_1$ is not constant, so $y_2$ is not a scalar multiple of $y_1$. For the example $y_1=x$ in the remarks, with a different normalization, the reduced equation is $xw'+3w=0$. Choosing the integration constants as in the example gives $w=-2/x^3$, $v=1/x^2$, and hence $y_2=1/x$.

The proof uses:

- [Derivative of an interval integral at the upper endpoint](../../../real-functions/integration/derivative-of-an-interval-integral-at-the-upper-endpoint.md): the inner primitive differentiates to $p$, and the outer primitive $y_2/y_1$ has derivative $\exp(-\int_a^x p(s)\,ds)/y_1(x)^2$.
- [Mean value theorem for real functions](../../../real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md): a zero derivative gives a constant integrating-factor product; the positive derivative of the ratio prevents proportionality.

## Remarks

The source's claims beyond the statement above. In a worked example the source takes $y_1(x)=x$ as a solution of $y''+x^{-1}y'-x^{-2}y=0$, obtains the second solution $y_2=1/x$ by reduction of order, and gives the general solution $C_1x+C_2/x$ (Lebl, 2026, edition 6, version 6.12, §2.1, p. 82). It writes the companion with indefinite integrals and poses its solution property, for $y_1$ without zeros, as an exercise (Lebl, 2026, edition 6, version 6.12, Exercise 2.1.8, p. 83).

## Sources

- Jiří Lebl, *Notes on Diffy Qs: Differential Equations for Engineers*, edition 6, version 6.12 (December 11, 2026), [§2.1, Theorem 2.1.3 and the reduction-of-order construction, printed pp. 81–83](https://www.jirka.org/diffyqs/diffyqs.pdf#page=81), especially [the companion formula and worked example, p. 82](https://www.jirka.org/diffyqs/diffyqs.pdf#page=82). The nonvanishing hypothesis occurs in Exercise 2.1.8, p. 83; finding independent companions for the examples is posed as an exercise in Exercises 2.1.9(b) and 2.1.10(b), p. 83. Fixed lower limits choose constants in the two antiderivatives.
