# Houthakker's aggregation of fixed-coefficient firms with power-law capacities

Let $n \ge 1$, $A > 0$ and $\alpha_1, \dots, \alpha_n > 0$, and put $\sigma = \alpha_1 + \dots + \alpha_n$. An industry consists of a continuum of small firms. A firm of type $a = (a_1, \dots, a_n) \in (0, \infty)^n$ needs the amount $a_i$ of each input $i$ for one unit of output, and the capacities of the firms, in units of output, have the density

$$\varphi(a) = A \prod_{i=1}^{n} a_i^{\alpha_i - 1}$$

with respect to Lebesgue measure on $(0, \infty)^n$. A production plan is a measurable function $u : (0, \infty)^n \to [0, 1]$, where $u(a)$ is the share of the capacity of type $a$ that is in use. It has the output $\int u \varphi \, da$ and needs the amount $\int a_i u(a) \varphi(a) \, da$ of input $i$.

For $V = (V_1, \dots, V_n)$ with all $V_i > 0$, let $F(V)$ be the supremum of the outputs of all production plans that need at most $V_i$ of input $i$ for every $i$. Then

$$F(V) = C \prod_{i=1}^{n} V_i^{\alpha_i / (1 + \sigma)}, \qquad C = (A B)^{1 / (1 + \sigma)} \prod_{i=1}^{n} \Bigl( \frac{1 + \sigma}{\alpha_i} \Bigr)^{\alpha_i / (1 + \sigma)},$$

where

$$B = \int_{\{t \in (0, \infty)^n \, : \, t_1 + \dots + t_n \le 1\}} \; \prod_{i=1}^{n} t_i^{\alpha_i - 1} \, dt,$$

which is positive and finite. The supremum is attained, up to null sets only by the plan that uses the full capacity of the firms with $w \cdot a \le 1$ and none of the other firms, where

$$w_i = \frac{\alpha_i}{1 + \sigma} \cdot \frac{F(V)}{V_i} \qquad (i = 1, \dots, n).$$

So the industry has a Cobb–Douglas production function whose exponents have the sum $\sigma / (1 + \sigma) < 1$.

## Expansion

For $w \in (0, \infty)^n$ put $G(w) = \int (1 - w \cdot a)^+ \varphi(a) \, da$. The substitution $t_i = w_i a_i$ gives $G(w) = G(1, \dots, 1) \prod_i w_i^{-\alpha_i}$, and it gives the output $A B \prod_i w_i^{-\alpha_i}$ for the plan that uses exactly the firms with $w \cdot a \le 1$. Differentiation in $w_i$ shows that this plan needs the amount $\alpha_i G(w) / w_i$ of input $i$. Its output is therefore $(1 + \sigma) G(w)$. For given $V$ one can solve for $w$, and the output becomes the stated product. Any plan $u$ that needs at most $V$ has an output of at most $w \cdot V + \int (1 - w \cdot a) u \varphi \, da \le w \cdot V + G(w)$, with equality only for the stated plan. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Houthakker for the derivation of a Cobb–Douglas function from a Pareto distribution of input coefficients, compare the statement with it and give the place.

## Depends on

- [Cobb–Douglas production function](../../cobb-douglas-cost-function/cobb-douglas.md)

## Proof depends on

- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md), for the derivative of $G$

## Sources

- H. S. Houthakker, *The Pareto distribution and the Cobb–Douglas production function in activity analysis*, Review of Economic Studies 23 (1955), 27–31 (not read; unverified).
