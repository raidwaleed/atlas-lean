# Static trade-off between the tax advantage of debt and bankruptcy costs

At the end of one period the assets of a firm are worth $X$ before tax, where $X$ is a positive random variable with finite mean, distribution function $F$ and a density $f$ that is continuous and positive on $(0, \infty)$. The firm has promised to pay its creditors the amount $D \ge 0$ at that time.

- If $X \ge D$, the creditors receive $D$, and the shareholders receive $X - D$ minus a tax at the rate $\tau \in (0, 1)$ on $X - D$.
- If $X < D$, the firm is bankrupt: a fraction $\alpha \in (0, 1]$ of $X$ is lost, the creditors receive $(1 - \alpha) X$, no tax is paid, and the shareholders receive nothing.

Claims are valued by their expected payments, so the value of the firm to creditors and shareholders together is

$$W(D) = E[X] - \tau E\bigl[(X - D)^+\bigr] - \alpha E\bigl[X \mathbf{1}_{\{X < D\}}\bigr].$$

Suppose that the function $D \mapsto D f(D) / (1 - F(D))$ is strictly increasing on $(0, \infty)$ and that its limit as $D \to \infty$, which may be infinite, is larger than $\tau / \alpha$. Then there is exactly one $D^* > 0$ with

$$\frac{D^* f(D^*)}{1 - F(D^*)} = \frac{\tau}{\alpha},$$

and $D^*$ is the only maximizer of $W$ on $[0, \infty)$. So, for a fixed law of $X$, $D^*$ increases with $\tau$ and decreases with $\alpha$, as long as the assumptions hold.

## Remarks

[Leland optimal capital structure with endogenous default](leland-endogenous-default-capital.md) balances the same two effects for perpetual debt in continuous time, where the shareholders choose the time of default.

## Expansion

For $D > 0$ the derivative is $W'(D) = \tau (1 - F(D)) - \alpha D f(D)$: a little more debt saves tax when the firm is solvent, and makes it bankrupt when $X$ is just above $D$. Divided by $1 - F(D) > 0$, it is $\tau$ minus $\alpha$ times the increasing function of the statement. That function tends to $0$ at $0$, since otherwise $f$ would not be integrable near $0$. So $W'$ changes sign once, from positive to negative. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Kraus and Litzenberger for the optimal debt with corporate taxes and bankruptcy penalties, compare their model and its assumptions with the statement and give the place.

## Depends on

None.

## Proof depends on

None.

## Sources

- A. Kraus and R. H. Litzenberger, "A state-preference model of optimal financial leverage", *The Journal of Finance* 28 (1973), 911–922 (not read; unverified).
