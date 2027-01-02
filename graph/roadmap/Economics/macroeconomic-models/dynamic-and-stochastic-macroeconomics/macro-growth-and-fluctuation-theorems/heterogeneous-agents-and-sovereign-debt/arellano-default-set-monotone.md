# Arellano default set properties

In the quantitative sovereign default model, default sets grow with debt, default at an endowment implies default at every lower one when shocks are i.i.d., default costs no output or only the output above a threshold, and exclusion is permanent, and bond prices are weakly decreasing in debt. Spreads are countercyclical under a further condition on the choice of debt.

**Setting.** Take the [Sovereign default economy](sovereign-default-economy.md) with $\theta\in[0,1]$ and Arellano's output cost $h(y)=\min\{y,\hat y\}$ for a threshold $\hat y>0$. Recall $B<0$ is debt and $D(B)$ is the default set.

**Theorem (Arellano 2008).**

1. If $B^1\le B^2$, then $D(B^2)\subseteq D(B^1)$: more debt enlarges the default set.
2. In the i.i.d. case with no output loss in default ($h(y)=y$) and permanent exclusion ($\theta=0$), $y^1<y^2$ and $y^2\in D(B)$ imply $y^1\in D(B)$ (Arellano, Propositions 2–3).
3. The price $q(B',y)$ is nondecreasing in $B'$, and wherever strictly positive, its yield $1/q(B',y)-1$ is nonincreasing in $B'$.

With i.i.d. shocks and permanent exclusion, part 2 also holds for the output cost $h(y)=\min\{y,\hat y\}$. If moreover the government's choice of $B'$ for given $B$ is nondecreasing in $y$ and has a positive price, spreads are countercyclical: with i.i.d. shocks the yield does not depend on $y$ for fixed $B'$, so by part 3 it does not rise when income does.

## Expansion

- Show $v^{c}(B,y)$ is nondecreasing in $B$ while $v^{d}$ does not depend on $B$; part 1 follows from the definition of $D(B)$.
- With i.i.d. shocks continuation values do not depend on current $y$, and with no output loss and permanent exclusion comparing current utilities at the two endowments gives part 2. For $h(y)=\min\{y,\hat y\}$ let the government repay at $y^1$ with the choice $B'$, and put $z=B-q(B')B'$. If $z>0$, the same choice is better than default at every $y$, because $y+z>h(y)$ and market access is worth at least as much as exclusion later on. If $z\le0$, then $u(y+z)-u(h(y))$ is nondecreasing in $y$, below $\hat y$ by concavity and above it because $h$ is constant there. In both cases the government also repays at $y^2>y^1$.
- Part 3: $\delta(B',y)$ is nonincreasing in $B'$ by part 1, and $q=(1-\delta)/(1+r)$.

## Depends on

- [Sovereign default economy](sovereign-default-economy.md)

## Proof depends on

- [Sovereign default economy](sovereign-default-economy.md)

## Sources

- [Arellano (2008), Default Risk and Income Fluctuations in Emerging Economies, American Economic Review 98(3), 690-712](https://doi.org/10.1257/aer.98.3.690)
