# Carroll-Kimball concavity of the consumption function

With HARA utility and positive prudence, labor-income uncertainty makes the optimal consumption function concave in wealth, and strictly concave on the interior wealth region when absolute prudence is strictly decreasing and the incomes are independent with a later one nondegenerate, or the last income is nondegenerate given all that is known one date before; there the marginal propensity to consume falls as wealth rises.

**Setting.** A consumer lives for dates $t=0,\dots,T$ and maximizes $\mathbb{E}_0\sum_{t=0}^{T}\beta^tu(c_t)$ with $\beta>0$, gross return $R>0$, wealth $w_{t+1}=R(w_t-c_t)+y_{t+1}$ and random labor income $y_{t+1}$ independent of choices, with no liquidity constraints beyond solvency at $T$. Utility is HARA, $u'(c)=(\alpha+\gamma c)^{-1/\gamma}$ type with $u'>0$, $u''<0$, $u'''>0$ on its domain, and $c_t(w)$ denotes optimal consumption at date $t$ on the set of wealth levels where the problem has a solution. This page also assumes that independent incomes come without advance information: at date $t$ nothing is known about $y_{t+1},\dots,y_T$ beyond their laws.

**Theorem (Carroll and Kimball 1996).**

1. For each $t$, $c_t(w)$ is concave in $w$.
2. If absolute prudence $-u'''/u''$ is strictly decreasing (here, HARA with $\gamma>0$) and the incomes $y_1,\dots,y_T$ are independent with at least one of $y_{t+1},\dots,y_T$ nondegenerate, then the strict-concavity result applies on the interior wealth region covered by the backward Euler recursion. Where differentiable, $c_t'(w)$ is strictly decreasing there. Unconditional nondegeneracy alone is insufficient: with $\beta=R=1$, logarithmic utility and future incomes $Y$ and $3-Y$, $Y$ uniform on $\{1,2\}$, the risk cancels and $c_0(w)=(w+3)/3$ is affine. Nor is independence necessary. It can be replaced by a condition on the last income: if at every history $y_T$ is nondegenerate conditional on the information of date $T-1$, then for every $t<T$ consumption at date $t$ is strictly concave in $w$ on that region at every history, whatever the dependence between the incomes.
3. Without income uncertainty, or with exponential utility and independent incomes of known laws with finite exponential moments, $c_t$ is linear in $w$ up to a deterministic intercept where the optimum is interior. If earlier incomes help to predict later ones, the intercept can depend on the history: with exponential utility, $\beta=R=1$, $T=2$ and $y_2=y_1^2$, the interior choice at date $1$ is $c_1(w)=(w+y_1^2)/2$. Linearity in $w$ does not need independence: for exponential utility and exogenous conditional laws of the incomes with finite conditional exponential moments, $c_t=\kappa_tw+b_t$ at an interior optimum, where $\kappa_t$ is deterministic and only $b_t$ depends on the history.

## Expansion

- At $T$, $c_T(w)=w$ is linear; proceed by backward induction on the Euler equation $u'(c_t(w))=\beta R\,\mathbb{E}[u'(c_{t+1}(R(w-c_t(w))+y_{t+1}))]$.
- For HARA, $(u')^{-\gamma}$ is affine in consumption, so concavity of $c_{t+1}$ makes the expected marginal utility, inverted through the affine transform, a concave function of saving.
- Strict decrease of absolute prudence turns the mixing over nondegenerate income into strict concavity. At date $T-1$ this uses only that $y_T$ is nondegenerate given the history. Here $\gamma>0$, and with the saving $s=w-c_{T-1}$ the inverted expected marginal utility is, up to an increasing affine map, the power mean with exponent $-1/\gamma$ of the values of $\alpha+\gamma(Rs+y_T)$. It is strictly concave in $s$, because the vectors of these values for two different $s$ are not proportional. So $c_{T-1}$ is strictly concave, first in $s$ and then in $w=s+c_{T-1}$. Going backward, the power mean is increasing and concave in the consumption levels of the next date, so their strict concavity passes on to $c_t$, for any dependence between the incomes.
- For exponential utility, $u'(c)=e^{-ac}$ with $a>0$, let $c_{t+1}=\kappa_{t+1}w+b_{t+1}$, where $\kappa_{t+1}>0$ is deterministic and $b_{t+1}$ depends on the history. In the Euler equation the factor $e^{-a\kappa_{t+1}R(w-c_t)}$ comes out of the conditional expectation, and what remains depends on the history alone. So $c_t=\kappa_tw+b_t$ with $\kappa_t=\kappa_{t+1}R/(1+\kappa_{t+1}R)$. The induction starts with $\kappa_T=1$ and $b_T=0$.

## Depends on

None.

## Proof depends on

None.

## Sources

Original paper: Christopher D. Carroll and Miles S. Kimball (1996), On the concavity of the consumption function, Econometrica 64(4), 981-992. Related record by Carroll restating and extending the result:

- [Carroll (2001), A Theory of the Consumption Function, With and Without Liquidity Constraints, Journal of Economic Perspectives](https://doi.org/10.1257/jep.15.3.23)
