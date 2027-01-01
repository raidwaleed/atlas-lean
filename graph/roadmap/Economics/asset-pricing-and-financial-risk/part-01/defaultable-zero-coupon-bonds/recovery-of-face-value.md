# Defaultable zero-coupon bond with recovery of face value

Let $(\Omega, \mathcal{F}, P)$ be a probability space with a filtration $(\mathcal{F}_t)_{t \ge 0}$ satisfying the usual conditions. Let $T \ge 0$ be a fixed date, let $\tau$ be a stopping time with values in $[0, \infty]$, and let $L$ be a (possibly random) fractional loss process with values in $[0, 1]$ such that $L_\tau$ is $\mathcal{F}_\tau$-measurable; on $\{\tau = \infty\}$, $L_\tau$ stands for $L_0$.

Under *recovery of face value*, a defaultable zero-coupon bond with face value $F$, maturity $T$ and default time $\tau$ is the [defaultable claim](defaultable-claim.md) $((X, T), (X', \tau))$ with $X = F$ and $X' = (1 - L_\tau) F$.

## Remarks

The source's claims beyond the statement above. On $\{\tau \le T\}$ the holder receives the fraction $1 - L_\tau$ of the face value immediately at default, and on $\{\tau > T\}$ the face value at $T$. Let $r$ be a predictable short-rate process and $Q$ an equivalent martingale measure for $r$, and let the [claim that the bond generates](contingent-claim-generated-by-a-defaultable-claim.md) satisfy the integrability conditions on the page on the [ex-dividend price](ex-dividend-price-of-a-contingent-claim.md). The price of the bond at $t < \min(T, \tau)$ is

$$
U_t = E^Q_t\Big[\exp\Big(-\int_t^{\min(T, \tau)} r_u \, du\Big) \big(F \mathbf{1}_{\{\tau > T\}} + (1 - L_\tau) F \mathbf{1}_{\{\tau \le T\}}\big)\Big],
$$

where $E^Q_t$ is the expectation under $Q$ given $\mathcal{F}_t$. The source takes the face value to be $1$; a general face value $F$ is this page's convention.

## Sources

- D. Duffie and K. J. Singleton, "Modeling term structures of defaultable bonds", *The Review of Financial Studies* 12 (1999), 687–720; authors' copy, version of 4 February 1999: <https://web.stanford.edu/~duffie/ds.pdf>, Section 2.2 (contingent claims and their ex-dividend price (6), defaultable claims and the generated claim (7)) and Section 3.1 (the recovery-of-face-value formulation RFV).
