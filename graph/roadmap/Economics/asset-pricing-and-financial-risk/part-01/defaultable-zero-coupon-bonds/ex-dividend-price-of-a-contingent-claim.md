# Ex-dividend price of a contingent claim

Let $(\Omega, \mathcal{F}, P)$ be a probability space with a filtration $(\mathcal{F}_t)_{t \ge 0}$ satisfying the usual conditions, let $r$ be a predictable short-rate process, and let $Q$ be an equivalent martingale measure for $r$. Let $(Z, \sigma)$ be a [contingent claim](contingent-claim.md) with $Z = 0$ on $\{\sigma = \infty\}$ (for example with $\sigma < \infty$), such that $r$ is integrable on $[0, \sigma]$ where $\sigma < \infty$ and the random variable in the brackets below is integrable under $Q$. Its *ex-dividend price* at a time $t < \sigma$ is

$$
U_t = E^Q_t\Big[\exp\Big(-\int_t^\sigma r_u \, du\Big) Z\Big],
$$

where $E^Q_t$ is the expectation under $Q$ given $\mathcal{F}_t$.

The random variable $U_t$ is defined by this formula for every contingent claim and at every $t \ge 0$, with these conventions: $\int_t^\sigma r_u \, du = -\int_\sigma^t r_u \, du$ where $\sigma < t$; the integral is $0$ where $\sigma = \infty$, so that $Z$ enters there without a discount, and where $r$ is not integrable between $t$ and $\sigma$; and $U_t = 0$ if the random variable in the brackets is not integrable under $Q$.

## Remarks

The existence of the expectation in the formula for $U_t$ can be read as part of the assumption that $Q$ exists; the statement above writes the integrability out.

See [Defaultable zero-coupon bond with recovery of face value](recovery-of-face-value.md) and [Defaultable zero-coupon bond with recovery of treasury](recovery-of-treasury.md) for the prices of two defaultable bonds.

## Sources

- D. Duffie and K. J. Singleton, "Modeling term structures of defaultable bonds", *The Review of Financial Studies* 12 (1999), 687–720; authors' copy, version of 4 February 1999: <https://web.stanford.edu/~duffie/ds.pdf>, Section 2.2 (contingent claims and their ex-dividend price (6)).
