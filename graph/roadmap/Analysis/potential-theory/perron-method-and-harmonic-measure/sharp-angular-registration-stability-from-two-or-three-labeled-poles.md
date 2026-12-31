# Sharp angular registration stability from two or three labeled poles

Compare two realizations of the disk profile model on the same oriented sensor circle with the same finite set of channel labels. The first has readings

$$H_j(s)=a_jG(s)\frac{1-|z_j|^2}{|\beta(s)-z_j|^2},$$

with $|z_j| < 1$, strengths $a_j>0$, a positive continuous common gain $G$ and an increasing homeomorphism $\beta$ onto the unit circle. Use tildes for the second realization. Normalize both by the same ordered pair of distinct poles: $z_1=\widetilde z_1=0$, $a_1=\widetilde a_1=1$, and $z_2=r$, $\widetilde z_2=\widetilde r$ are positive real numbers. Fix $0 < r_0\le r_1 < 1$ and assume

$$r,\widetilde r\in[r_0,r_1],\qquad \max_j\|\log H_j-\log\widetilde H_j\|_\infty\le\epsilon.$$

Measure angles by the shorter arc in radians:

$$\rho(e^{iu},e^{iv})=\min_{k\in\mathbb Z}|u-v+2\pi k|.$$

There are $C,\epsilon_0>0$ depending only on $r_0,r_1$ such that for $0\le\epsilon\le\epsilon_0$,

$$\sup_s\rho(\beta(s),\widetilde\beta(s))\le C\sqrt{\epsilon}.$$

No larger exponent works uniformly for two poles, even with fixed $r=\widetilde r$ and unit strengths and gains.

If a third label satisfies

$$|z_3|,|\widetilde z_3|\le r_2 < 1,\qquad |\operatorname{Im}z_3|,|\operatorname{Im}\widetilde z_3|\ge b_0>0,$$

then there are $C',\epsilon_0'>0$ depending only on $r_0,r_1,r_2,b_0$ such that for $0\le\epsilon\le\epsilon_0'$,

$$\sup_s\rho(\beta(s),\widetilde\beta(s))\le C'\epsilon.$$

Neither bound requires any derivative control on the registrations.

## Depends on

- [Exact ratio and consistency test for blind disk profiles](exact-ratio-and-consistency-test-for-blind-disk-profiles.md): the paired observations and the normalization by two labeled poles.

## Proof depends on

- [Mean value theorem for real functions](../../real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md): uniform estimates for the scalar functions of the log ratios and distances on bounded intervals.

## Expansion

Separate the sharp two-pole estimate in circle distance from the linear improvement for a third pole separated from the anchor diameter.

## Sources

- Victor Ivrii, [*Partial Differential Equations*][ivrii2021pde], University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026), §6.4.2, (6.4.13)–(6.4.14), [printed pp. 228–229](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=238) (not read; unverified), for the disk Poisson kernel and its integral convention only. The observation model is a hypothesis. The stability bounds and sharpness are derived here.

[ivrii2021pde]: https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf
