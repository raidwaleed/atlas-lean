# Weighted-stage peak of the SI(k)R model

**Model.** With transmission rate $\beta>0$, stage exit rate $\delta>0$ and $k\ge1$ infectious stages,

$$\dot S=-\beta SI,\qquad \dot I_1=\beta SI-\delta I_1,\qquad \dot I_i=\delta I_{i-1}-\delta I_i\ (2\le i\le k),\qquad \dot R=\delta I_k,$$

where $I=\sum_iI_i$, $S(0)=1-\varepsilon$, $I_1(0)=\varepsilon$, other stages empty and $R(0)=0$. Take $0<\varepsilon<1$ (assumed here; not stated in the source). All maxima are over $t\ge0$. The infectious period is Erlang with mean $k/\delta$, so $R_0=\beta k/\delta$. Define the weighted stage functional (remaining infectious-stage mass)

$$V^{(k)}(t)=\sum_{i=1}^k(k-i+1)\,I_i(t)\le k\,I(t),\qquad V^{(k)}_{\max}=\max_t V^{(k)}(t),\qquad W^{(k)}_{\max}=V^{(k)}_{\max}/k,\qquad I^{(k)}_{\max}=\max_tI(t).$$

**Proposition (explicit weighted peak).** If $1-\varepsilon>\delta/(k\beta)$,

$$V^{(k)}_{\max}=k-\frac\delta\beta-\frac\delta\beta\ln\frac{\beta k(1-\varepsilon)}{\delta},\qquad\text{i.e.}\qquad W^{(k)}_{\max}=1-\frac{1+\ln(R_0(1-\varepsilon))}{R_0},$$

the classical SIR peak formula, attained when $S=1/R_0$.

**Theorem (surrogate accuracy).** With $\beta,\delta,\varepsilon$ fixed,

$$\frac{W^{(k)}_{\max}}{I^{(k)}_{\max}}=1-\frac\delta\beta\,\frac{\ln k}{k}+O(1/k),\qquad k\to\infty .$$

So $W_{\max}\le I_{\max}$ always, and in this regime (mean infectious period $k/\delta\to\infty$) the weighted peak matches the prevalence peak up to a relative error of order $\ln k/k$.

**Infinite-stage limit.** In contrast to the preceding asymptotic, now fix $\tau>0$ and put $\delta=k/\tau$. For $0<x\le 1$, take $k$ large enough that $i_k=\lfloor kx\rfloor\ge1$. If the incidence $A^{(k)}=-\dot S^{(k)}$ converges uniformly on compact subsets of a time interval $[0,T)$ to a continuous $A$, then $kI^{(k)}_{i_k}(t)\to\tau A(t-\tau x)$ for $\tau x<t<T$: the stage profile becomes a transport of incidence along infection age. With a fixed infectious duration and an incidence peak broad relative to it, this suggests the heuristic approximation $I_{\max}\approx2W_{\max}$. For $R_0>1$ and $0<\eta<1$, a relative error $E=2W_{\max}/I_{\max}-1<\eta$ for all sufficiently small $\varepsilon>0$ requires $R_0<R_0^\#(\eta)$, the root in $(1,\infty)$ of $(1+\ln R_0)/R_0=(1-\eta)/2$.

## Expansion

The equations preserve nonnegativity and $S+I+R=1$, with $S,I_1>0$ at finite times. Differentiating, $\dot V=k\beta SI-\delta\sum_iI_i=k\beta SI-\delta I$, so $dV/dS=-k+\delta/(\beta S)$ and $V=k(1-\varepsilon-S)+\frac\delta\beta\ln\frac S{1-\varepsilon}+k\varepsilon$ along the trajectory. If $S$ stayed above $1/R_0$, then $V$ would stay at least $k\varepsilon$, so $I\ge\varepsilon$ and $S$ would decay at least exponentially, a contradiction. Thus under the peak hypothesis $S$ crosses $1/R_0$, where $\dot V$ changes from positive to negative, giving the formula. The formula for $V$ and $V\ge0$ bound $S$ away from zero. Thus $I=-(\ln S)^{\prime}/\beta$ is integrable, and its bounded derivative implies $I(t)\to0$. Both maxima exist. Since $V\le kI$, $W_{\max}\le I_{\max}$.

For fixed rates, put $M=\sum_i(i-1)I_i+kR$ and $L=\sum_i(i-1)(i-2)I_i+k(k-1)R$. Both start at zero. The stage equations telescope to $M'=\delta I\le\delta$ and $L'=2\delta\sum_i(i-1)I_i\le2\delta M$. Hence $k(k-1)R(t)\le(\delta t)^2$. Up to $t_k=2\ln k/(\beta\varepsilon)$ this gives $R=o(1/k)$, so $I=1-S-R\ge\varepsilon/2$ for large $k$. Thus $S(t_k)\le 1/k$ and $I_{\max}=1-O(1/k)$. Substituting the explicit weighted peak gives the stated ratio.

For the fixed-duration limit, solving the linear stage equations successively gives, for $i=i_k$,

$$kI_i(t)=k\varepsilon e^{-\delta t}\frac{(\delta t)^{i-1}}{(i-1)!}+\tau\int_0^t A^{(k)}(t-s)\,g_i(s)\,ds,\qquad g_i(s)=\delta e^{-\delta s}\frac{(\delta s)^{i-1}}{(i-1)!}\quad(s\ge0).$$

The density $g_i$ has mean $i/\delta\to\tau x$ and variance $i/\delta^2\to0$ by integration by parts. Its mass thus concentrates at $\tau x<t$, giving the integral limit by continuity and uniform convergence. The first term tends to zero: for $0<q<1$ it is bounded by $k\varepsilon q^{1-i}\exp(-(1-q)\delta t)$ by the exponential series. The exponent per stage tends to $-x\ln q-(1-q)t/\tau<0$ for $q$ sufficiently close to $1$.

Since $I_{\max}\le1$, the error is at least $2W_{\max}-1$, strictly greater than $1-2(1+\ln R_0)/R_0$ for small positive $\varepsilon$ by the explicit peak. The function $(1+\ln r)/r$ decreases strictly from $1$ to $0$ for $r>1$, giving the necessary bound and uniqueness of the root.

The factor $2$ is heuristic: a nearly flat profile over the duration window gives roughly equal mass to each stage, and the average of the weights $(k-i+1)/k$ tends to $1/2$. Pointwise profile convergence alone does not identify the maxima.

## Sources

- D. Tverskoi, A. Gothard, G. A. Rempala, "Approximating Peak Prevalence in Multistage SIR Epidemics", *Bulletin of Mathematical Biology* 88(11) (2026), 215, model (SIkR) and Eq. for $V^{(k)}$, Proposition 1, Theorems 1 and 2, Proposition 2, <https://doi.org/10.1007/s11538-026-01785-2> (preprint arXiv:2607.01014).
