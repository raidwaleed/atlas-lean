# Real fixed points of the M/G/1 busy-period transform equation

Let $B$ be a real random variable on a probability space with $B\ge 0$ almost surely and finite mean $m=E[B]>0$, and let $\widetilde B(u)=E[e^{-uB}]$ for $u\ge 0$. Suppose $\lambda>0$ and $\rho=\lambda m<1$. For each real $s>0$, there is exactly one $x\in[0,1]$ satisfying

$$
x=\widetilde B(s+\lambda-\lambda x).
$$

## Sources

- J. Abate and W. Whitt, [“Solving probability transform functional equations for numerical inversion”](https://www.columbia.edu/~ww2040/solve.pdf), *Operations Research Letters* (1992), §1, equations (1.3)–(1.6) and the uniqueness statement following (1.6). They use one mean service time as the time unit: their service time is $B/m$, arrival rate is $\rho=\lambda m$, and transform argument is $ms$.

## Related topics

- [Kendall–Takács equation for the busy-period transform](kendall-takacs-equation.md)
