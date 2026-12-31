# The output arrival curve

Let a flow with input [cumulative function](cumulative-flows-backlog-and-virtual-delay.md) $R$ and output cumulative function $R^*$ traverse a system, with $R^*(t)\le R(t)$ for every $t$. Assume that the input is constrained by a finite [arrival curve](arrival-curves.md) $\alpha$ ($\alpha(t) < \infty$ for every $t$, so that the deconvolution below is defined) and that the system offers to the flow a [service curve](service-curves.md) $\beta$. Then the output flow is constrained by the arrival curve $\alpha^*(t) = (\alpha \oslash \beta)(t)$ for $t\ge0$, the [min-plus deconvolution](min-plus-algebra/min-plus-convolution-and-deconvolution.md) of $\alpha$ by $\beta$. Its values may be $+\infty$.

## Sources

- J.-Y. Le Boudec and P. Thiran, *Network Calculus: A Theory of Deterministic Queuing Systems for the Internet*, Lecture Notes in Computer Science 2050, Springer, 2001; online version of 2022, <https://leboudec.github.io/netcal/latex/netCalBook.pdf>, whose numbering is used here, Section 1.4.1, Theorem 1.4.3 with its proof.
