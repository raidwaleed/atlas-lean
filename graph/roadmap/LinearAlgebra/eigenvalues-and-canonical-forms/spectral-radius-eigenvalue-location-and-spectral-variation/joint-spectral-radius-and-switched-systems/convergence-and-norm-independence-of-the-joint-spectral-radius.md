# Convergence and norm independence of the joint spectral radius

Let $A_1,\ldots,A_m$ be a nonempty finite family of real $n\times n$ matrices, with $n\ge1$, and let $\rho(A_1,\ldots,A_m)$ be its [joint spectral radius](joint-spectral-radius-of-a-finite-matrix-family.md), defined with the operator norm induced by the maximum norm on $\mathbb R^n$. Let $p$ be any norm on the real vector space of $n\times n$ matrices: $p(M+N)\le p(M)+p(N)$ and $p(cM)=|c|\,p(M)$ for all matrices $M,N$ and real $c$, and $p(M)=0$ only for $M=0$. Then

$$
\lim_{k\to\infty}\max_{1\le i_1,\ldots,i_k\le m}p(A_{i_k}\cdots A_{i_1})^{1/k}=\rho(A_1,\ldots,A_m),
$$

the limit being taken over positive integers $k$ and existing in $\mathbb R$. In particular every such norm gives the same limit, and the limit defining $\rho$ exists. The norm $p$ need not satisfy $p(MN)\le p(M)\,p(N)$.

## Sources

- A. A. Ahmadi and R. M. Jungers, *Lower bounds on complexity of Lyapunov functions for switched linear systems*, Nonlinear Analysis: Hybrid Systems 21 (2016), 118–129, [published article](https://doi.org/10.1016/j.nahs.2016.01.003). Locators refer to the [open version, arXiv:1504.03761v1](https://arxiv.org/pdf/1504.03761v1), §2, Definition 2, the sentence immediately following equation (4), p. 8 (there attributed to Rota and Strang).
