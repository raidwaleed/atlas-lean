# Joint spectral radius of a finite matrix family

Let $A_1,\ldots,A_m$ be a nonempty finite family of real $n\times n$ matrices, with $n\ge1$. With $\|\cdot\|$ the operator norm induced by the maximum norm on $\mathbb R^n$ (the maximum absolute row sum), its **joint spectral radius** is

$$
\rho(A_1,\ldots,A_m)=\lim_{k\to\infty}\max_{1\le i_1,\ldots,i_k\le m}\|A_{i_k}\cdots A_{i_1}\|^{1/k}.
$$

The product length $k$ runs through positive integers.

## Remarks

The source's claims beyond the statement above. The value does not depend on the chosen matrix norm (the sentence immediately following equation (4), p. 8). [Convergence and norm independence of the joint spectral radius](convergence-and-norm-independence-of-the-joint-spectral-radius.md) states this for every norm on the space of matrices, together with the existence of the limit.

## Sources

- A. A. Ahmadi and R. M. Jungers, *Lower bounds on complexity of Lyapunov functions for switched linear systems*, Nonlinear Analysis: Hybrid Systems 21 (2016), 118–129, [published article](https://doi.org/10.1016/j.nahs.2016.01.003). Locators refer to the [open version, arXiv:1504.03761v1](https://arxiv.org/pdf/1504.03761v1), §2, Definition 2 and equation (4), p. 8 (there attributed to Rota and Strang).
