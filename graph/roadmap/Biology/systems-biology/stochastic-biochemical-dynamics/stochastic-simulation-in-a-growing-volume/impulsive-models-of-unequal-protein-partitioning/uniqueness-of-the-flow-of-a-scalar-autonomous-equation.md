# Uniqueness of the flow of a scalar autonomous equation with a Lipschitz vector field

Let $U\subseteq\mathbb R$, and let $g:\mathbb R\to\mathbb R$ be Lipschitz continuous on $U$. Let $\varphi$ and $\psi$ be flows of $x'=g(x)$ on $U$: for every $x\in U$, $\varphi_0(x)=\psi_0(x)=x$, and for every real $t$ the values $\varphi_t(x)$ and $\psi_t(x)$ lie in $U$, with $\frac{d}{dt}\varphi_t(x)=g(\varphi_t(x))$ and $\frac{d}{dt}\psi_t(x)=g(\psi_t(x))$. Then $\varphi_t(x)=\psi_t(x)$ for every $x\in U$ and every real $t$.

See [Global flow of a scalar autonomous equation with a Lipschitz vector field on an admissible domain](flow-of-a-scalar-autonomous-equation-on-an-admissible-domain.md) for the existence of a flow.

## Proof sketch

For fixed $x\in U$ both $t\mapsto\varphi_t(x)$ and $t\mapsto\psi_t(x)$ solve $y'=g(y)$ with $y(0)=x$ and stay in $U$. With a Lipschitz constant $C$ of $g$ on $U$, the Gronwall inequality gives $|\varphi_t(x)-\psi_t(x)|\le e^{C|t|}\,|\varphi_0(x)-\psi_0(x)|=0$.

## Sources

- Simon Girel and Fabien Crauste, "Existence and stability of periodic solutions of an impulsive differential equation and application to CD8 T-cell differentiation", arXiv:1803.01674 (2018), Section 2 (Proposition 1, for the solutions of the impulsive equation), <https://doi.org/10.48550/arXiv.1803.01674>. Published version: Journal of Mathematical Biology, Springer Verlag (Germany), 2018, pp.1-32.
