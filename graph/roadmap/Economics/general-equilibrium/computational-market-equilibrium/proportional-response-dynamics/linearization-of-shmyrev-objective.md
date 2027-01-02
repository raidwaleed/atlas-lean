# Linearization of Shmyrev's objective

Let a [linear Fisher market](../../fisher-markets/linear-model/linear-fisher-market.md) have buyers $i = 1, \dots, n$ with budgets $B_i > 0$, goods $j = 1, \dots, m$ and utility rates $u_{ij} \ge 0$. Let $\varphi \colon \mathbb{R}^{n \times m} \to \mathbb{R}$ be [Shmyrev's objective](shmyrev-objective.md). For $a, b \in \mathbb{R}^{n \times m}$, the *linearization* of $\varphi$ at $b$, evaluated at $a$, is

$$\ell_\varphi(a; b) = \varphi(b) + D\varphi(b)(a - b),$$

where the linear map $D\varphi(b) \colon \mathbb{R}^{n \times m} \to \mathbb{R}$ is the derivative of $\varphi$ at $b$ if $\varphi$ is differentiable at $b$, and the zero map if it is not. If $\varphi$ is differentiable at $b$, then

$$\ell_\varphi(a; b) = \varphi(b) + \langle \nabla \varphi(b), a - b \rangle = \varphi(b) + \sum_{i,j} \frac{\partial \varphi}{\partial b_{ij}}(b)\, (a_{ij} - b_{ij}).$$

See [Gradient of Shmyrev's objective at positive prices](gradient-of-shmyrev-objective.md) for the partial derivatives.

## Sources

- B. Birnbaum, N. R. Devanur and L. Xiao, "Distributed algorithms via gradient descent for Fisher markets", in *Proceedings of the 12th ACM Conference on Electronic Commerce (EC '11)* (San Jose, June 5–9, 2011), <https://doi.org/10.1145/1993574.1993594>: Section 2 (the generalized gradient method (7), condition (8)).
