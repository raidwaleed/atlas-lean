# Complex Hessian of a defining function under a biholomorphic change

Let $V,V'\subseteq\mathbb C^n$ be open sets, let $f:V\to V'$ be holomorphic, and let $r:V'\to\mathbb R$ be of class $C^2$. For a real function $u$ of class $C^2$ near a point $w$, write

$$H_u(w)=\bigl(u_{\bar z_j z_k}(w)\bigr)_{jk},\qquad u_{\bar z_j z_k}=\frac{\partial^2u}{\partial\bar z_j\,\partial z_k},$$

for its complex Hessian with the barred derivative in the row. It is the transpose of the matrix on the page [Complex Hessian](../complex-hessian.md), whose entries are $u_{z_j\bar z_k}$. Let $z\in V$ and let $D=Df(z)$ be the matrix of the complex derivative of $f$ at $z$, with entries $D_{lj}=\partial f_l/\partial z_j(z)$. Then

$$H_{r\circ f}(z)=D^* H_r(f(z))D,$$

where $D^*$ denotes the conjugate transpose of $D$. In particular, this holds if $f$ is a holomorphic bijection with holomorphic inverse between domains and $r$ is smooth with nonvanishing differential.

## Remarks

The formula concerns the mixed derivatives, not the pure holomorphic second derivatives of $r\circ f$. This is not part of the formal statement.

## Proof sketch

Holomorphic functions are smooth, so $r\circ f$ is of class $C^2$. The barred derivatives of each coordinate $f_l$ [are zero](../../wirtinger-derivatives-and-the-cauchy-green-trans/bar-deriv-along-eq-zero-of-differentiabl.md), so by the [chain rule](../../../../real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix-comp.md) in the real coordinates

$$\partial_{z_k}(r\circ f)=\sum_l (r_{z_l}\circ f)\,\partial_{z_k}f_l.$$

Now apply $\partial_{\bar z_j}$ and the [product rule](../../wirtinger-derivatives-and-the-cauchy-green-trans/bar-deriv-along-fun-mul.md). The functions $\partial_{z_k}f_l$ are holomorphic, so their barred derivatives are zero. By the chain rule $\partial_{\bar z_j}(r_{z_l}\circ f)=\sum_m(r_{\bar z_m z_l}\circ f)\,\overline{\partial_{z_j}f_m}$. At $z$ this gives $\sum_{m,l}\overline{D_{mj}}\,r_{\bar z_m z_l}(f(z))\,D_{lk}$, the $(j,k)$ entry of $D^*H_r(f(z))D$.

The proof uses [Holomorphic functions of several variables are smooth](../../regularity-of-holomorphic-functions-of-several-v/cont-diff-on-infty-of-differentiable-on.md).

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf), v4.5 (December 9, 2026), §2.3, pp. 70–72, setup at the foot of p. 70, mixed-derivative calculation on p. 71 and matrix identity at the top of p. 72. See also Definition 1.4.1, p. 32, for biholomorphy.
