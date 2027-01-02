# Local denominators on invariant lines over the minus-two order

Fix $u\in\mathbb C$ with $u^2=-2$ and $R=\mathbb Z[u]$. Let $D\le\mathrm{GL}_2(R)$ be finite, $H\triangleleft D$ nontrivial and $F\in D$. On $V=\mathbb C^2$ put $U=V^H$. Then

$$\det(1-XF\mid U)=1-cX,\qquad c\in\{0,1,-1\}.$$

The coefficient $c$ depends only on the coset $FH$. It vanishes exactly when $U=0$. If $U$ is a line, then $H$ has order two and its nonidentity element has determinant $-1$.

## Depends on

- [The norm on the order](../../../../NumberTheory/algebraic-number-theory/quadratic-fields/ideals-and-orders-in-quadratic-fields/the-ring-2/norm-nonneg.md)
- [Artin local datum](../../../../NumberTheory/zeta-l-functions/dirichlet-l-functions/artin-l-functions/artin-local-datum.md)
- [Artin local denominator](../../../../NumberTheory/zeta-l-functions/dirichlet-l-functions/artin-l-functions/artin-local-denominator.md), with an indeterminate in place of the analytic parameter.
- [Normal subgroup](../../../../GroupTheory/group-basics/normal-subgroup.md)
- [Trace of a square matrix](../../../../LinearAlgebra/linear-maps-and-duality/trace-of-a-linear-map/trace.md)
- [Leibniz formula for the determinant](../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/leibniz-formula/det-apply.md)

## Proof depends on

- [Every unit of the order is a sign](../../../../NumberTheory/algebraic-number-theory/quadratic-fields/ideals-and-orders-in-quadratic-fields/the-ring-2/unit-val-complete.md)
- [Trace in either order](../../../../LinearAlgebra/linear-maps-and-duality/trace-of-a-linear-map/trace-mul-comm.md), for invariance under change of basis.
- [Lagrange’s theorem](../../../../GroupTheory/group-basics/lagrange-theorem.md)
- [Order of a group element](../../../../GroupTheory/orders-and-spectra/element-orders/order-of-an-element.md)

## Expansion

A nonidentity element cannot fix the plane. In a basis starting on the fixed line, a determinant-one element of $H$ is upper unitriangular, hence trivial by finite order. For the resulting involution $h$, $1+h$ acts by two on the line and by zero on the other eigenspace. Thus $2c=\operatorname{tr} F+\operatorname{tr}(Fh)$ lies in $R$. Use $|c|=1$ to solve the norm equation for $2c$.

## Sources

- The statement and argument are derived here.
