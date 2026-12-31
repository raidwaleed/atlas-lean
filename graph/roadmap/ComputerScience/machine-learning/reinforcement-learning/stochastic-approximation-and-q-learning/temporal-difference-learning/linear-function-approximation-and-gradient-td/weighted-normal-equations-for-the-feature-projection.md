# Weighted normal equations for the projection onto the feature space

Let $S$ be a finite nonempty set, let $\pi$ be a probability vector on $S$ with $\pi_i>0$ for all $i$, and put $D=\operatorname{diag}(\pi)$. Let $\Phi$ be a real matrix with rows indexed by $S$ and $d\ge0$ linearly independent columns.

1. The Gram matrix $G=\Phi^\top D\Phi$ is invertible, so $\Pi=\Phi G^{-1}\Phi^\top D$ is defined.
2. For every $J\in\mathbb R^S$ the vector $\Pi J$ lies in the range of $\Phi$, and the residual is orthogonal to every feature column: $\Phi^\top D\,(J-\Pi J)=0$. So $\Pi$ is the $D$-orthogonal projection onto the range of $\Phi$.
3. For every $J\in\mathbb R^S$ and every $r\in\mathbb R^d$

$$
\Phi^\top D\,(J-\Phi r)=0\quad\Longleftrightarrow\quad\Phi r=\Pi J .
$$

For $d=0$ all three are immediate: $G$ is the empty matrix, $\Pi=0$, and both sides of 3 hold.

## Depends on

None.

## Proof depends on

None.

## Expansion

The statement and its proof are derived here; no further steps need pages.

## Sources

- Derived here with the [on-policy prediction conventions](README.md#on-policy-prediction).
