# Finite Kirszbraun minimax lemma

Let $H$ be a real Hilbert space, let $m\ge1$, and let $x_1,\dots,x_m$ and $y_1,\dots,y_m$ be points of $H$, not necessarily distinct, with

$$
\|y_i-y_j\|\le\|x_i-x_j\|\qquad\text{for all }i,j .
$$

Let $K$ be the convex hull of $\{y_1,\dots,y_m\}$. For $a\in H$ define $\varphi_a:H\to\mathbb R$ by

$$
\varphi_a(z)=\max_{1\le i\le m}\bigl(\|z-y_i\|^2-\|a-x_i\|^2\bigr).
$$

Then $K$ is compact and, for every $a\in H$:

1. $\varphi_a$ is continuous and convex on $H$;
2. there is a point $z\in K$ at which $\varphi_a$ attains its minimum over $K$, with $\varphi_a(z)\le0$ and $\|z-y_i\|\le\|x_i-a\|$ for every $i$.

See [Kirszbraun extension theorem](kirszbraun-general.md) and [Kirszbraun extension theorem for Hilbert spaces](kirszbraun.md) for the extension of Lipschitz maps to the whole space.

## Remarks

The point $z$ lies in all the closed balls with centre $y_i$ and radius $\|x_i-a\|$, so these balls have a common point. Hence a map that sends each $x_i$ to $y_i$, and is nonexpansive on $\{x_1,\dots,x_m\}$ by hypothesis, stays nonexpansive when it is extended by $a\mapsto z$. This is not part of the formal statement.

## Proof sketch

The hull $K$ is the image of a compact simplex under a continuous map, and $\varphi_a$ is a maximum of finitely many continuous convex functions, so $\varphi_a$ attains a minimum over $K$ at some $z$. The projection of $H$ onto $K$ does not increase the distance to any $y_i$, so $z$ also minimizes $\varphi_a$ over $H$. By convex optimality, $z=\sum_i\lambda_iy_i$ with $\lambda_i\ge0$, $\sum_i\lambda_i=1$, and $\lambda_i=0$ unless $\|z-y_i\|^2-\|a-x_i\|^2=\varphi_a(z)$. Expanding the squares gives

$$
\sum_i\lambda_i\|z-y_i\|^2=\tfrac12\sum_{i,j}\lambda_i\lambda_j\|y_i-y_j\|^2\le\tfrac12\sum_{i,j}\lambda_i\lambda_j\|x_i-x_j\|^2\le\sum_i\lambda_i\|a-x_i\|^2 ,
$$

and the difference of the two outer sums is $\varphi_a(z)$. So $\varphi_a(z)\le0$, which is the bound $\|z-y_i\|\le\|x_i-a\|$ for every $i$.

## Sources

- M. D. Kirszbraun, "Über die zusammenziehende und Lipschitzsche Transformationen," *Fundamenta Mathematicae* 22:77–108, 1934, [doi:10.4064/fm-22-1-77-108](https://doi.org/10.4064/fm-22-1-77-108).
