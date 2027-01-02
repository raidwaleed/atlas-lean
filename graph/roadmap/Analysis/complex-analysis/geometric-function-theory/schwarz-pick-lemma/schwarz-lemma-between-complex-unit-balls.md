# Schwarz lemma for holomorphic maps between complex unit balls, with the equality case

Let $m,n\ge1$ be integers. For an integer $k\ge1$ let $B_k=\{z\in\mathbb C^k:\|z\|<1\}$, where $\|z\|$ is the Euclidean norm, given by $\|z\|^2=\sum_j|z_j|^2$. Let $f:B_n\to B_m$ be holomorphic with $f(0)=0$. Then

$$\|f(z)\|\le\|z\|\qquad\text{for every }z\in B_n.$$

If $\|f(z_0)\|=\|z_0\|$ for some $z_0\in B_n$ with $z_0\ne0$, put $u=z_0/\|z_0\|$ and $v=f(z_0)/\|z_0\|$, which are unit vectors. Then

$$f(\lambda u)=\lambda v\qquad\text{for every }\lambda\in\mathbb C\text{ with }|\lambda|<1.$$

So equality at $z_0$ gives equality at every point of $B_n$ on the complex line through $0$ and $z_0$.

## Remarks

Equality on one complex line does not make $f$ linear: for $m=n=2$ the map $f(z_1,z_2)=(z_1,z_2^2)$ has equality at the points with $z_2=0$. For $m=n=1$ the statement is the [Schwarz lemma](schwarz-lemma.md) in the disc, with its [equality case](equality-in-schwarz-lemma.md) at a nonzero point. This is not part of the statement.

## Expansion

Let $\langle x,y\rangle=\sum_jx_j\overline{y_j}$, which is linear in $x$.

*Inequality.* Let $z\in B_n$. If $f(z)=0$, there is nothing to prove. Otherwise $z\ne0$, because $f(0)=0$. Put $u=z/\|z\|$, $w=f(z)/\|f(z)\|$ and

$$h(\lambda)=\langle f(\lambda u),w\rangle\qquad(|\lambda|<1).$$

The function $h$ is holomorphic on the unit disc, $h(0)=0$, and $|h(\lambda)|\le\|f(\lambda u)\|<1$ by the Cauchy–Schwarz inequality. By the Schwarz lemma in the disc, $\|f(z)\|=h(\|z\|)\le\|z\|$.

*Equality.* Take $z=z_0$ in this construction; $f(z_0)\ne0$ because $\|f(z_0)\|=\|z_0\|>0$. Now $h(\|z_0\|)=\|z_0\|$, so the equality case of the Schwarz lemma in the disc gives a constant $c$ with $h(\lambda)=c\lambda$ for $|\lambda|<1$, and $\lambda=\|z_0\|$ gives $c=1$. Hence $\langle f(\lambda u),w\rangle=\lambda$, and with the inequality already proved,

$$\|f(\lambda u)-\lambda w\|^2=\|f(\lambda u)\|^2-2\operatorname{Re}\bigl(\overline\lambda\,\langle f(\lambda u),w\rangle\bigr)+|\lambda|^2=\|f(\lambda u)\|^2-|\lambda|^2\le0 .$$

So $f(\lambda u)=\lambda w$, and $w=f(z_0)/\|f(z_0)\|=f(z_0)/\|z_0\|=v$. This is the proof, and it is not part of the statement.

- Source-check: look in Rudin's book for the Schwarz lemma for holomorphic maps between balls, compare the statement with it and give the place.

## Depends on

- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): holomorphic means complex differentiable at every point of $B_n$.

## Proof depends on

- [Schwarz lemma: a holomorphic map f of the unit disc into itself with f(0) = 0 satisfies |f(z)| ≤ |z| for every z in the disc](schwarz-lemma.md)
- [Rigidity in the Schwarz lemma](equality-in-schwarz-lemma.md)
- [Cauchy–Schwarz inequality in an inner product space](../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)
- [Fréchet derivative of a composition](../../../calculus-in-normed-spaces/frechet-derivatives/fr-chet-differentiability/composition.md)

## Sources

- W. Rudin, *Function Theory in the Unit Ball of $\mathbb C^n$*, Grundlehren der mathematischen Wissenschaften 241, Springer, 1980 (not read; unverified).
