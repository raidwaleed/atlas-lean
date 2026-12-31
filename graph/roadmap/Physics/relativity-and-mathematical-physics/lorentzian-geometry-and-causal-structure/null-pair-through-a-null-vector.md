# A null pair through a null vector

Let $g$ be a [Lorentzian metric](lorentzian-metric.md) on $M$, let $x\in M$ and $V=T_xM$, of finite dimension $n$, and let $k\in V$ be [null](is-null.md): $k\ne0$ and $g(k,k)=0$. Then $n\ge2$ and there is $\ell\in V$ with

$$
g(\ell,\ell)=0,\qquad g(k,\ell)=-1 .
$$

For any such $\ell$, put $P=\operatorname{span}(k,\ell)$ and $W=P^\perp=\{w\in V:g(k,w)=g(\ell,w)=0\}$. Then $\dim P=2$, $V=P\oplus W$, $\dim W=n-2$, $g$ is positive definite on $W$, and $k^\perp=\mathbb Rk\oplus W$.

## Depends on

- [Lorentzian metric](lorentzian-metric.md): the signature $(-,+,\ldots,+)$: some $v$ has $g(v,v)<0$ and every nonzero $w$ with $g(v,w)=0$ has $g(w,w)>0$.
- [Is Null](is-null.md): null vectors.

## Proof depends on

- [A Lorentzian metric is nondegenerate](nondegenerate.md): some $w$ has $g(k,w)\ne0$; after scaling, $g(k,w)=-1$, and $\ell=w+\tfrac12g(w,w)k$ is null with $g(k,\ell)=-1$.
- The projection $x\mapsto x+g(x,\ell)k+g(x,k)\ell$ maps $V$ into $W$, so $V=P+W$, and $P\cap W=0$ since $ak+b\ell\perp k,\ell$ gives $b=a=0$; $k,\ell$ are independent as $g(k,k)=0\ne g(k,\ell)$ (plain text).
- Positivity: $t=k+\ell$ has $g(t,t)=-2$ and $t\perp W$. For a nonzero $w\in W$, $t$ and $w$ are independent: $t\ne0$, and $w=ct$ would put $w$ in $P\cap W=0$. If $g(w,w)\le0$, then $g(at+bw,at+bw)=-2a^2+b^2g(w,w)\le0$ on the plane $U$ they span (plain text).
- [Cardinal ranks of the image and kernel](../../../LinearAlgebra/bases-and-dimension/rank-nullity-theorem/cardinal-ranks-of-the-image-and-kernel.md): $v^\perp$ is the kernel of the nonzero functional $g(v,\cdot)$ (nonzero as $g(v,v)<0$), so it has dimension $n-1$ (Mathlib, `LinearMap.finrank_range_add_finrank_ker`); hence the plane $U$ meets $v^\perp$ in a nonzero vector (Mathlib, `Submodule.finrank_sup_add_finrank_inf_eq`), where $g>0$, a contradiction.
- If $n=1$, every nonzero vector is a multiple of $v$ and has $g<0$, so no null vector exists; and $x\in k^\perp$ gives $x+g(x,\ell)k\in W$, so $k^\perp=\mathbb Rk\oplus W$ (plain text).

## Expansion

- Formalize the statement, derived here.

## Sources

- Derived here.
