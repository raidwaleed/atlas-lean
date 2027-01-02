# Contactomorphisms in terms of contact forms

Let $M_1$ and $M_2$ be smooth manifolds, possibly with boundary or corners, let $\alpha_1$ be a [smooth one-form](../../../weinstein-conjecture/one-form.md) on $M_1$ that vanishes at no point and $\alpha_2$ a smooth one-form on $M_2$, for instance two [contact forms](../contact-form.md), and let $\varphi : M_1 \to M_2$ be a diffeomorphism.

1. The differential of $\varphi$ maps $\ker \alpha_1$ onto $\ker \alpha_2$, that is, $d\varphi_x(\ker (\alpha_1)_x) = \ker (\alpha_2)_{\varphi(x)}$ for every $x \in M_1$, if and only if $\varphi^*\alpha_2 = f\alpha_1$ for a smooth nowhere-vanishing function $f : M_1 \to \mathbb R \setminus \{0\}$.
2. Suppose that $\varphi^*\alpha_2 = f\alpha_1$ for a function $f : M_1 \to \mathbb R$. Then $\varphi$ preserves the co-orientations given by $\alpha_1$ and $\alpha_2$, that is, $(\alpha_2)_{\varphi(x)}(d\varphi_x v) > 0$ holds exactly when $(\alpha_1)_x(v) > 0$ does, for all $x \in M_1$ and $v \in T_xM_1$, if and only if $f$ is positive everywhere.

For contact forms, item 1 says when $\varphi$ is a [contactomorphism](../contactomorphism.md) from $(M_1, \ker \alpha_1)$ to $(M_2, \ker \alpha_2)$.

## Proof sketch

For every $x$, $(\varphi^*\alpha_2)_x$ is the covector $v \mapsto (\alpha_2)_{\varphi(x)}(d\varphi_x v)$, and $d\varphi_x$ is an isomorphism. So $d\varphi_x$ maps $\ker (\alpha_1)_x$ onto $\ker (\alpha_2)_{\varphi(x)}$ exactly when $(\varphi^*\alpha_2)_x$ and $(\alpha_1)_x$ have the same kernel. As $(\alpha_1)_x \neq 0$, this holds exactly when $(\varphi^*\alpha_2)_x = f(x)\,(\alpha_1)_x$ for a number $f(x) \neq 0$. Near a given point there is a smooth vector field $X$ with $\alpha_1(X) \neq 0$, and there $f = (\varphi^*\alpha_2)(X)/\alpha_1(X)$ is smooth.

For item 2, $(\alpha_2)_{\varphi(x)}(d\varphi_x v) = f(x)\,(\alpha_1)_x(v)$. If $f(x) > 0$, both sides of the equivalence agree at $x$. If $f(x) \le 0$, choose $v$ with $(\alpha_1)_x(v) > 0$; then $(\alpha_2)_{\varphi(x)}(d\varphi_x v) \le 0$.

## Sources

- H. Geiges, *An Introduction to Contact Topology*, Cambridge Studies in Advanced Mathematics 109, Cambridge University Press, 2008, [doi:10.1017/CBO9780511611438](https://doi.org/10.1017/CBO9780511611438), Chapter 1, §1.1 (Contact structures, contact forms, and contactomorphisms).
- D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford University Press, 2017, [doi:10.1093/oso/9780198794899.001.0001](https://doi.org/10.1093/oso/9780198794899.001.0001), §3.5 (Contact manifolds).

The sources are cited for item 1, for contact forms, and for the case $f > 0$ of item 2; the rest is proved in the sketch above.
