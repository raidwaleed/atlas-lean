# Cyclic, negative cyclic and periodic cyclic complexes of a mixed complex

Let $k$ be a commutative ring. In this folder a *mixed complex* $(C,b,B)$ consists of $k$-modules $C_n$, $n\in\mathbb Z$, and $k$-linear maps $b:C_n\to C_{n-1}$ and $B:C_n\to C_{n+1}$ with

$$
b^2=0,\qquad B^2=0,\qquad bB+Bb=0 .
$$

A [mixed complex graded over $\mathbb N$](../mixed-complexes/mixed-complex.md) becomes one of this kind with $C_n=0$ for $n<0$. A morphism is a family of $k$-linear maps $C_n\to C'_n$ that commutes with $b$ and $B$. The homology of $(C,b)$ is written $HH_n(C)$.

Let $CP_n(C)$ be the module of all families $x=(x_p)_{p\in\mathbb Z}$ with $x_p\in C_{n+2p}$ for which there is a $q$ with $x_p=0$ for all $p<q$. We write $x=\sum_px_pu^p$, where $u$ is a symbol of degree $-2$. With

$$
d=b+uB,\qquad (dx)_p=bx_p+Bx_{p-1},
$$

these modules form a complex $CP(C)$, the *periodic cyclic complex*. Multiplication by $u$, $(ux)_p=x_{p-1}$, is an isomorphism $CP_n(C)\to CP_{n-2}(C)$ that commutes with $d$.

- The *negative cyclic complex* $CC^-(C)\subseteq CP(C)$ is the subcomplex of the $x$ with $x_p=0$ for $p<0$. So $CC^-_n(C)=\prod_{p\ge0}C_{n+2p}u^p$.
- The *cyclic complex* is the quotient $CC(C)=CP(C)/u\,CC^-(C)$. So $CC_n(C)=\bigoplus_{p\ge0}C_{n-2p}u^{-p}$, with $d(xu^{-p})=(bx)u^{-p}+(Bx)u^{-p+1}$ for $p\ge1$ and $d(xu^0)=(bx)u^0$.

Their homology groups are the *periodic cyclic homology* $HP_n(C)$, the *negative cyclic homology* $HC^-_n(C)$ and the *cyclic homology* $HC_n(C)$. All three are functors of the mixed complex.

## Depends on

- [Mixed complexes over $\mathbb N$](../mixed-complexes/mixed-complex.md) and [their morphisms](../mixed-complexes/hom.md)

## Proof depends on

None; that $d^2=0$ and that $CC^-(C)$ and $u\,CC^-(C)$ are subcomplexes follows from the three equations.

## Expansion

First compare the definition with the cited chapters: the degree of $u$, the place of the product and of the direct sum, and the case of a mixed complex that is not bounded below.

## Sources

- Jean-Louis Loday, *Cyclic Homology*, second edition, Springer, 1998, [Variations on Cyclic Homology](https://doi.org/10.1007/978-3-662-11389-9_5), for negative and periodic cyclic homology (not read; unverified).
- Charles A. Weibel, *An Introduction to Homological Algebra*, Cambridge University Press, 1994, [book](https://doi.org/10.1017/CBO9781139644136), “Hochschild and Cyclic Homology” (not read; unverified).
