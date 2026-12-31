# Gundy's decomposition of an $L^1$-bounded martingale

Let $(\mathcal F_n)_{n\ge0}$ be a filtration on a probability space, and let $f=(f_n)_{n\ge0}$ be a real-valued [martingale](../martingales-submartingales-and-supermartingales/martingale.md) with respect to it such that $\|f\|_1:=\sup_{n\ge0}E|f_n|<\infty$. Then for every real $\lambda>0$ there are three real-valued martingales $a=(a_n)_{n\ge0}$, $b=(b_n)_{n\ge0}$ and $d=(d_n)_{n\ge0}$ with respect to the same filtration such that $f_n=a_n+b_n+d_n$ almost surely for every $n\ge0$, and

1. $\sup_{n\ge0}E|a_n|\le2\|f\|_1$ and $\lambda\,P(a_n\ne0\text{ for some }n\ge0)\le2\|f\|_1$;
2. $E\Big(|b_0|+\sum_{n=1}^\infty|b_n-b_{n-1}|\Big)\le2\|f\|_1$;
3. $\sup_{n\ge0}E|d_n|\le\|f\|_1$ and, for every $n\ge0$, $|d_n|\le2\lambda$ almost surely.

## Expansion

Suppose first that $f_n\ge0$ for every $n$. Then $\|f\|_1=E f_0$. Let $T$ be the least $n\ge0$ with $f_n>\lambda$, and $T=\infty$ if there is none. For $k\ge0$ put $y_k=f_k$ on $\{T=k\}$ and $y_k=0$ elsewhere; for $k\ge1$ let $c_k\ge0$ be a version of $E(y_k\mid\mathcal F_{k-1})$. Put $A_n=\sum_{k=1}^nc_k$ for $n\ge0$, so that $A_0=0$. Let $S$ be the least $n\ge0$ with $A_{n+1}>\lambda$, and $S=\infty$ if there is none. Then $S$, $T$ and $R=\min(S,T)$ are stopping times. Take

$$a_n=f_n-f_{\min(n,R)},\qquad b_n=y_0+\sum_{k=1}^{\min(n,R)}(y_k-c_k),\qquad d_n=f_{\min(n,R)}-b_n.$$

These are martingales whose sum is $f_n$. For $j=\min(n,R)$ the variable $d_n$ is $A_j+f_j$ on $\{T>j\}$ and $A_j$ on $\{T=j\}$, and $A_j\le\lambda$, so $0\le d_n\le2\lambda$. The martingale property gives $\sum_{k=0}^\infty E y_k\le E f_0$. This yields the bound for $b$ and, with Markov's inequality, $\lambda P(T<\infty)\le E f_0$ and $\lambda P(S<\infty)\le E f_0$; on $\{R=\infty\}$ every $a_n$ is $0$. Since $E f_{\min(n,R)}=E f_0$ and $E d_n=E d_0\le E f_0$, the bounds for $E|a_n|$ and $E|d_n|$ follow.

In the general case, let $p_n$ be the almost sure limit as $m\to\infty$ of $E(f_m^+\mid\mathcal F_n)$; this sequence is almost surely nondecreasing in $m\ge n$. Define $q_n$ in the same way with $f_m^-$ in place of $f_m^+$. After a change on a null set, $(p_n)$ and $(q_n)$ are finite nonnegative martingales with $f_n=p_n-q_n$ almost surely and $E p_0+E q_0=\|f\|_1$. Decompose each of them at the level $\lambda$ and subtract. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Gundy's article for the decomposition, compare the three conditions and their constants with it and give the place.

## Depends on

- [Martingales, submartingales and supermartingales](../martingales-submartingales-and-supermartingales/martingale.md)

## Proof depends on

- [Convex nondecreasing functions preserve submartingales](../convex-functions-of-martingales/comp-convex-of-monotone-on.md)
- [Stopped submartingales are submartingales](../optional-stopping-theorem/stopped-process.md)
- [Tower property of conditional expectation](../../foundations/conditional-expectation-and-conditioning/conditional-expectation/tower-property/tower-property.md)

## Sources

- R. F. Gundy, "A decomposition for $L^1$-bounded martingales", *Annals of Mathematical Statistics* 39 (1968), 134–138 (not read; unverified).
