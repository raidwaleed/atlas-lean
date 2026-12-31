# Cauchy's criterion for infinite products of complex numbers

Let $(u_n)_{n\ge1}$ be a sequence of complex numbers. The following two conditions are equivalent.

1. There is an integer $K\ge0$ such that the products $\prod_{n=K+1}^{N}u_n$ tend to a nonzero complex number as $N\to\infty$.
2. For every $\varepsilon>0$ there is an integer $M_0\ge0$ such that $\bigl|\prod_{n=M+1}^{N}u_n-1\bigr|<\varepsilon$ for all integers $N>M\ge M_0$.

If $u_n\ne0$ for every $n\ge1$, then condition 1 holds exactly when the products $\prod_{n=1}^{N}u_n$ tend to a nonzero complex number as $N\to\infty$.

## Remarks

Convergence of the products to $0$ does not imply condition 2. For $u_n=\frac12$ the products $\prod_{n=1}^{N}u_n=2^{-N}$ tend to $0$, but for $N=M+1$ the modulus in condition 2 is $\frac12$.

## Expansion

*Condition 1 implies condition 2.* Let $K$ be as in condition 1. For $N\ge K$ put $Q_N=\prod_{n=K+1}^{N}u_n$, with $Q_K=1$ for the empty product, and let $Q\ne0$ be the limit of $Q_N$. No $Q_M$ is zero: if $Q_M=0$, then $Q_N=0$ for all $N\ge M$, and the limit would be $0$. Let $\varepsilon>0$. Since $Q_N\to Q$, there is $M_0\ge K$ such that $|Q_M|>|Q|/2$ and $|Q_N-Q_M|<\varepsilon|Q|/2$ for all $N>M\ge M_0$. For these $M$ and $N$,

$$
\left|\prod_{n=M+1}^{N}u_n-1\right|=\left|\frac{Q_N}{Q_M}-1\right|=\frac{|Q_N-Q_M|}{|Q_M|}<\varepsilon.
$$

*Condition 2 implies condition 1.* Let $K$ be an integer $M_0$ that condition 2 gives for $\varepsilon=\frac12$, and define $Q_N$ for $N\ge K$ as before. Then $|Q_N-1|<\frac12$, and so $\frac12<|Q_N|<\frac32$, for all $N\ge K$; for $N=K$ this holds because $Q_K=1$. Now let $\varepsilon>0$ be arbitrary, and let $M_0$ be as in condition 2 for this $\varepsilon$. For all $N>M\ge\max(K,M_0)$,

$$
|Q_N-Q_M|=|Q_M|\left|\prod_{n=M+1}^{N}u_n-1\right|<\tfrac32\,\varepsilon.
$$

So $(Q_N)_{N\ge K}$ is a Cauchy sequence. As $\mathbb C$ is complete, it has a limit $Q$, and $|Q|\ge\frac12$.

*Nonzero factors.* Suppose that $u_n\ne0$ for every $n$. If condition 1 holds with $K$, then $\prod_{n=1}^{N}u_n=\bigl(\prod_{n=1}^{K}u_n\bigr)Q_N$ for $N\ge K$, and the first factor is not zero, so these products tend to a nonzero number. Conversely, if they tend to a nonzero number, condition 1 holds with $K=0$.

This proof is not part of the statement.

- Source-check: look in Knopp's book for Cauchy's criterion for infinite products, compare the statement with it and give the place.

## Depends on

- [Modulus of a complex number](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/the-principal-logarithm-of-a-product/modulus-in-cartesian-coordinates.md)

## Proof depends on

- [Completeness of the complex scalars](../../banach-spaces/normed-spaces/two-norms-on-continuous-functions/uniform-cauchy-limits-in-the-maximum-norm/complex-completeness.md): for the Cauchy sequence $(Q_N)$.

## Sources

- K. Knopp, *Theory and Application of Infinite Series*, 2nd English ed., Blackie & Son, 1951 (not read; unverified).
