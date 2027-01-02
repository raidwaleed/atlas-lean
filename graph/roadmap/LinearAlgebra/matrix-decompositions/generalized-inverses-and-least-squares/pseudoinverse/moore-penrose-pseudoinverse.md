# Pseudoinverse of a linear map

Let $T:V\to W$ be a linear map of real or complex inner product spaces, with $V$ finite-dimensional. For $w\in W$, let $p$ be the orthogonal projection of $w$ onto the range $T(V)$; that is, $p\in T(V)$ and $w-p$ is perpendicular to $T(V)$. The **pseudoinverse** $T^\dagger:W\to V$ sends $w$ to the unique vector in $(\ker T)^\perp$ that $T$ sends to $p$. Equivalently, writing $S:(\ker T)^\perp\to T(V)$ for the restriction of $T$,

$$T^\dagger w=S^{-1}p.$$

This definition allows either space to be zero and does not require $W$ to be finite-dimensional.

## Proof sketch

The range of $T$ is finite-dimensional by the rank–nullity theorem, and $\operatorname{null} T=\ker T$ is finite-dimensional as a
subspace of $V$. Finite-dimensional subspaces are complete, and complete subspaces have orthogonal projections: every
$v \in V$ is $a + u$ with $a \in \operatorname{null} T$ and $u \in (\operatorname{null} T)^\perp$, and every $w \in W$ is
$p + q$ with $p \in \operatorname{range} T$ and $q \in (\operatorname{range} T)^\perp$. Such a decomposition is unique,
because a vector lying in a subspace and in its orthogonal complement is orthogonal to itself, hence $0$. As $Tv = Tu$,
the restriction of $T$ to $(\operatorname{null} T)^\perp$ has the same range as $T$; it is injective, because a vector of
$(\operatorname{null} T)^\perp$ that $T$ maps to $0$ also lies in $\operatorname{null} T$. It is therefore a linear
bijection onto $\operatorname{range} T$, and its inverse is linear. Finally the orthogonal projection satisfies $P_{\operatorname{range} T}\, w = w$ when
$w \in \operatorname{range} T$, and $P_{\operatorname{range} T}\, w = 0$ when $w \in (\operatorname{range} T)^\perp$, which
describes $T^\dagger=S^{-1}P_{\operatorname{range} T}$ on the two summands.

## Sources

- S. Axler, [*Linear Algebra Done Right*, 4th ed.](https://linear.axler.net/LADR4e.pdf), Springer, 2024, §6C, 6.67 (restriction to the orthogonal complement of the kernel), p. 220, and 6.68 (definition of the pseudoinverse), p. 221.
