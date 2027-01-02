# Vitali's convergence theorem for locally bounded sequences of holomorphic functions of several variables

Let $n\ge1$, let $U\subseteq\mathbb C^n$ be open, and let $f_1,f_2,\ldots:U\to\mathbb C$ be holomorphic functions. Suppose that the sequence is locally bounded: every $p\in U$ has a neighbourhood $V\subseteq U$ and a finite $M$ with $|f_k(z)|\le M$ for all $k\ge1$ and all $z\in V$. Let $A\subseteq U$ be a set of uniqueness for $U$, that is, every holomorphic function $U\to\mathbb C$ that vanishes at every point of $A$ vanishes at every point of $U$.

If the sequence $(f_k(a))_{k\ge1}$ converges in $\mathbb C$ for every $a\in A$, then there is a holomorphic function $f:U\to\mathbb C$ such that $f_k\to f$ uniformly on every compact subset of $U$.

## Remarks

If $U$ is connected, every nonempty open subset $A$ of $U$ is a set of uniqueness for $U$, by the [identity theorem](../../../../Geometry/differential-geometry/differentiable-manifolds/complex-geometry/identity-and-open-mapping-theorems-for-holomorph/eq-of-eq-on-of-is-open.md). This is not part of the statement.

In [Vitali's convergence theorem](../../cauchy-theory/normal-families/vitali.md) for one variable the open set $U$ is connected and the functions converge on a set with an accumulation point in $U$. For $n\ge2$ an accumulation point is not enough: the functions $f_k(z)=(-1)^kz_1$ on $\mathbb C^n$ are locally bounded and converge at every point with $z_1=0$, but at no other point. This is not part of the statement.

## Expansion

*Subsequences.* Every subsequence of $(f_k)$ has a further subsequence that converges, uniformly on every compact subset of $U$, to a holomorphic function on $U$. To see this, consider the open balls $B\subseteq U$ whose centre has rational real and imaginary parts, whose radius is rational and on which all $|f_k|$ have one finite bound. There are at most countably many of them, and by local boundedness they cover $U$. Montel's theorem for uniformly bounded sequences applies on each of these balls. Use it on one ball after the other, each time for the subsequence found before, and take the diagonal sequence. It converges uniformly on the compact subsets of each of the balls, to a holomorphic function there. On intersections of balls the limits agree, because they are pointwise limits of the same sequence, so together they define a holomorphic function on $U$. Every point of $U$ has a neighbourhood on which the convergence is uniform, and finitely many such neighbourhoods cover a given compact subset of $U$.

*One limit.* Let $g$ and $h$ be holomorphic functions on $U$ that are limits, in this sense, of two subsequences of $(f_k)$. For $a\in A$ the whole sequence $(f_k(a))$ converges, so $g(a)=h(a)$. Thus $g-h$ vanishes on $A$, hence on $U$. So there is exactly one such limit; call it $f$.

*The whole sequence.* Suppose that $(f_k)$ does not converge to $f$ uniformly on some compact set $K\subseteq U$. Then $K$ is nonempty, and there are an $\varepsilon>0$ and a subsequence of $(f_k)$ with $\sup_K|f_{k_j}-f|\ge\varepsilon$ for every $j$. By the first two steps a further subsequence converges to $f$ uniformly on $K$, a contradiction. This is the proof, and it is not part of the statement.

- Source-check: look in Narasimhan's book for Vitali's theorem in several variables, compare the statement with it and give the place.

## Depends on

- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): holomorphic on $U$ means complex differentiable at every point of $U$.
- [Compact subset](../../../../Topology/compactness/compact-subsets/compact-subset.md)

## Proof depends on

- [Montel compactness for uniformly bounded holomorphic functions in several variables](../../cauchy-theory/normal-families/montel-compactness-for-uniformly-bounded-holomorphic-functions-in-several-variables.md)
- [Compactness by finite subcovers](../../../../Topology/compactness/compact-subsets/finite-subcover.md)

## Sources

- R. Narasimhan, *Several Complex Variables*, Chicago Lectures in Mathematics, University of Chicago Press, 1971 (not read; unverified).
