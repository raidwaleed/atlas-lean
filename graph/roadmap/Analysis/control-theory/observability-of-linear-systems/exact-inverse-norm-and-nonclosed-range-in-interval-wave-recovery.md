# Exact inverse norm and nonclosed range in interval wave recovery

For $c,L,T>0$ let $S_T$ be the [interval wave snapshot map](the-energy-valued-snapshot-map-for-an-interval-wave.md)
from initial velocity $h\in L^2(0,L)$ to displacement $y$ at time $T$, with
fixed endpoints and zero initial displacement. Put $\alpha=cT/L$. Use the
orthonormal sine coefficients $h_n,y_n$ for $n\ge 1$ and measure displacements
in $Y$ with squared norm $\sum_{n\ge 1}\omega_n^2|y_n|^2$, where
$\omega_n=c\pi n/L$.

For data in the range, every visible coefficient is recovered by

$$
h_n=\frac{\omega_n y_n}{\sin(\pi n\alpha)}
\quad\text{when }\sin(\pi n\alpha)\ne 0.
$$

If $\alpha=p/q$ for coprime positive integers $p,q$, the kernel consists of
velocities supported on the modes divisible by $q$. The range is the closed
subspace of $Y$ given by $y_{kq}=0$ for every integer $k\ge 1$.

- If $q=1$, every snapshot is zero.
- If $q\ge 2$, the minimum of $|\sin(\pi np/q)|$ over $q\nmid n$ is
  $\sin(\pi/q)$. The restriction of $S_T$ to the $L^2$ orthogonal complement
  of its kernel has a bounded inverse on the range. Its norm from the range
  with the $Y$ norm to $L^2(0,L)$ is exactly $1/\sin(\pi/q)$, hence one for
  $q=2$.

If $\alpha$ is irrational, $S_T$ is injective and its range is dense but not
closed in $Y$. Its inverse on the range is unbounded. For every integer
$N\ge 1$ some unit sine mode $e_n$ with $1\le n\le N$ satisfies

$$
0<\|S_T e_n\|_Y=|\sin(\pi n\alpha)|<\pi/N.
$$

## Depends on

- [The energy-valued snapshot map for an interval wave](the-energy-valued-snapshot-map-for-an-interval-wave.md)
- [Orthogonal complement in a Hilbert space](../../hilbert-spaces/hilbert-projection-theorem/orthogonal-complement.md)
- [Bounded linear operators and their norms](../../operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md)

## Proof depends on

- [Bézout's identity for a greatest common divisor](../../../RingTheory/factorization-domains/euclidean-domains/bezout.md)
- [Operator norm of a diagonal operator](../../operator-theory/integral-and-multiplication/diagonal-operators/norm-diagonal-clm.md)
- [Parseval's identity for a Hilbert basis](../../hilbert-spaces/orthogonal-systems-and-general-orthogonal-series/parseval-for-a-hilbert-basis.md)
- [Mean value theorem for real functions](../../real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md)
- [Bounded inverse theorem](../../operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-inverse-theorem.md)

## Expansion

Identify the least visible multiplier for a rational ratio and bound a nonzero
multiplier among the first $N$ modes for an irrational ratio.

## Sources

- M. A. Sadybekov and N. A. Yessirkegenov, *Boundary-value problems for wave equations with data on the whole boundary*, Electron. J. Differential Equations 2016, No. 281, pp. 1–2 (not read; unverified), for the rational resonance modes and the attribution of irrational-ratio uniqueness on the rectangle to Bourgin and Duffin. The snapshot recovery formula, range and stability results are derived here.
