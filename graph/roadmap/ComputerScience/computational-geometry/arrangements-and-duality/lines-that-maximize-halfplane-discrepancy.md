# Lines that maximize halfplane discrepancy

Let $P$ be a finite nonempty set of points in the interior of $U = [0,1]^2$. For a closed halfplane $h$ let $\mu(h)$ be the area of $h \cap U$ and $\mu_P(h) = |P \cap h| / |P|$, and let $\Delta(P)$ be the [halfplane discrepancy](halfplane-discrepancy.md) of $P$, the supremum of $|\mu(h) - \mu_P(h)|$ over all closed halfplanes $h$. Let $h$ be a closed halfplane with $|\mu(h) - \mu_P(h)| = \Delta(P)$, and let $\ell$ be its bounding line. Then either $\ell$ passes through exactly one point of $P$, the set $\ell \cap U$ is a segment and this point is its midpoint, or $\ell$ passes through at least two points of $P$. In particular, $\ell$ meets the interior of $U$, since it contains a point of $P$.

## Remarks

The assumption that the points lie in the interior of $U$ is needed: for $P = \{(0, 1/4)\}$ the closed halfplane $x \le 0$ has the maximum discrepancy $1$, but the point is not the midpoint $(0, 1/2)$ of $\ell \cap U$. This is not part of the formal statement.

## Proof sketch

The line $\ell$ meets the interior of $U$: a line missing it gives discrepancy $0$, since $h \cap U$ is then $U$ or has area $0$ and contains no point of $P$, whereas $\Delta(P) > 0$. If $\ell$ were of neither type, it could be translated, or rotated about its point of $P$, so that $\mu(h)$ moves away from $\mu_P(h)$ while $\mu_P(h)$ stays fixed.

## Sources

- D. M. Mount, *CMSC 754: Computational Geometry*, lecture notes, University of Maryland, Spring 2020, <https://www.cs.umd.edu/class/spring2020/cmsc754/Lects/cmsc754-spring2020-lects.pdf>: Lecture 15, the Lemma on the halfplane of maximum discrepancy (types 1 and 2) and its proof
