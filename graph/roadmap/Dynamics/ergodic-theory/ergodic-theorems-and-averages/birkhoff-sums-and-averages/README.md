# Birkhoff sums and averages

Let $f:X→X$ and let $g$ take values in an additive commutative monoid. The length-$n$ Birkhoff sum starting at $x$ adds the values of $g$ at $x,f(x),…,f^{n-1}(x)$, with value zero for $n=0$.

Over a division semiring acting on the target, the average scales this sum by the inverse of the scalar represented by $n$; the pinned average construction appears below.

## Idea

The sum records time spent by one orbit rather than an average over all starting points. For an indicator taking values in the natural numbers, it counts visits to its set.

## Statements

- [Summing an observable along an orbit](summing-an-observable-along-an-orbit.md) — `birkhoffSum`.

## In Mathlib

- [`Mathlib/Dynamics/BirkhoffSum/Average`: normalisation of the sum](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Dynamics/BirkhoffSum/Average.lean#L48 "birkhoffAverage")
