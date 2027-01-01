# Spherical path length bounds the angle between its endpoints

Let $S^2=\{x\in\mathbb R^3:\|x\|=1\}$ and let $\gamma:[0,1]\to S^2$ be continuous. Write $u=\gamma(0)$ and $v=\gamma(1)$. The length of $\gamma$, measured by total variation in the Euclidean norm and allowed to be infinite, is at least $\arccos(u\cdot v)$, where the inverse cosine takes values in $[0,\pi]$.

The bound is attained for all endpoints, so $\arccos(u\cdot v)$ is the least length of a continuous path on $S^2$ from $u$ to $v$. If $u$ and $v$ are neither equal nor opposite, the shorter arc of the great circle through them has this length. If $v=-u$, every great semicircle from $u$ to $v$ has length $\pi$. If $u=v$, the constant path has length $0$.

## Depends on

- [Function of bounded variation on a set](../../../../../MeasureTheory/real-functions/bounded-variation-and-total-variation/bounded-variation-on.md)

## Proof depends on

- [Following a great circle past its shortest arc](great-circle-motion.md)

## Sources

- Anton Petrunin and Sergio Zamora Barrera, "What is differential geometry?: curves and surfaces", arXiv lecture notes (2025), arXiv:2012.11814v7, §2H, lower-bound direction of Observation 2.22, pp. 24–25.
- For the arcs that attain the bound: the same notes, §2H, Observation 2.22, pp. 24–25 (not read; unverified).
