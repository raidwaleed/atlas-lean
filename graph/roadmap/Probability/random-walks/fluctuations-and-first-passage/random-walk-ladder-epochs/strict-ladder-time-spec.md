# Finite ladder times and first upcrossings

Let $S_0,S_1,S_2,\ldots$ be real-valued functions on a set $\Omega$, and let $\tau_k^+$, $k\ge0$, be
their [strict ascending ladder epochs](strict-ladder-time.md).

The zeroth ladder time is zero. For $k\ge1$,
$\tau_k^+=n$ exactly when $n$ is a strict record with $k$ strict records in $1,\ldots,n$.
After a finite ladder time $m$ the next is the first $j>m$ with $S_j>S_m$; after an infinite
ladder time all subsequent ladder times are infinite. In particular, for every $k\ge0$ with
$\tau_k^+\lt \infty$,

$$
\tau_{k+1}^+=\inf\{n>\tau_k^+ : S_n>S_{\tau_k^+}\},\qquad \inf\emptyset=\infty .
$$

## Sources

- Durrett, *Probability: Theory and Examples*, 5th ed., [§5.4, Exercise 5.4.2, p. 299](https://services.math.duke.edu/~rtd/PTE/PTE5_011119.pdf#page=307). The rank characterization and recursion are pathwise and do not need independence.
