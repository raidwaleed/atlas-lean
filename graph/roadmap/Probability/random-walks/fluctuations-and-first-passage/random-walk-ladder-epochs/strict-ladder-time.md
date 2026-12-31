# Strict ascending ladder epoch

Let $S_0,S_1,S_2,\ldots$ be real-valued functions on a set $\Omega$, for instance the
[partial sums of a random walk](../../drift-and-oscillation-of-random-walks/random-walk-partial-sum.md).
An integer $n\ge1$ is a strict record of a path when $S_j\lt S_n$ for every integer $j$ with
$0\le j\lt n$.

For an integer $k\ge0$, the $k$-th **strict ascending ladder epoch** $\tau_k^+$ is the first time
by which $k$ strict records after time zero have occurred, or $\infty$ if there are fewer. Rank
zero has time zero.

See [Finite ladder times and first upcrossings](strict-ladder-time-spec.md) for the recursion from
one epoch to the next, and [Height at a finite ascending ladder epoch](strict-ladder-height.md) for
the value of the walk at a ladder epoch.

## Sources

- Durrett, *Probability: Theory and Examples*, 5th ed., [§5.4, Exercise 5.4.2, p. 299](https://services.math.duke.edu/~rtd/PTE/PTE5_011119.pdf#page=307), for the successive strict record times, with infinite waiting allowed.
- W. Feller, *An Introduction to Probability Theory and Its Applications*, Vol. II, 2nd ed., Wiley (1971), Chapter XII, [Wiley](https://www.wiley.com/en-us/An+Introduction+to+Probability+Theory+and+Its+Applications%2C+Volume+2%2C+2nd+Edition-p-9780471257097).
- F. Spitzer, *Principles of Random Walk*, 2nd ed., Graduate Texts in Mathematics 34, Springer (1976), Chapter IV, [Springer](https://doi.org/10.1007/978-1-4757-4229-9).
