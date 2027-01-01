# A future Poisson increment is independent of the natural past

Let $N=(N_t)_{t\ge0}$ be a [Poisson process](../is-poisson-process.md) of rate $r\ge0$ on a probability space, with measurable count coordinates. Set $\mathcal F_s=\sigma(N_u:0\le u\le s)$, the [natural filtration](../../../stochastic-calculus/markov-properties-and-paths-of-brownian-motion/blumenthal-zero-one-law/natural-filtration.md) of $N$ at time $s$. For every $0\le s\le t$, the real-valued increment $D_{s,t}=N_t-N_s$ is independent of $\mathcal F_s$. Here the count coordinates are viewed as real numbers; the increment agrees almost surely with the nonnegative count increment $\max(N_t-N_s,0)$.

## Proof sketch

If $s=t$, the increment is zero. Otherwise, take a grid containing $0$, $s$, $t$ and any finitely many observation times at most $s$. Almost surely, the observed counts are sums of the earlier increments because $N_0=0$ and the path is nondecreasing almost surely. Independence of the grid increments, the last of which is $D_{s,t}$, therefore gives independence from that finite vector of observed counts. The finite-dimensional cylinders form a π-system generating $\mathcal F_s$, so independence extends to $\mathcal F_s$.

## Sources

- Lorenzo Naranjo, *Stochastic Foundations for Finance*, [Poisson Processes](https://lorenzonaranjo.com/class-materials/stochastic-processes/notes/poisson-processes.html), “Definition” and “Martingales of the Poisson Process”, for the passage from the increment law to independence from the observed past.
- R. Durrett, *Probability: Theory and Examples*, 5th ed. (2019), <https://services.math.duke.edu/~rtd/PTE/PTE5_011119.pdf>, Theorems 2.1.7 (π-systems), 2.1.10 (functions of disjoint blocks) and §3.7 (Poisson increments).
