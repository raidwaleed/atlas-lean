# Lindley workload started from zero

For a sequence of real increments $x_1,x_2,\ldots$, the Lindley workload started from zero is the sequence $(w_n)_{n\ge 0}$ defined by

$$
w_0=0,\qquad w_n=\max\{0,w_{n-1}+x_n\}\quad(n=1,2,\ldots).
$$

## Remarks

In a single-server queue serving customers in arrival order, number the customers starting at $1$ and suppose the first customer finds the server idle. Each customer starts service as soon as they have arrived and the preceding customer has finished. If $u_n\ge 0$ is the service time of customer $n$ and $v_n\ge 0$ is the time from arrival $n$ to arrival $n+1$, take $x_n=u_n-v_n$. With this indexing, $w_n$ is the waiting time before service of customer $n+1$. This is not part of the formal statement.

## Sources

- Onno Boxma, Offer Kella and Michel Mandjes, "On fluctuation-theoretic decompositions via Lindley-type recursions", [arXiv:2212.01811](https://arxiv.org/abs/2212.01811), §3, queue interpretation of (14), definition preceding (15), and (15)–(17).
