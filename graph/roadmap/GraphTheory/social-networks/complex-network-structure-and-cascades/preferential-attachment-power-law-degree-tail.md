# Power-law degree tail of preferential attachment

Let $m\ge1$ and $k\ge m$ be integers. The Bollobás–Riordan–Spencer–Tusnády preferential attachment process is the sequence of random multigraphs in which $G_m^{(1)}$ is one vertex with $m$ loops and $G_m^{(t+2)}$ is obtained from $G_m^{(t+1)}$ by adding a vertex $v$ and then $m$ edges out of $v$, one at a time: each joins $v$ to a vertex $w$ of the graph built so far, $v$ included, chosen with probability $(\deg w+[w=v])/(2E+1)$, where $\deg w$ is the degree of $w$, counting endpoint incidences (a loop contributes $2$), $E$ is the number of edges in the graph built so far, and $[w=v]$ is $1$ if $w=v$ and $0$ otherwise. For each integer $t\ge0$ let $G_m^{(t+1)}$ be its graph on $t+1$ vertices, let $N_j(t+1)$ be the number of its vertices of degree $j$, where degrees count endpoint incidences, and put $p_j=\frac{2m(m+1)}{j(j+1)(j+2)}$ for integers $j\ge1$. Then:

1. for every $\varepsilon>0$, the probability that every integer $j$ with $m\le j\le m+(t+1)^{1/15}$ satisfies $(1-\varepsilon)\,p_j\le N_j(t+1)/(t+1)\le(1+\varepsilon)\,p_j$ tends to $1$ as $t\to\infty$;
2. for every $\varepsilon>0$, the probability that $\lvert N_k(t+1)/(t+1)-p_k\rvert>\varepsilon$ tends to $0$ as $t\to\infty$;
3. $j^3p_j\to2m(m+1)$ as $j\to\infty$.

## Proof sketch

For the stochastic limit, derive the master recurrence for $\mathbb{E}[N_k(t)]$ by grouping each successive $m$ vertices of $G_1^{(mt)}$ into one vertex and using the sequential attachment probabilities to show $\mathbb{E}[N_k(t)] = p_k t + O(1)$, then apply the Azuma–Hoeffding martingale concentration inequality to the Doob exposure martingale $M_s = \mathbb{E}[N_k(t) \mid G_1^{(s)}]$ ($0 \le s \le mt$, starting with the empty graph), whose bounded increments $|M_s - M_{s-1}| \le 2$ give exponential concentration around the expectation uniformly for $m\le k\le m+t^{1/15}$.

## Remarks

The normalization $\sum_{k=m}^\infty p_k = 1$ follows by telescoping $\frac{2}{k(k+1)(k+2)} = \frac{1}{k(k+1)} - \frac{1}{(k+1)(k+2)}$, and similarly

$$
\sum_{k=m}^\infty k p_k = 2m(m + 1) \sum_{k=m}^\infty \frac{1}{(k + 1)(k + 2)} = 2m.
$$

## Sources

- B. Bollobás, O. Riordan, J. Spencer, and G. Tusnády, ["The degree sequence of a scale-free random graph process"](https://doi.org/10.1002/rsa.1009), *Random Structures & Algorithms* 18 (2001), no. 3, 279–290, Theorem 1.
- R. van der Hofstad, [*Random Graphs and Complex Networks, Volume 1*](https://doi.org/10.1017/9781316779422), Cambridge University Press, 2017, Chapter 8.
