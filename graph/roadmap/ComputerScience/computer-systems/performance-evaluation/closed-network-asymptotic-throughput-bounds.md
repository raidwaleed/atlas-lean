# Asymptotic throughput bounds for a closed product-form network

Consider a closed network of $N \ge 1$ single-server first-come, first-served stations with independent exponential service times of rates $\mu_i > 0$ and Markov routing, as on the page of the [Gordon–Newell product form](../../../Probability/queueing-theory/closed-network-product-form/closed-network-product-form.md). Fix a strictly positive solution $\Lambda$ of the closed traffic equations and put

$$D_i = \frac{\Lambda_i}{\mu_i}, \qquad D = \sum_{i=1}^N D_i, \qquad D_{\max} = \max_{1 \le i \le N} D_i.$$

For each population $K \ge 1$ take the stationary law in product form with the weights $D_i$. Let $X_i(K)$ be the stationary throughput of station $i$, the mean number of service completions there per unit of time, where the completions of customers that return at once to station $i$ count. Then the ratio $X(K) = X_i(K) / \Lambda_i$ is the same for all stations, and

$$\frac{K}{D + (K - 1) D_{\max}} \;\le\; X(K) \;\le\; \min \Bigl( \frac{K}{D}, \; \frac{1}{D_{\max}} \Bigr).$$

In particular $X(K) \to 1 / D_{\max}$ as $K \to \infty$.

## Expansion

Let $L_i(K)$ be the stationary mean number of customers at station $i$, with $L_i(0) = 0$. The mean-value recursion gives $L_i(K) = X(K) D_i (1 + L_i(K - 1))$. Summing over the stations gives $K = X(K) \bigl( D + \sum_i D_i L_i(K - 1) \bigr)$. The sum on the right is at least $0$, and at most $D_{\max} (K - 1)$ because the means $L_i(K - 1)$ add up to $K - 1$; this gives the lower bound and the bound $K / D$. A server works at rate $\mu_i$ only while customers are present, so $X_i(K) \le \mu_i$, that is $X(K) D_i \le 1$ for every $i$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the book of Lazowska, Zahorjan, Graham and Sevcik for the asymptotic bounds and the balanced system bounds on throughput, compare the statement with them, in particular the lower bound, and give the place.

## Depends on

- [Stationary product form for a closed queueing network](../../../Probability/queueing-theory/closed-network-product-form/closed-network-product-form.md)
- [Queue-length generator of a closed single-server network](../../../Probability/queueing-theory/closed-network-product-form/closed-network-generator.md)
- [Routing balance in a closed queueing network](../../../Probability/queueing-theory/product-form-networks/routing-balance-in-a-closed-queueing-network.md)

## Proof depends on

- [Mean-value recursion for closed queueing networks](../../../Probability/queueing-theory/product-form-networks/mean-value-recursion-for-closed-queues.md)

## Sources

- E. D. Lazowska, J. Zahorjan, G. S. Graham and K. C. Sevcik, *Quantitative System Performance: Computer System Analysis Using Queueing Network Models*, Prentice-Hall, 1984 (not read; unverified).
- M. Reiser and S. S. Lavenberg, "Mean-value analysis of closed multichain queuing networks", *Journal of the ACM* 27 (1980), 313–322 (not read; unverified).
