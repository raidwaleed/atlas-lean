
# Stole–Zwiebel payoffs compared with Shapley values

In [firm bargaining with several workers](firm-bargaining-with-several-workers.md), let $n \ge 1$ be the number of workers, let the production $F$ be positive, strictly increasing and strictly concave on $\{0, 1, \dots, n\}$, and let the outside wage be $\underline w \ge 0$. Define $\tilde \pi_0 = F(0)$ and, for $j = 1, \dots, n$,

$$\tilde \pi_j = \tilde \pi_{j-1} + \frac{G_j}{2^j}, \qquad G_j = F(j) - \tilde \pi_{j-1} - j \underline w,$$

and let the $i$-th of the $n$ workers receive $\tilde w_{n,i} = \underline w + G_n/2^i$, for $i = 1, \dots, n$. Then:

1. the payoffs are efficient: $\tilde \pi_n + \sum_{i=1}^n \tilde w_{n,i} = F(n)$;
2. the $i$-th worker captures the share $2^{-i}$ of the gains $G_n$, that is, $\tilde w_{n,i} - \underline w = G_n/2^i$, and the firm captures the share $2^{-n}$, that is, $\tilde \pi_n - \tilde \pi_{n-1} = G_n/2^n$;
3. if $n \ge 2$ and $G_n \ne 0$, the workers' payoffs $\tilde w_{n,1}, \dots, \tilde w_{n,n}$ are pairwise distinct, and at least one of them differs from the worker's Shapley value in [the firm–worker game](shapley-values-of-the-firm-and-its-workers.md), which is the same for every worker;
4. if $n \ge 2$ and $F(n) - F(n-1) > \underline w$, the firm's payoff $\tilde \pi_n$ is less than its Shapley value in the firm–worker game.

## Remarks

In the source, these payoffs are the subgame perfect equilibrium payoffs of the Stole–Zwiebel game in the limit $q \to 0$, where $q$ is the probability of a breakdown, when the gains from trade are not negative. This is not part of the formal statement.

## Proof sketch

Items 1 to 3 follow from the formulas, with $\sum_{i=1}^n 2^{-i} = 1 - 2^{-n}$. For item 4 put $a_j = F(j) - j \underline w$. As $F$ is strictly concave and its last increment is larger than $\underline w$, $a_j$ is strictly increasing in $j \le n$. The numbers $\pi_j$ with $\pi_0 = F(0)$ and $\pi_j = \pi_{j-1} + (a_j - \pi_{j-1})/(1 + j)$, whose last term $\pi_n$ is the firm's Shapley value, are the averages of $a_0, \dots, a_j$, so $\pi_{j-1} < a_j$. Then

$$\tilde \pi_j - \pi_j = (1 - 2^{-j})(\tilde \pi_{j-1} - \pi_{j-1}) - \Big(\frac{1}{1 + j} - 2^{-j}\Big)(a_j - \pi_{j-1}),$$

and by induction $\tilde \pi_j \le \pi_j$, with strict inequality for $j \ge 2$, since $2^j > 1 + j$ there.

## Sources
- B. Brügemann, P. Gautier and G. Menzio, "Intra firm bargaining and Shapley values", *Review of Economic Studies* 86(2):564–592, 2019, <https://doi.org/10.1093/restud/rdy015> (version read: the published article in the VU Research Portal, <https://research.vu.nl/ws/files/104850265/Intra_Firm_Bargaining_and_Shapley_Values.pdf>): Section 2.2, Theorem 1 with (14) and (15) (p. 574), and Section 2.3 (p. 575) on the comparison with the Shapley values. The source states that the firm's payoff differs from its Shapley value for every $n \ge 2$; this page states it under the condition of item 4, and the worker comparison for all $n \ge 2$ with $G_n \ne 0$. The proof of Theorem 1 is in Appendix A.
