# Renewal-reward theorem

Let a positive recurrent [renewal process](renewal-processes.md) have cycle lengths $X_1,X_2,\ldots$, counting process $N(t)$ and rate $\lambda=1/E[X_1]$. During its $j$-th cycle it earns a real reward $R_j$, where the pairs $(X_j, R_j)$, $j \ge 1$, are i.i.d. with $E|R_1| < \infty$. Let $l(t)$ be a real number for each $t\ge0$, and let

$$
R(t)=\sum_{j=1}^{N(t)}R_j+l(t).
$$

Almost surely this is the total reward earned by time $t$: the rewards of the $N(t)$ cycles completed by $t$ and a partial reward $l(t)$ from the current cycle. Assume that, almost surely, $|l(t)|\le|R_{N(t)+1}|$ for every $t\ge0$. Then

$$
\lim_{t \to \infty} \frac{R(t)}{t} = \frac{E[R_1]}{E[X_1]} = \lambda E[R_1] \quad \text{almost surely}.
$$

The long-run reward rate is the mean reward per cycle divided by the mean cycle length.

## Remarks

The source's claims beyond the statement above. For example, let a component be up during a time $U_j\in[0,X_j]$ of its $j$-th cycle, where the pairs $(X_j,U_j)$ are i.i.d. Take $R_j=U_j$ and let $l(t)$ be the time up between the start of the current cycle and $t$, which is at most $U_{N(t)+1}$. The long-run fraction of time the component is up is then almost surely the mean up time per cycle over the mean cycle length.

## Proof sketch

Positive recurrence gives $0<E[X_1]<\infty$, and the [elementary renewal theorem](elementary-renewal-theorem.md) gives $N(t)/t\to\lambda>0$ almost surely. By the strong law of large numbers, $C_n/n\to E[R_1]$ almost surely, where $C_n=R_1+\cdots+R_n$; hence $R_{n+1}/(n+1)\to0$. So the partial reward, divided by $N(t)+1$, tends to zero, and $R(t)/(N(t)+1)\to E[R_1]$. Multiply by $(N(t)+1)/t\to\lambda$.

## Sources

- K. Sigman, *Some basic renewal theory: the renewal reward theorem*, lecture notes, IEOR 4106, Columbia University, 2018, <http://www.columbia.edu/~ks20/4106-18-Fall/Notes-RRT.pdf>, Section 1.2, Theorem 1.2 (renewal reward theorem), equation (4), with its proof. The source also states the limit of $E[R(t)]/t$, equation (5), which this page omits.
