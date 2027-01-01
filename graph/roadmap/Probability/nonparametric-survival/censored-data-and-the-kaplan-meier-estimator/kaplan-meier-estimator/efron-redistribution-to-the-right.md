# Efron's redistribution to the right for the Kaplan–Meier estimator

Take [grouped right-censored data](censored-data.md) with observation times $t_1 < \dots < t_k$, with $d_j$ deaths and $c_j$ censored subjects at $t_j$, and suppose that the [sample size](size.md) $n = \sum_{j=1}^{k} (d_j + c_j)$ is at least $1$. Let $n_j$ be the [number at risk](at-risk.md) at $t_j$, which is the number of subjects whose observation time is at least $t_j$, and let $m$ be the largest index with $n_m \ge 1$. Then $t_m$ is the largest observation time of a subject, and $n_m = d_m + c_m$.

At the start each of the $n$ subjects holds the mass $1/n$. The steps $j = 1, \dots, m - 1$ are done in this order; there is none if $m = 1$. In step $j$ the $c_j$ subjects censored at $t_j$ give up the mass that they hold at that moment, and it is divided equally among the $n_{j+1}$ subjects whose observation time is larger than $t_j$. If $c_j = 0$, nothing moves. The subjects that died at $t_j$ receive nothing in step $j$, so deaths at $t_j$ count as earlier than censorings at $t_j$.

After these steps, or at the start if $m = 1$, the mass is distributed as follows.

- For $1 \le j \le m$, the $d_j$ subjects that died at $t_j$ hold together the [Kaplan–Meier jump](km-mass.md) at $t_j$, which is $\bigl(\prod_{l < j} (1 - d_l/n_l)\bigr)\, d_j/n_j$.
- The $c_m$ subjects censored at $t_m$ hold together the [Kaplan–Meier mass after the last observation](km-tail.md), which is $\prod_{j=1}^{k} (1 - d_j/n_j)$, where $d_j/n_j$ is read as $0$ if $n_j = 0$.
- The subjects censored before $t_m$ hold no mass.

So, for every $\tau \in \mathbb{R}$, if the mass of each subject that died is placed at its observation time and the mass of the $c_m$ subjects censored at $t_m$ is placed at $\tau$, the result is the [Kaplan–Meier measure](km-measure.md) with the leftover mass at $\tau$.

## Remarks

See [Self-consistency](size-mul-km-survival.md) for an equation that the Kaplan–Meier estimate satisfies at every time. This is not part of the statement.

## Expansion

For $1 \le j \le m$ let $w_j$ be the mass that a subject with observation time at least $t_j$ holds just before step $j$ (for $j = m$, at the end). It is the same for all these $n_j$ subjects, because each earlier step gave the same amount to each of them. So $w_1 = 1/n$, and for $j < m$, since $n_{j+1} = n_j - d_j - c_j$,

$$
w_{j+1} = w_j + \frac{c_j w_j}{n_{j+1}} = \frac{(n_j - d_j)\, w_j}{n_{j+1}}, \qquad \text{that is,} \qquad n_{j+1} w_{j+1} = \Bigl(1 - \frac{d_j}{n_j}\Bigr) n_j w_j .
$$

As $n_1 w_1 = 1$, it follows that $n_j w_j = \prod_{l < j} (1 - d_l/n_l)$ for $1 \le j \le m$. The mass of a subject that died at $t_j$ does not change from step $j$ on, so the $d_j$ subjects that died there hold $d_j w_j = (d_j/n_j)\, n_j w_j$ at the end. The $c_m$ subjects censored at $t_m$ hold $c_m w_m = (1 - d_m/n_m)\, n_m w_m$ at the end, which is the product of the factors $1 - d_j/n_j$ over $1 \le j \le m$; the factors with $j > m$ are equal to $1$. A subject censored at $t_j$ with $j < m$ gives up its mass in step $j$ and receives nothing afterwards. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Efron's article for the redistribution of the mass of the censored observations to the right, compare the statement with it, the treatment of ties and of a censored largest observation included, and give the place.

## Depends on

- [Grouped right-censored survival data](censored-data.md)
- [Sample size of censored survival data](size.md)
- [Number at risk at an observation time](at-risk.md)
- [Kaplan–Meier jump at an observation time](km-mass.md)
- [Kaplan–Meier mass after the last observation](km-tail.md)
- [Kaplan–Meier measure](km-measure.md)

## Proof depends on

None.

## Sources

- Bradley Efron, *The two sample problem with censored data*, Proc. Fifth Berkeley Symp. Math. Statist. Probab., Vol. 4 (1967), 831–853 (not read; unverified).
