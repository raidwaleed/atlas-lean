# Identification interval for two possibly dependent switches

Let $0\le s\le p\le1$. Consider all pairs $(A,B)$ of random variables with values in $\{0,1\}$, each pair on some probability space, that satisfy

$$
P(A=1)=p,\qquad P(A=1,B=1)=s.
$$

Independence of $A$ and $B$ is not assumed. Put $Y=AB$. Then the law of $(A,Y)$ is the same for all these pairs, with mass $1-p$ at $(0,0)$, $p-s$ at $(1,0)$ and $s$ at $(1,1)$, and the set of the values that $P(B=1)$ takes over these pairs is the interval

$$
[s,\;s+1-p].
$$

## Depends on

None.

## Proof depends on

None.

## Proof sketch

Let $t=P(A=0,B=1)$. The record $(A,Y)$ cannot split its $(0,0)$ cell of mass $1-p$ by the value of $B$. Any $0\le t\le1-p$ gives the same law of $(A,Y)$, and $P(B=1)=s+t$.

## Remarks

The law of $(A,Y)$ determines $p$ and $s$, and the law of $Y$ alone determines $s=P(Y=1)$, but in general neither determines $q=P(B=1)$ or the product $pq$. When $p>0$, the quotient $s/p$ is $P(B=1\mid A=1)$. Reading this conditional probability as the *marginal* probability $q$ needs a further assumption when $p<1$, for instance independence.

At $p=1$ the interval collapses to the point $s$, because $Y=B$ almost surely. At $p=0$ also $s=0$, and the interval is the full unit interval.

## Sources

- Durham University, [*Probability 1*, Chapter 3, “Conditional probability and independence”](https://maths.dur.ac.uk/users/clare.wallace/Prob1/03-conditional.html#sec-secconditional), §3.1 (definition of conditional probability for positive conditioning mass). The interval follows by grouping the four binary cells.

## Related topics

- [One light, two switches: identifying Bernoulli probabilities](identifying-two-bernoulli-switches.md): the same two records when the switches are independent.
