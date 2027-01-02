# Doubling bids from 1 until an unknown target $T \ge 1$ is reached cost less than $4T$

Let $T \ge 1$ be a real number, the target, which the bidder does not know. The bidder submits the bids $1, 2, 4, 8, \dots$ one after the other, pays each bid that is submitted, and learns after each bid only whether it is at least $T$. The bidder stops after the first bid that is at least $T$. Let $N \ge 0$ be the least integer with $2^N \ge T$, so that the bids submitted are $2^0, 2^1, \dots, 2^N$, and let

$$D(T) = \sum_{i=0}^{N} 2^i$$

be the total cost. Then

$$D(T) \le 4T - 1 < 4T.$$

A bidder who knows $T$ can reach it with the single bid $T$, at cost $T$. The constant $4$ is the best one for these bids: for every real $c < 4$ there is a $T \ge 1$ with $D(T) > cT$.

## Expansion

The total cost is $2^{N+1} - 1$. If $N = 0$, then $T = 1$ and the cost is $1$. If $N \ge 1$, the bid $2^{N-1}$ is smaller than $T$, so $2^{N+1} = 4 \cdot 2^{N-1} < 4T$. For targets just above $2^{N-1}$ the ratio $D(T)/T$ is close to $4 - 2^{1-N}$, which tends to $4$ as $N$ grows. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Chrobak and Kenyon-Mathieu for the bound on doubling bids with an unknown target, compare the statement with it and give the place.

## Depends on

None.

## Proof depends on

None.

## Sources

- M. Chrobak and C. Kenyon-Mathieu, "SIGACT news online algorithms column 10: competitiveness via doubling", *ACM SIGACT News* 37(4) (2006), 115–126 (not read; unverified).
