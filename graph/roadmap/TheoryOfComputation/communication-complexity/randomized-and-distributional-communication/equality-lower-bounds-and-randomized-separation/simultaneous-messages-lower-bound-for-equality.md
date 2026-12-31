# Lower bound for equality with simultaneous messages and private coins

Let $n \ge 1$ and $a, b \ge 0$ be integers. In a *simultaneous message protocol with private coins* for inputs $x, y \in \{0, 1\}^n$, Alice sends a random message $m \in \{0, 1\}^a$ whose distribution depends only on $x$, and Bob sends a random message $m' \in \{0, 1\}^b$ whose distribution depends only on $y$. The two messages are independent. A referee, who sees $m$ and $m'$ but neither input, answers $1$ with probability $P(m, m') \in [0, 1]$ and $0$ otherwise.

Suppose that for all $x, y \in \{0, 1\}^n$ the answer is, with probability at least $2/3$, equal to $1$ if $x = y$ and to $0$ if $x \ne y$. Then

$$
n \le 17\, a\, (b + 1), \qquad \text{and so} \qquad a + b \ge 2 \sqrt{n/17} - 1.
$$

## Expansion

Fix $x$ and let $t = 17(b+1)$. By Hoeffding's inequality and a union bound over the $2^b$ messages of Bob, there are $t$ messages $m_1, \dots, m_t$ of Alice such that, for every $m'$, the mean of $P(m_1, m'), \dots, P(m_t, m')$ differs by less than $1/7$ from the probability of the answer $1$ when Alice holds $x$ and Bob sends $m'$. If two different inputs $x$ and $x'$ had the same list $(m_1, \dots, m_t)$, the probabilities of the answer $1$ on $(x, x)$ and on $(x', x)$ would differ by less than $2/7$, but the first is at least $2/3$ and the second at most $1/3$. So $2^n \le 2^{at}$. The second bound follows from the inequality between the arithmetic and the geometric mean of $a$ and $b + 1$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Babai and Kimmel and in that of Newman and Szegedy for the lower bound for equality with simultaneous messages and private coins, compare the statement with them and give the place.

## Depends on

None.

## Proof depends on

- [Two-sided Hoeffding inequality for averages of bounded variables](../../../../Probability/concentration-inequalities/hoeffding-s-inequality/measure-real-abs-avg-sub-ge-le.md)

## Sources

- L. Babai and P. G. Kimmel, "Randomized simultaneous messages: solution of a problem of Yao in communication complexity", in *Proceedings of the 12th Annual IEEE Conference on Computational Complexity*, 1997 (not read; unverified).
- I. Newman and M. Szegedy, "Public vs. private coin flips in one round communication games", in *Proceedings of the 28th Annual ACM Symposium on Theory of Computing*, 1996 (not read; unverified).
