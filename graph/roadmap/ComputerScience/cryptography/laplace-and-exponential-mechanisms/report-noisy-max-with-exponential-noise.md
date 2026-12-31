# Report-noisy-max with independent exponential noise calibrated to the sensitivity of the queries is differentially private

Let $X$ be a set of databases with a neighbouring relation, let $m \ge 1$, and let $q_1, \dots, q_m : X \to \mathbb{R}$ be queries. Let $\Delta > 0$ be such that $|q_i(x) - q_i(y)| \le \Delta$ for all $i$ and all neighbours $x, y$. Let $\varepsilon > 0$, and let $Z_1, \dots, Z_m$ be independent exponential random variables with rate $\varepsilon / (2 \Delta)$, that is, with mean $2 \Delta / \varepsilon$.

On a database $x$, report-noisy-max outputs an index $i$ for which $q_i(x) + Z_i$ is largest; ties have probability zero and are broken in favour of the smallest index. It outputs the index alone, not the noisy value.

Then this mechanism is [$\varepsilon$-differentially private](../differential-privacy/differentially-private.md).

## Expansion

For $m = 1$ the output is constant. Otherwise fix an index $i$ and the noise of the other queries. Then $i$ is reported when $Z_i$ exceeds a threshold, up to an event of probability zero. For a neighbouring database the threshold is larger by at most $2 \Delta$, because $q_i$ and the largest of the other noisy values each move by at most $\Delta$. When the threshold of an exponential variable of rate $\varepsilon / (2 \Delta)$ grows by at most $2 \Delta$, the probability of exceeding it falls at most by the factor $e^{-\varepsilon}$; this holds for negative thresholds too. Average over the noise of the other queries, and sum over the indices in an event. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the book of Dwork and Roth for report-noisy-max and its version with exponential noise, compare the statement with it and give the place.

## Depends on

- [Differential privacy](../differential-privacy/differentially-private.md)

## Proof depends on

None.

## Sources

- C. Dwork and A. Roth, *The Algorithmic Foundations of Differential Privacy*, Foundations and Trends in Theoretical Computer Science 9(3–4), 2014, <https://www.cis.upenn.edu/~aaroth/privacybook.html> (not read; unverified).
