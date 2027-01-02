# Tournaments with Schütte's property

Let $k \ge 1$ be an integer. A [tournament](tournaments-and-score-sequences/is-tournament.md) on a finite set of players, in which exactly one of any two different players beats the other, has the property $S_k$ if for every set $K$ of $k$ players there is a player outside $K$ who beats every player in $K$.

If $n \ge k$ is an integer with

$$\binom{n}{k} \bigl( 1 - 2^{-k} \bigr)^{n-k} < 1,$$

then there is a tournament with $n$ players that has the property $S_k$. This inequality holds for all sufficiently large $n$, so for every $k \ge 1$ there is a finite tournament with at least $k$ players that has the property $S_k$.

## Expansion

Decide each game between two of $n$ players by an independent toss of a fair coin. For a fixed set $K$ of $k$ players, a given player outside $K$ beats all players in $K$ with probability $2^{-k}$, and these events are independent for the $n - k$ players outside $K$. So with probability $(1 - 2^{-k})^{n-k}$ no player outside $K$ beats all players in $K$. The left side of the inequality is therefore an upper bound for the probability that this happens for at least one set $K$. If it is less than $1$, some outcome of the tosses gives a tournament with the property $S_k$. For fixed $k$ the left side is at most $n^k (1 - 2^{-k})^{n-k}$, which tends to $0$ as $n \to \infty$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Erdős for the question of Schütte on tournaments and the bound for the number of players, compare the inequality and the definition of the property with it and give the place.

## Depends on

- [Tournament](tournaments-and-score-sequences/is-tournament.md)

## Proof depends on

None.

## Sources

- P. Erdős, "On a problem in graph theory", *The Mathematical Gazette* 47 (1963), 220–223 (not read; unverified).
- N. Alon and J. H. Spencer, *The Probabilistic Method*, 4th ed., Wiley, 2016 (not read; unverified).
