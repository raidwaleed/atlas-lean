# The Morse–Hedlund theorem on factor complexity

Let $w = w_0 w_1 w_2 \cdots$ be an infinite word over a finite alphabet, and let $p_w(n)$ be its [factor complexity](word-factor-complexity.md), the number of different words $w_i w_{i+1} \cdots w_{i+n-1}$ with $i \ge 0$. The following are equivalent:

1. $w$ is eventually periodic: there are integers $q \ge 1$ and $N \ge 0$ with $w_{i+q} = w_i$ for every $i \ge N$.
2. The function $p_w$ is bounded.
3. There is an integer $n \ge 1$ with $p_w(n) \le n$.
4. There is an integer $n \ge 0$ with $p_w(n + 1) = p_w(n)$.

## Expansion

In the case of 1 every factor of a given length occurs at one of the first $N + q$ positions, so $p_w(n) \le N + q$ for every $n$. So 1 gives 2, and 2 gives 3. Every factor of length $n$ is the beginning of a factor of length $n + 1$. So $p_w$ is nondecreasing, and if $p_w(n + 1) > p_w(n)$ held for every $n$, then $p_w(n) \ge n + 1$ would follow for every $n$ from $p_w(0) = 1$. So 3 gives 4. Finally let $p_w(n + 1) = p_w(n)$. Then every factor of length $n$ is followed by the same letter wherever it occurs. Since there are finitely many factors of length $n$, one of them occurs at two positions $i < j$. By induction $w_{i+k} = w_{j+k}$ for every $k \ge 0$, so $w$ is eventually periodic. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Morse and Hedlund for the theorem on the number of blocks of a given length in periodic sequences, compare the statement, in particular the kind of sequences, with it and give the place.

## Depends on

- [Factor complexity of an infinite word](word-factor-complexity.md)
- [Eventually periodic sequences](../../../../Dynamics/topological-symbolic-dynamics/eventually-periodic-sequences/is-eventually-periodic.md)

## Proof depends on

- [Finitely many factors of each length](finite-factor-set.md)

## Related topics

- [Ultimately periodic sequences](../../../../Dynamics/topological-symbolic-dynamics/eventually-periodic-sequences/is-ultimately-periodic.md)

## Sources

- M. Morse and G. A. Hedlund, "Symbolic dynamics", *American Journal of Mathematics* 60 (1938), 815–866 (not read; unverified).
- M. Lothaire, *Algebraic Combinatorics on Words*, Cambridge University Press, 2002 (not read; unverified).
