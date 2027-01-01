# Monge inequality for string overlaps

Let $u, u^+, v^-, v$ be finite strings over an alphabet, not necessarily different; each of them may be empty. For finite strings $s$ and $t$ let
$\mathrm{ov}(s, t)$ be their [overlap](shortest-superstring-greedy/overlap.md): the largest integer $k$ with $0 \le k \lt |s|$ and $k \lt |t|$ such that
the last $k$ letters of $s$ are the first $k$ letters of $t$, and $0$ if $s$ or $t$ is empty.

**Theorem.** If $\mathrm{ov}(u, v) \ge \max\{\mathrm{ov}(u, u^+), \mathrm{ov}(v^-, v)\}$, then

$$
\mathrm{ov}(u, v) + \mathrm{ov}(v^-, u^+) \ge \mathrm{ov}(u, u^+) + \mathrm{ov}(v^-, v).
$$

## Remarks

The source's claims beyond the statement above. For nonempty strings and under the same hypothesis the distances $d(s, t) = |s| - \mathrm{ov}(s, t)$ of
[overlap and distance graphs](overlap-and-distance-graphs-of-a-set-of-strings.md) satisfy

$$
d(u, v) + d(v^-, u^+) \le d(u, u^+) + d(v^-, v).
$$

Derived here: with $d(s, t) = |s|$ when $s$ or $t$ is empty, this holds also when some of the four strings are empty. In all cases
$d(u, v) + d(v^-, u^+) = |u| + |v^-| - \mathrm{ov}(u, v) - \mathrm{ov}(v^-, u^+)$ and
$d(u, u^+) + d(v^-, v) = |u| + |v^-| - \mathrm{ov}(u, u^+) - \mathrm{ov}(v^-, v)$, so the inequality for distances is the one for overlaps.

Blum, Jiang, Li, Tromp and Yannakakis credit the lemma to
Tarhio and Ukkonen and to Turner, and point out that its hypotheses are known as Monge conditions for transportation
problems (Sec. 2, p. 6).

## Proof sketch

Put $c = \mathrm{ov}(u, v)$, $p = \mathrm{ov}(u, u^+)$ and $q = \mathrm{ov}(v^-, v)$, so that $p, q \le c$. If $p + q \le c$, the inequality holds since
$\mathrm{ov}(v^-, u^+) \ge 0$. This covers the case that one of the four strings is empty, since then $p = 0$ or $q = 0$.

Let $p + q > c$, and let $w$ be the string of the last $c$ letters of $u$, which are the first $c$ letters of $v$. The last $p$ letters of $w$ are the
first $p$ letters of $u^+$, and the first $q$ letters of $w$ are the last $q$ letters of $v^-$. These two parts of $w$ have $p + q - c$ letters in
common. They are the last $p + q - c$ letters of $v^-$ and the first $p + q - c$ letters of $u^+$. Since $p + q - c \le q \lt |v^-|$ and
$p + q - c \le p \lt |u^+|$, this gives $\mathrm{ov}(v^-, u^+) \ge p + q - c$.

## Sources

- A. Blum, T. Jiang, M. Li, J. Tromp and M. Yannakakis, "Linear approximation of shortest superstrings", *J. ACM* 41 (1994), 630–647, <https://doi.org/10.1145/179812.179818>, read in the authors' preprint <https://www.cs.cmu.edu/~avrim/Papers/superstring.pdf> (page numbers of the preprint): Sec. 2, Lemma 7, p. 6.
