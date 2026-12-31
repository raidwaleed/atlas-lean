# Gap amplification with given constants

Let $S_0, d, D, e, V$ be natural numbers and
$c, \alpha$ rationals. A map $T$ from 2CSP instances to 2CSP instances is a gap amplification
with constants $S_0, c, \alpha, d, D, e, V$ when $S_0 \ge 2$, $c > 1$, $0 < \alpha < 1$,
$d \ge 1$, $D \ge 1$, $V \ge 1$, and for every 2CSP instance $I$ with $n$ variables, alphabet
size $\Sigma \le S_0$ and $m$ constraints: $T(I)$ has at most $V(m + n + 1)$ variables,
alphabet size at most $\Sigma^e$ and at most $d m$ constraints; if $I$ is well-formed then so
is $T(I)$; for every natural number $v$, if $v$ has degree $k$ in $I$, then $v$ has degree
at most $D(k + 1)$ in $T(I)$; if some assignment gives $I$ value $1$ then some assignment
gives $T(I)$ value $1$; and for every rational $\delta$ with $0 < \delta \le 1$, if every assignment
gives $I$ value at most $1 - \delta$, then every assignment gives $T(I)$ value at most
$1 - \min(\alpha, c\delta)$.
