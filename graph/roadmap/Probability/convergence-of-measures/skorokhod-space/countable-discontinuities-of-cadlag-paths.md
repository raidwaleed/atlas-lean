# A càdlàg path in a metric space has at most countably many discontinuities

Let $(E,r)$ be a metric space and $T > 0$. Suppose $x:[0,T]\to E$ is right-continuous
on $[0,T)$ and has a left limit in $E$ at every $t\in(0,T]$. Then the set

$$
\{t\in[0,T] : x\text{ is discontinuous at }t\}
$$

is at most countable. Continuity is relative to $[0,T]$, so the set can include $T$.

## Proof sketch

This argument is derived here.

For $0 < t\le T$ let $x(t-)$ be the left limit of $x$ at $t$. For each $a>0$, only finitely many
$t\in(0,T]$ satisfy $r(x(t-),x(t))\ge a$. Otherwise these $t$ accumulate at some $u\in[0,T]$,
from the left or from the right. On that side of $u$ the path $x$ has a limit $z$ at $u$: $z=x(u-)$
on the left and $z=x(u)$ on the right. So at the points of that side that are close enough to $u$,
the values of $x$ are within $a/3$ of $z$. Then $r(x(t-),x(t))\le 2a/3 < a$ for every $t$ on that side
close enough to $u$, a contradiction.

The path is continuous at $0$, and it is discontinuous at $t\in(0,T]$ if and only if
$x(t-)\ne x(t)$. So the finite sets for $a=1/n$ with $n\ge 1$ cover all discontinuities.

## Sources

- P. Billingsley, *Convergence of Probability Measures*, 2nd ed., Wiley (1999), Section 12, Equation (12.13) and the text around it, for real paths on $[0,1]$ (not read; unverified). The form for paths in a metric space on $[0,T]$ is derived here.
