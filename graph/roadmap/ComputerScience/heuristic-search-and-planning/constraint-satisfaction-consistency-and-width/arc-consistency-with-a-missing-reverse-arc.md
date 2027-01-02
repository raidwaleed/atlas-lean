# Arc consistency with a missing reverse arc

Let $P$ be a [binary constraint satisfaction problem](../ac-3-algorithm/binary-csp.md)
on two distinct variables $x,y$ with value set $\{0,1\}$ and
$\mathrm{dom}(x)=\mathrm{dom}(y)=\{0,1\}$. List only the arc $(x,y)$. Its constraint
allows exactly $(0,0)$ and $(1,0)$ in the order $(x,y)$. The constraint on the unlisted
reverse arc allows exactly $(0,0)$ and $(0,1)$ in the order $(y,x)$. Both self-constraints
allow all pairs.

Then $P$ is [symmetric](../ac-3-algorithm/symmetric.md), the domains are
[node consistent](node-consistent.md), and every listed arc is
[consistent](../ac-3-algorithm/arc-consistent.md). Yet $P$ fails
[$2$-consistency](kconsistent.md) and hence [strong $2$-consistency](strongly-kconsistent.md).
The assignment $y=1$ has no extension to $x$ satisfying the listed arc.

## Proof sketch

Argument given here; not taken from the source. Check symmetry on all ordered pairs, including the unlisted reverse arc. Verify support
for each value of $x$ on the listed arc using $y=0$, and check that $y=1$ alone is a partial solution
with no extension to $x$.

## Sources

- The linked pages supply the definitions. The counterexample and its proof are derived here.
