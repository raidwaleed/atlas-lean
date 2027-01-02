# A closed three-clock gate forcing two positive equal parameters

Use clocks $x,y,z$ starting at zero, a lower parameter $\ell$ and an upper
parameter $u$, both rational in $[0,1]$. Clocks advance together during
nonnegative delays. A step delays while the source invariant holds, then
takes an enabled edge, resets the indicated clocks to zero and satisfies
the destination invariant. A maximal run has infinitely many edges or
admits no further edge after any legal delay, including delay zero.

Consider the following L/U automaton with initial location $A$, exit $H$
and a separate sink $D$. Locations $A,B,C$ have invariant $x\le u$,
$W$ has $x\le1$, and $D,H$ have $x\le0$. Its edges are exactly these:

| Edge | Guard | Clocks reset |
| --- | --- | --- |
| $A\to D$ | $x=0$ and $x\ge\ell$ | none |
| $A\to B$ | $x\ge\ell$ | $y$ |
| $B\to C$ | $x\ge\ell$ | none |
| $C\to W$ | $y=0$ | $x,y,z$ |
| $W\to H$ | $x=1$ | $x$ |

All edges may carry the same action. Equality with an integer denotes
the conjunction of the two non-strict comparisons. In particular the
test on $y$ takes place at $C$, after the second choice of transition time.

Every maximal run visits $H$ if and only if $\ell=u>0$. Every arrival
at $H$ has $(x,y,z)=(0,1,1)$. For each other valuation there is a finite
maximal run avoiding $H$. The same assertions hold when the parameter
intervals are both restricted to $(0,1]$.

## Depends on

- [Parametric timed automata](parametric-timed-automata.md), for L/U syntax, rational bounds and maximal runs.
- [Delays](../delay.md), [resets](../reset.md) and [discrete steps](../step.md)

## Proof depends on

No further results beyond these transition rules.

## Expansion

Distinguish the zero lower bound, inconsistent bounds, a positive gap and
positive equality. A failed test must give an avoiding maximal run.

## Sources

- É. André, D. Lime and O. H. Roux, [*Reachability and liveness in parametric timed automata*](<https://doi.org/10.46298/lmcs-18(1:31)2022>), *Logical Methods in Computer Science* 18(1), article 31, 2022, arXiv:2004.09171v4, Theorem 5.1 (not read; unverified), for the closed bounded L/U setting. The gate and its specification are derived here.
