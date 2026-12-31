# Deadline simulation of counter instructions with three clocks

Use the three clocks $x,y,z$ and the lower and upper rational parameters
$\ell,u\in[0,1]$ of the [entry gate](a-closed-three-clock-gate-forcing-two-positive-equal-parameters.md).
For a valuation $\ell=u=a>0$, an instruction boundary encodes two
nonnegative integer counters $c,d$ by

$$
(x,y,z)=(0,1-ac,1-ad),\qquad ac\le1,\quad ad\le1.
$$

There are fixed finite L/U fragments for increment and conditional
decrement of either counter using no other clocks or parameters. They
use only non-strict comparisons, with $\ell$ only in lower tests and
$u$ only in upper tests. A fragment starts at the indicated encoding and
stops at its first exit to a successor instruction. Delays may be zero.

For an operation on $c$ the following holds for every maximal run in
the fragment, treating the exits as terminal:

- An increment with $a(c+1)\le1$ exits after one time unit with counters
  $(c+1,d)$. If $a(c+1)>1$, the run deadlocks before any exit.
- A conditional decrement with $c=0$ takes the zero exit after one time
  unit with counters $(0,d)$. With $c>0$ it takes the positive exit after
  $1+a$ time units with counters $(c-1,d)$.

Each successful exit has the displayed boundary encoding of the new
counters. No run can take infinitely many edges inside one fragment.
For an operation on $d$, interchange $c,d$ and $y,z$.

The fragments use a deadline for $x$ and one pending reset for each of
$y,z$. A deadline of $1+a$ for a clock $w$ denotes the invariant
$w\le1+u$ and guard $w\ge1+\ell$. A deadline of $1$ uses $w\le1$ and
$w\ge1$. The guard on $x$ is used for exit only after both resets.

| Instruction phase | Deadline for $x$ | Pending $y$ | Pending $z$ |
| --- | --- | --- | --- |
| Increment | $1$ | $1+a$ | $1$ |
| Test, including the positive branch | $1+a$ | $1$ | $1+a$ |
| Zero branch after the test | $1$ | already reset | $1$ |

A reset removes only its own pending condition. The test branches at the
$y$ reset using $x=0$ or $x\ge\ell$ and retains the status of the $z$
reset. Exit resets only $x$. All flags and branch choices are in finite
control. No other transitions are available inside a fragment.

## Depends on

- [Parametric timed automata](parametric-timed-automata.md), including maximal runs and the L/U restriction.
- [The three-clock entry gate](a-closed-three-clock-gate-forcing-two-positive-equal-parameters.md), for the normalized zero-counter entry and parameter convention.
- [Two-register Minsky instructions](../../../equivalence-of-models/counter-machines/two-register-minsky-programs-and-reachability.md)
- [Delays](../delay.md), [resets](../reset.md) and [discrete steps](../step.md)

## Proof depends on

No further results beyond the instruction and clock semantics.

## Expansion

Check both orders of simultaneous events, the change of deadlines on
the zero branch, and the case where the untouched counter resets before
the tested counter. Separate an increment exactly at capacity from overflow.

## Sources

- É. André, D. Lime and O. H. Roux, [*Reachability and liveness in parametric timed automata*](<https://doi.org/10.46298/lmcs-18(1:31)2022>), *Logical Methods in Computer Science* 18(1), article 31, 2022, arXiv:2004.09171v4, Theorem 5.1 (not read; unverified), for the closed bounded L/U setting. The deadline fragments and their maximal-run guarantees are derived here.
