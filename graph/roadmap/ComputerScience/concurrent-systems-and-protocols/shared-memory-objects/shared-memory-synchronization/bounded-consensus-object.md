# The consensus object for n proposals has consensus number n

Let $n\ge2$. The type $C_n$ is deterministic. Its states are $\bot$, the pairs $(v,k)$ with $v\in\{0,1\}$ and $1\le k<n$, and a last state $e$. Its operations are $\mathrm{propose}(x)$ for $x\in\{0,1\}$, and its responses are $0$, $1$ and $\ast$:

| state | response to $\mathrm{propose}(x)$ | new state |
| --- | --- | --- |
| $\bot$ | $x$ | $(x,1)$ |
| $(v,k)$ with $1\le k\le n-2$ | $v$ | $(v,k+1)$ |
| $(v,n-1)$ | $v$ | $e$ |
| $e$ | $\ast$ | $e$ |

So an object that starts in $\bot$ answers each of the first $n$ operations with the value of the first one, and every later operation with $\ast$. A protocol may choose any of these states as the initial state of an object.

Then $h_1(C_n)=h_1^r(C_n)=h_m^r(C_n)=n$, in the notation of the page on [consensus levels](consensus-levels-by-resources.md).

## Depends on

- [Shared objects with nondeterministic responses](shared-objects-with-nondeterministic-responses.md)
- [Consensus levels with one instance or without registers](consensus-levels-by-resources.md)

## Proof depends on

- [Valency arguments for consensus](../valency-arguments-for-consensus.md)

## Expansion

The statement and its proof are derived here; no further steps need pages.

## Sources

- M. Herlihy, "Wait-free synchronization", *ACM Transactions on Programming Languages and Systems* 13(1):124–149, 1991, Section 3 (not read; unverified), for the valency argument.

The statement in this form and its proof are derived here.
