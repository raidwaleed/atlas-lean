# One two-team object does not solve three-process consensus

There is no protocol for wait-free binary consensus among three processes that uses a single [two-team object](two-team-object.md), in any initial state, and atomic read/write registers. So $h_1^r(W)=2$ for the two-team type $W$, in the notation of the page on [consensus levels](consensus-levels-by-resources.md).

## Depends on

- [The two-team object type](two-team-object.md)
- [Wait-free binary consensus with nondeterministic objects](wait-free-binary-consensus.md)
- [Consensus levels with one instance or without registers](consensus-levels-by-resources.md)

## Proof depends on

- [Two processes that always agree through registers have only one possible decision](agreement-by-registers-alone-is-constant.md)
- [Two-team objects solve consensus for any number of processes](two-team-objects-solve-consensus.md), for the value $2$

## Expansion

The statement and its proof are derived here; no further steps need pages. This page does not settle the least number of two-team objects needed for $n\ge4$ processes; $n-1$ suffice.

## Sources

The statement and its proof are derived here.
