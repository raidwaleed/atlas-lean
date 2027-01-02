# A single test-and-set object without registers has level one

The test-and-set type has the states $0,1$ and one operation, which returns the state and changes it to $1$. Two processes cannot solve wait-free binary consensus with a single test-and-set object, in any initial state, and no other object. So $h_1=1$ for this type, in the notation of the page on [consensus levels](consensus-levels-by-resources.md).

## Depends on

- [Wait-free binary consensus with nondeterministic objects](wait-free-binary-consensus.md)
- [Consensus levels with one instance or without registers](consensus-levels-by-resources.md)

## Proof depends on

None.

## Expansion

The statement and its proof are derived here; no further steps need pages.

## Sources

The statement and its proof are derived here.
