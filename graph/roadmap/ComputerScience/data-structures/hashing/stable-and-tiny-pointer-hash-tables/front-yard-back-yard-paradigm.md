# Front-yard and back-yard hash table design

In the [front-yard/back-yard layout](front-yard-back-yard-layout.md), insert a previously absent key into its assigned bin if there is room. If the bin is full, insert the key into a separate dynamic dictionary, the back yard. To look up a key, check its bin first and then, if necessary, the back yard.

For a table designed for up to $n>0$ keys with $r>0$ bins, set the bin capacity above the mean number $h=n/r$ of keys assigned per bin when $n$ keys are present. The design goal is to keep only $o(n)$ keys in the back yard, allowing a less space-efficient dictionary there.

For $h>1$, the Iceberg hashing capacity target is $h+\tau_h$, where $\tau_h=k\sqrt{h\log h}$ for a large positive constant $k$. Its back yard is *unmanaged*: freeing space in a bin does not move keys back from the dictionary.

## Depends on

- [Storage layout of a front-yard/back-yard hash table](front-yard-back-yard-layout.md)
- [Position-stable hash tables](position-stable-hash-tables.md)

## Sources

- Michael A. Bender, Alex Conway, Martín Farach-Colton, William Kuszmaul, Guido Tagliavini, "Iceberg Hashing: Optimizing Many Hash-Table Criteria at Once", Journal of the ACM 70(6) (2023), arXiv:2109.04548.
