# Consensus levels with one instance or without registers

Let $T$ be a type of [shared objects](shared-objects-with-nondeterministic-responses.md). Consider protocols for [wait-free binary consensus](wait-free-binary-consensus.md) among $n$ processes; a protocol chooses the initial states of its objects. Let

- $h_1(T)$ be the largest $n$ for which there is a protocol that uses a single object of type $T$ and no other object;
- $h_1^r(T)$ be the largest $n$ for which there is a protocol that uses a single object of type $T$ and any number of atomic read/write registers;
- $h_m(T)$ be the largest $n$ for which there is a protocol that uses any number of objects of type $T$ and no registers;
- $h_m^r(T)$ be the largest $n$ for which there is a protocol that uses any number of objects of type $T$ and of registers, that is, the [consensus number](../consensus-number.md) of $T$.

Each of them is $\infty$ if there is no largest $n$. They are at least $1$, as one process can decide its own input, and

$$
h_1(T)\le h_1^r(T)\le h_m^r(T),\qquad h_1(T)\le h_m(T)\le h_m^r(T).
$$

So all four are wait-free hierarchies in the sense of the page on [robustness](robustness-of-wait-free-hierarchies.md).

## Depends on

- [Shared objects with nondeterministic responses](shared-objects-with-nondeterministic-responses.md)
- [Wait-free binary consensus with nondeterministic objects](wait-free-binary-consensus.md)
- [Consensus number](../consensus-number.md)
- [Robustness of wait-free hierarchies with registers](robustness-of-wait-free-hierarchies.md)

## Proof depends on

None.

## Expansion

Compare the four definitions with the article cited below.

## Sources

- P. Jayanti, "Robust Wait-Free Hierarchies", *Journal of the ACM* 44(4):592–614, 1997, [doi:10.1145/263867.263888](https://doi.org/10.1145/263867.263888), Sections 2–5 (not read; unverified), for the four hierarchies.
