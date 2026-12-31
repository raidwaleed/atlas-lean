# View serializability and one-copy serializability of the single-version embedding

Let $s$ be a schedule with a [single-version embedding](single-version-embedding-of-a-schedule.md) $E(s)$ (each transaction reads and writes each item at most once and reads no item after writing it, and each transaction finishes before every transaction that reads from it finishes). Then:

1. If $s$ is [view serializable](reads-from-final-writes-and-view-equivalence.md), then $E(s)$ is [one-copy serializable](../one-copy-serializability.md).
2. The converse fails: for $s = r_1[x]\; w_2[x]\; w_1[x]$, the embedding $E(s)$ is one-copy serializable, witnessed by the order $T_{\mathrm{init}}, T_1, T_2$, but $s$ is not view serializable.
3. $s$ is view serializable if and only if $E(s)$ has a one-copy serial witness, as in the definition of one-copy serializability, whose order begins with $T_{\mathrm{init}}$ and in which for every item $x$ written in $s$ the last transaction of the witness order that writes $x$ is the transaction of the last write of $x$ in $s$. Without the first condition the equivalence fails: for $s=r_1[x]\,w_2[x]\,w_1[x]$ the order $T_2, T_{\mathrm{init}}, T_1$ is such a witness.

## Depends on

- [Single-version embedding of a schedule](single-version-embedding-of-a-schedule.md)
- [Reads-from relation, final writes, and view equivalence of schedules](reads-from-final-writes-and-view-equivalence.md)
- [One-copy serializability of multiversion histories](../one-copy-serializability.md)

## Proof depends on

None.

## Sources

- P. A. Bernstein, V. Hadzilacos and N. Goodman, *Concurrency Control and Recovery in Database Systems*, Addison-Wesley, 1987 (authors' free edition), Section 5.2, pp. 147–150 (not read; unverified), for multiversion histories and one-copy serializability.

The statement and its proof are derived here.
