# Single-version embedding of a schedule

Let $s$ be a schedule of reads $r_i[x]$ and writes $w_i[x]$ of transactions $T_i$, as in [reads-from relation, final writes, and view equivalence of schedules](reads-from-final-writes-and-view-equivalence.md), in which each transaction reads and writes each item at most once and reads no item after writing it, and suppose that whenever a read $r_j[x]$ follows a write $w_i[x]$ with $i \ne j$ and no other write of $x$ in between, the last operation of $T_i$ in $s$ precedes the last operation of $T_j$.

The *single-version embedding* $E(s)$ is the [multiversion history](../multiversion-history-with-terminal-events.md), totally ordered, with the following events in this order: first an initializing transaction $T_{\mathrm{init}}$ that writes a version $x_{\mathrm{init}}$ of every item $x$ of $s$ and commits; then the operations of $s$ in their order, where $w_i[x]$ becomes $w_i[x_i]$ and $r_j[x]$ becomes $r_j[x_i]$ for the transaction $T_i$ of the last write of $x$ preceding it in $s$, or $r_j[x_{\mathrm{init}}]$ if no write of $x$ precedes it; and, for each transaction $T_i$ of $s$, its commit event $c_i$ placed right after its last operation. The internal order of each transaction is the order of its operations in $s$. The hypothesis on $s$ makes every transaction commit after each transaction it reads from, as a multiversion history requires.

## Depends on

- [Reads-from relation, final writes, and view equivalence of schedules](reads-from-final-writes-and-view-equivalence.md)
- [Multiversion histories with commit and abort events](../multiversion-history-with-terminal-events.md)

## Sources

- P. A. Bernstein, V. Hadzilacos and N. Goodman, *Concurrency Control and Recovery in Database Systems*, Addison-Wesley, 1987 (authors' free edition), Section 5.2, pp. 147–150 (not read; unverified), for multiversion histories and one-copy serializability.

The definition in this form is chosen here.
