# One-copy serializability and view serializability of the monoversion image are incomparable

For a [multiversion history](../multiversion-history-with-terminal-events.md) $H$ whose order is total, write $s(H)$ for the schedule formed by the reads and writes of its [monoversion image](../monoversion-image.md) in the order of $H$, with the commit and abort events left out. Neither of the two properties "$H$ is [one-copy serializable](../one-copy-serializability.md)" and "$s(H)$ is [view serializable](reads-from-final-writes-and-view-equivalence.md)" implies the other, even for histories in which every transaction commits and an initializing transaction $T_0$ writes the initial version of every item before the other transactions start:

1. The history

    $$H_1 = w_0[x_0]\; w_0[y_0]\; c_0\; r_1[x_0]\; r_2[y_0]\; w_2[x_2]\; c_2\; w_1[x_1]\; c_1$$

    is one-copy serializable, and $s(H_1) = w_0[x]\, w_0[y]\, r_1[x]\, r_2[y]\, w_2[x]\, w_1[x]$ is not view serializable.

2. The history

    $$H_2 = w_0[x_0]\; w_0[y_0]\; c_0\; w_1[x_1]\; w_1[y_1]\; c_1\; r_2[x_0]\; r_2[y_1]\; c_2$$

    is not one-copy serializable, and $s(H_2)$ is serial, hence view serializable.

In $H_1$ erasing version labels makes no read change its source, but view equivalence also compares final writes; in $H_2$ the read of the older version $x_0$ is read from $T_1$ in $s(H_2)$.

## Depends on

- [Multiversion histories with commit and abort events](../multiversion-history-with-terminal-events.md)
- [Monoversion image of a multiversion history](../monoversion-image.md)
- [One-copy serializability of multiversion histories](../one-copy-serializability.md)
- [Reads-from relation, final writes, and view equivalence of schedules](reads-from-final-writes-and-view-equivalence.md)

## Proof depends on

None.

## Sources

- P. A. Bernstein, V. Hadzilacos and N. Goodman, *Concurrency Control and Recovery in Database Systems*, Addison-Wesley, 1987 (authors' free edition), Section 5.2, pp. 147–150 (not read; unverified), for multiversion histories and one-copy serializability.

The statement and its proof are derived here.
