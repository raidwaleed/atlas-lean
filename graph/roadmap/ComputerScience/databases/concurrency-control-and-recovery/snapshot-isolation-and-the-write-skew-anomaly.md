# Snapshot isolation and the write-skew anomaly

This node collects a versioned model of snapshot isolation and its relation to the named anomalies.

## Remarks

**Write skew.** The versioned history $r_1[x_0]\,r_1[y_0]\,r_2[x_0]\,r_2[y_0]\,w_1[x_1]\,w_2[y_2]\,c_1\,c_2$, in
   which the concurrent transactions $T_1$ and $T_2$ both read $x$ and $y$ from the initial snapshot, is admitted
   by snapshot isolation and is not one-copy serializable: in either serial order one transaction would read the
   other's write. If each transaction alone preserves a constraint such as $x + y \ge 0$, the combined writes can
   violate it.

## Expansion

State and prove lost-update prevention as a separate result under first-committer-wins, using Berenson et al., Sections 4.1–4.2. Specify which transactions must commit: the loss of a committed update is distinct from the bare P4 operation pattern, which can contain a tentative write by a transaction that aborts.

The statement to prove, in the [model with first-committer-wins](snapshot-isolation-model.md): let $U$ and $T$ be distinct transactions that both commit and both write an item $x$, with commit timestamps $c_U<c_T$. Then $c_U<s_T$, where $s_T$ is the start timestamp of $T$. So if $T$ reads $x$ before its own first write to $x$, it reads the last version of $x$ that was committed before $T$ commits. No committed update of $x$ is then overwritten on the basis of an older version.

## Depends on


- [Operation of a schedule](../conflict-serializability/op.md)
- [Multiversion histories and one-copy serializability](remaining-clauses-of-multiversion-histories-and-one-copy-ser.md)
- [Snapshot isolation with first-committer-wins](snapshot-isolation-model.md)

## Proof depends on

- [Snapshot isolation excludes dirty reads](snapshot-isolation-no-dirty-reads.md)
- [Snapshot isolation excludes fuzzy rereads](snapshot-isolation-no-fuzzy-reads.md)
- [A write-skew history under snapshot isolation](snapshot-isolation-write-skew-witness.md)

## Sources

- A Critique of ANSI SQL Isolation Levels (Berenson, Bernstein, Gray, Melton, O'Neil, O'Neil), SIGMOD 1995, Section 4.2 (snapshot isolation, first-committer-wins, the write-skew history H5) and Table 4 (anomalies possible under each isolation type). <https://courses.cs.duke.edu/compsci516/cps216/spring03/papers/berenson-etal-1995.pdf>
- A. Fekete, D. Liarokapis, E. O'Neil, P. O'Neil and D. Shasha, *Making snapshot isolation serializable*, ACM TODS 30(2), 2005, Section 1.1 and Definition 1.1 (p. 495). <https://cs.nyu.edu/~shasha/papers/serializablesnap>
