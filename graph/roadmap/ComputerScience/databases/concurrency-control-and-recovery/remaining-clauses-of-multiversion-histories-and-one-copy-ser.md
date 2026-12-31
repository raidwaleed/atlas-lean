# Multiversion histories and one-copy serializability

This node extends the model of multiversion histories, in which a version function assigns to each read the write
whose version it returns (or the initial version), with the following definitions.

## Expansion

The three clauses of this node have pages:

1. **Snapshot-isolation timestamps.** [Snapshot isolation with first-committer-wins](snapshot-isolation-model.md) specifies start and commit timestamps in the snapshot-isolation model, separately from the commit and abort events of a general multiversion history.
2. **Comparison with the monoversion image.** [One-copy serializability and view serializability of the monoversion image are incomparable](view-and-multiversion-serializability/one-copy-serializability-and-the-monoversion-image.md), with an example in each direction.
3. **Single-version embedding.** [Single-version embedding of a schedule](view-and-multiversion-serializability/single-version-embedding-of-a-schedule.md) defines the embedding, and [View serializability and one-copy serializability of the single-version embedding](view-and-multiversion-serializability/view-serializability-and-one-copy-serializability-of-the-embedding.md) compares the two criteria, including the example $r_1[x]\,w_2[x]\,w_1[x]$ and the agreement when the serial witness starts with the initializing transaction and preserves the last writer of each item.

It remains to compare the pages of clauses 2 and 3 with Section 5.2 of the book of Bernstein, Hadzilacos and Goodman.

## Depends on

- [Multiversion histories with commit and abort events](multiversion-history-with-terminal-events.md)
- [Monoversion image of a multiversion history](monoversion-image.md)
- [One-copy serializability of multiversion histories](one-copy-serializability.md)

## Proof depends on

- [Serial single-version witnesses for one-copy serializability](one-copy-serializability-single-version.md)
- [One-copy serializability and view serializability of the monoversion image are incomparable](view-and-multiversion-serializability/one-copy-serializability-and-the-monoversion-image.md)
- [Single-version embedding of a schedule](view-and-multiversion-serializability/single-version-embedding-of-a-schedule.md)
- [View serializability and one-copy serializability of the single-version embedding](view-and-multiversion-serializability/view-serializability-and-one-copy-serializability-of-the-embedding.md)

## Sources

- P. A. Bernstein, V. Hadzilacos and N. Goodman, *Concurrency Control and Recovery in Database Systems*, Addison-Wesley, 1987 (authors' free edition), Section 5.2: multiversion histories and translation functions (p. 147), equivalence by reads-from with final writes dropped and Proposition 5.1 (p. 148), one-copy serial and 1SR histories and Theorem 5.3 (p. 150). <https://www.microsoft.com/en-us/research/wp-content/uploads/2016/05/chapter5.pdf>
- A. Fekete, D. Liarokapis, E. O'Neil, P. O'Neil and D. Shasha, *Making snapshot isolation serializable*, ACM TODS 30(2), 2005, Section 1.1 (versioned histories, pp. 494–495). <https://cs.nyu.edu/~shasha/papers/serializablesnap>
- A Critique of ANSI SQL Isolation Levels (Berenson, Bernstein, Gray, Melton, O'Neil, O'Neil), SIGMOD 1995, Section 4.2 (snapshot isolation with start and commit timestamps). <https://courses.cs.duke.edu/compsci516/cps216/spring03/papers/berenson-etal-1995.pdf>
