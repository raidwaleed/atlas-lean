# Crash atomicity of write-ahead data journaling

Consider one transaction $T$ in [write-ahead data journaling](write-ahead-data-journaling.md) on a finite [asynchronous disk](the-asynchronous-disk-model-of-crash-hoare-logic.md). The journal $J$ is an ordered list of block addresses. The transaction has a natural-number identifier, a list of updates (possibly empty) and a list of journal slots. Each update specifies a home address, a block kind (data or metadata) and a new value of an arbitrary fixed type.

Addresses are natural numbers. Each allocated block holds a record: an empty record, block contents (kind and value), or a begin, payload or commit record. Reads and writes fail at unallocated or out-of-range addresses. A successful read returns the latest whole record, and a successful write replaces it, adding the displaced record to the block's finite history. A global sync clears all histories without changing the latest records. A crash preserves allocation, independently retains the latest or a historical record at each allocated block, and clears all histories.

Assume $T$ is **available** on the initial disk:

- The addresses in $J$ are pairwise distinct.
- The slots form a contiguous sublist of $J$ with exactly two more slots than updates: one for the begin record, one per update and one for the commit record, in that order.
- The home addresses are distinct and outside $J$; availability does not require them to be allocated or in range.
- In every possible crash outcome of the initial disk, each slot of $T$ reads as the empty record.

Assume also that the initial disk is synchronized (a sync leaves it unchanged) and that in every such crash outcome each address in $J$ outside the slots of $T$ also reads as the empty record.

Choose any prefix of the following program, possibly empty or full, and suppose that the chosen prefix executes successfully on the initial disk:

1. Write the begin record to the first slot, then the payloads in update order to the successive slots, and sync.
2. Write the single commit record to the last slot and sync.
3. Checkpoint the updates in order by writing each one's kind and value to its home, then sync.
4. Clear the slots in order by writing empty records and sync.

The begin, payload and commit records carry the identifier of $T$, and each payload carries the whole update.

Starting from the disk left by that prefix, consider any finite sequence of interrupted recovery runs (possibly none) followed by one complete run. Each run starts with a crash and reads the resulting journal in order. The scan collects contiguous fragments consisting of a begin record, zero or more payloads and a commit, all with the same identifier. A new begin replaces any unfinished fragment; any other record that does not continue or complete it discards it. Require all journal reads to succeed, $J$ to have no repeated address and every home in every collected fragment to lie outside $J$.

Replay writes the recorded contents to the homes in scan order and, within each fragment, in payload order. In each interrupted run, choose any prefix of these writes, possibly empty or full, and suppose it succeeds without a sync. Require the final run to execute all its replay writes successfully and then sync. Replay leaves the journal records in place.

**Claim to establish.** For every such execution, after the final sync either all homes of $T$ give their initial read results or all give the new contents specified by $T$, including the block kinds. In both cases every other address outside $J$ gives its initial read result, including failure where applicable. The comparison does not include the journal.

## Proof sketch

Consider the first crash.

- If the commit record is absent and clearing has not started, there is no complete fragment and no home write has occurred.
- If the commit record survives before clearing starts, the first sync has already made the begin record and all payloads durable, so the scan finds the full transaction.
- Once clearing starts, the checkpoint is durable. If any slot of $T$ now reads empty, the scan either lacks an endpoint or discards the unfinished fragment at a gap. Otherwise the whole fragment remains.

No other fragment can appear: the rest of $J$ started with empty records and received no writes. The first crash clears the journal blocks' histories, and recovery never writes to those blocks, so every later scan sees the same records. If the scan finds $T$, the final replay writes every new block image regardless of any partial replay. Otherwise the homes still have their initial read results or the results of the durable checkpoint. Outside the journal, blocks not targeted by $T$ start synchronized and receive no writes.

In a journal that reuses slots and treats the commit record as certifying the payloads, the first wait matters. Without a barrier, the begin record, one of two new block images and the commit can reach disk before the other image. A crash can then make recovery copy one new image and one stale image to their homes. This example concerns a reader that trusts those slots; in the model above the slots start empty and the scan rejects a gap.

## Remarks

The source's claims beyond the statement above.

In the data journaling protocol of Section 42.3, single-sector writes are atomic. In the sector implementation the commit fits in one atomic sector. A journal superblock may mark a transaction free only after its checkpoint is durable. Recovery replays committed, unfreed transactions in order; repeated redo of full images is idempotent. Here idempotence concerns the resulting home contents after a complete replay of the same log in the same order: each new home value comes from the log, not from the previous home contents. The model above uses whole records and clears journal slots rather than marking transactions free in a superblock.

## Sources

- R. H. Arpaci-Dusseau and A. C. Arpaci-Dusseau, *Operating Systems: Three Easy Pieces*, version 1.10, Chapter 42, "Crash Consistency: FSCK and Journaling", <https://pages.cs.wisc.edu/~remzi/OSTEP/file-journaling.pdf>: Section 42.3, the data journaling protocol with journal write, journal commit, checkpoint and free; recovery by redo logging; the safety of crashes during checkpointing; write barriers and the reordering hazard; and making the commit block a single 512-byte sector. The source argues informally; the case analysis above makes the argument explicit.
