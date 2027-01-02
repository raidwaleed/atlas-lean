# Crash atomicity of write-ahead data journaling

Consider one transaction $T$ in [write-ahead data journaling](write-ahead-data-journaling.md) on a finite [asynchronous disk](the-asynchronous-disk-model-of-crash-hoare-logic.md). The journal $J$ is an ordered list of block addresses. The transaction has a natural-number identifier, a list of updates (possibly empty) and a list of journal slots. Each update specifies a home address, a block kind (data or metadata) and a new value of an arbitrary fixed type.

Addresses are natural numbers. Each allocated block holds a record: an empty record, block contents (kind and value), or a begin, payload or commit record. Reads and writes fail at unallocated or out-of-range addresses. A successful read returns the latest whole record, and a successful write replaces it, adding the displaced record to the block's finite history. A global sync clears all histories without changing the latest records. A crash preserves allocation, independently retains the latest or a historical record at each allocated block, and clears all histories.

Assume $T$ is **available** on the initial disk:

- The addresses in $J$ are pairwise distinct.
- The slots form a contiguous sublist of $J$ with exactly two more slots than updates: one for the begin record, one per update and one for the commit record, in that order.
- The home addresses are distinct and outside $J$; availability does not require them to be allocated or in range.
- In every possible crash outcome of the initial disk, each slot of $T$ reads as the empty record.

Assume also that the initial disk is synchronized (a sync leaves it unchanged) and that in every such crash outcome each address in $J$ outside the slots of $T$ also reads as the empty record.

Choose any prefix of the sequence of individual writes and syncs below, possibly empty or full, and suppose that the chosen prefix executes successfully on the initial disk:

1. Write the begin record to the first slot, then the payloads in update order to the successive slots, and sync.
2. Write the single commit record to the last slot and sync.
3. Checkpoint the updates in order by writing each one's kind and value to its home, then sync.
4. Clear the slots in order by writing empty records and sync.

The begin, payload and commit records carry the identifier of $T$, and each payload carries the whole update.

Starting from the disk left by that prefix, consider any finite sequence of interrupted recovery runs (possibly none) followed by one complete run. Each run starts with a crash and reads the resulting journal in order. The scan collects contiguous fragments consisting of a begin record, zero or more payloads and a commit, all with the same identifier. A new begin replaces any unfinished fragment; any other record that does not continue or complete it discards it. Require all journal reads to succeed, $J$ to have no repeated address and every home in every collected fragment to lie outside $J$.

Replay writes the recorded contents to the homes in scan order and, within each fragment, in payload order. In each interrupted run, choose any prefix of these writes, possibly empty or full, and suppose it succeeds without a sync. Require the final run to execute all its replay writes successfully and then sync. Replay leaves the journal records in place.

**Claim to establish.** For every such execution, after the final sync either all homes of $T$ give their initial read results or all give the new contents specified by $T$, including the block kinds. In both cases every other address outside $J$ gives its initial read result, including failure where applicable. The comparison does not include the journal.

## Proof sketch

(outline; not compared with the source's proof)

Consider the first crash.

- If the commit record is absent and clearing has not started, there is no complete fragment and no home write has occurred: every checkpoint write follows the sync in step 2.
- If the commit record survives before clearing starts, the first sync has already made the begin record and all payloads durable, so the scan finds the full transaction.
- Once clearing starts, the checkpoint is durable. If any slot of $T$ now reads empty, the scan either lacks an endpoint or discards the unfinished fragment at a gap. Otherwise the whole fragment remains.

No other fragment can appear: the rest of $J$ started with empty records and received no writes. The first crash clears the journal blocks' histories, and recovery never writes to those blocks, so every later scan sees the same records. If the scan finds $T$, the final replay writes every new block image regardless of any partial replay. Otherwise the homes still have their initial read results or the results of the durable checkpoint. Outside the journal, blocks not targeted by $T$ start synchronized and receive no writes.

In a journal that reuses slots and treats the commit record as certifying the payloads, the wait for the log writes in step 1 matters. Without a barrier, the begin record, one of two new block images and the commit can reach disk before the other image. A crash can then make recovery copy one new image and one stale image to their homes. This example concerns a reader that trusts those slots; in the model above the slots start empty and the scan rejects a gap.

## Remarks

The source's claims beyond the statement above.

In the data journaling protocol of Section 42.3, single-sector writes are atomic. In the sector implementation the commit fits in one atomic sector. A journal superblock may mark a transaction free only after its checkpoint is durable. Recovery replays committed, unfreed transactions in order; repeated redo of full images is idempotent.

Here idempotence concerns the resulting home contents after a complete replay of the same log in the same order: each new home value comes from the log, not from the previous home contents. At each replayed home the last image written there wins. This says nothing about unsynchronized write histories. The model above uses whole records and clears journal slots rather than marking transactions free in a superblock.

**Crash cases with a journal superblock.** This account is outside the formal statement. Consider one transaction $T$ updating a set of data or metadata blocks. First take the case with no earlier transactions to replay. The old state is the durable initial contents outside the journal. The new state replaces just the updated blocks by their new images.

Assume here that distinct home blocks, log records and the journal superblock occupy disjoint sets of sectors. The superblock is part of the journal. Recovery identifies the current records reliably: neither a stale commit nor a stale free mark applies to $T$. Log and home images may span several sectors. Writes succeed unless interrupted by a crash. A crash can lose unflushed writes but not durable data that have not been overwritten. For now suppose no other writes intervene.

1. **Journal write.** Write the transaction-begin block and the new block contents to the log, and wait for them to be durable.
2. **Journal commit.** Write the commit block to the log, and wait for it to be durable. The transaction is now committed.
3. **Checkpoint.** Write the new contents to their home locations.
4. **Free.** Only after all checkpoint writes are durable, mark the transaction free in the journal superblock. The mark need not be atomic. A torn mark may be treated as freed or unfreed on each restart, even differently on different restarts, provided it affects only this transaction. A lost mark does not suppress replay.

Recovery scans the journal and redoes, in commit order, every committed transaction not treated as freed, writing its logged block contents to their home locations. It skips transactions treated as freed even if their records have not been erased. Assume recovery leaves the log and marks intact, with the full images still available whenever replay is possible. For every crash point of the four steps above, including any finite number of further crashes during recovery, the state after a successful, durable recovery is either the old state or the new state.

(outline; not compared with the source's proof)

- **No commit on disk, before freeing.** Recovery skips the transaction. No home location has been written, because checkpointing starts only after step 2 completes. The state is the old one.
- **Commit on disk, not treated as freed.** The commit can survive even if the wait in step 2 has not returned. Step 1 made all the logged images durable. Recovery rewrites all of them to their home locations, so the state is the new one. A home block already written by the checkpoint is written again with the same contents.
- **Treated as freed.** By step 4 the checkpoint is durable, so the home locations already hold the new state. Even a partial replay after a torn free mark writes the same images over that checkpoint, so the next run may skip the transaction.
- **Crash during recovery.** Redo writes full block images and does not depend on the current contents of home locations. Repeating it is therefore idempotent, and recovery may simply run again, even after a partial block write.

**Earlier entries.** The same old-or-new claim also covers earlier committed transactions still awaiting replay under the following conditions. Compare with the state that successful recovery would leave without $T$, and with that state updated by $T$. Each run uses the same earlier entries due for replay at the first crash, in commit order and from intact images. Earlier checkpoint writes may be in flight at homes covered by that replay. Elsewhere assume the applicable initial or checkpoint value survives, with no other pending write that can change it. Once $T$ can be treated as freed, suppose none of those earlier entries writes to a home of $T$.

The waits guard against different failures. Without a barrier or flush between the log writes and the commit, the commit may reach disk first and recovery may copy invalid data from the log. Without the wait before checkpointing, some home writes may survive a crash that loses the commit, leaving a mixture that recovery skips.

## Sources

- R. H. Arpaci-Dusseau and A. C. Arpaci-Dusseau, *Operating Systems: Three Easy Pieces*, version 1.10, Chapter 42, "Crash Consistency: FSCK and Journaling", <https://pages.cs.wisc.edu/~remzi/OSTEP/file-journaling.pdf>: Section 42.3, the data journaling protocol with journal write, journal commit, checkpoint and free; recovery by redo logging; the safety of crashes during checkpointing; write barriers and the reordering hazard; and making the commit block a single 512-byte sector. The source argues informally; the case analysis above makes the argument explicit.
