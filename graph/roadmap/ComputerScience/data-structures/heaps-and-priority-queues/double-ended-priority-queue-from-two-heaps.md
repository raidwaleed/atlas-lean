# Double-ended priority queues from two heaps with cross-pointers

**The heaps.** Suppose that for every totally ordered set of keys there is a heap structure with the following operations, on a machine in which following or writing a pointer costs one unit. A heap holds finitely many items; each item has a key and one further field for a pointer, which belongs to the user and which the heap operations do not change as long as the item is in the heap, and different items may have equal keys.

- Create an empty heap, in constant time.
- Insert an item with a given key; the operation returns a *handle*, a pointer to the item that stays valid until the item is deleted.
- Find the minimum: return the handle of an item with the smallest key, or report that the heap is empty.
- Delete the item with a given handle.

Suppose that there is a potential with values in $[0, \infty)$, equal to $0$ for an empty heap that was just created and not changed by writing into the pointer fields of items, such that, on a heap with $n$ items before the operation, insertion, finding the minimum and deletion have [amortized cost](../amortized-persistent-and-concurrent-structures/amortized-analysis/amortized-cost.md) at most $I(n)$, $F(n)$ and $D(n)$. Here $I, F, D \colon \mathbb{N} \to [0, \infty)$ are functions that do not depend on the ordered set.

**The double-ended queue.** For a multiset of elements with keys in a totally ordered set $K$, keep a heap $H_1$ for the order of $K$ and a heap $H_2$ for the reversed order. Every element has one item in $H_1$ and one item in $H_2$, and each of the two items stores the handle of the other one.

Then there is a constant $c$ such that this structure supports the following operations with the following amortized costs, for the sum of the potentials of $H_1$ and $H_2$, on $n$ elements before the operation:

- inserting an element: at most $2 I(n) + c$;
- finding an element with the smallest key, or finding one with the largest key: at most $F(n) + c$;
- deleting an element with the smallest key, or deleting one with the largest key: at most $F(n) + 2 D(n) + c$.

If there is no element, the last four operations report this.

## Expansion

To insert an element, insert an item with its key into each heap and store each of the two handles in the other item. The smallest key is found in $H_1$, and the largest key in $H_2$, as it is the smallest one for the reversed order. To delete an element with the smallest key, find its item in $H_1$, read there the handle of its item in $H_2$, and delete both items. The amortized costs of the operations on the two heaps add up, as the potential is the sum of the two potentials, and a bounded number of pointer operations is added. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Chong and Sahni for the construction of a double-ended priority queue from a min-heap and a max-heap with pointers between corresponding elements, compare the statement with it, in particular the operations that the heaps have to support, and give the place.

## Depends on

- [Amortized cost of an operation](../amortized-persistent-and-concurrent-structures/amortized-analysis/amortized-cost.md)

## Proof depends on

None.

## Related topics

- [Rank bound and amortized costs of Fibonacci heaps](fibonacci-heap/rank-bound-and-amortized-costs-of-fibonacci-heaps.md)
- [Brodal–Lagogiannis–Tarjan: strict Fibonacci heaps](strict-fibonacci-heaps.md)

## Sources

- K.-R. Chong and S. Sahni, "Correspondence-based data structures for double-ended priority queues", *ACM Journal of Experimental Algorithmics* 5 (2000) (not read; unverified).
