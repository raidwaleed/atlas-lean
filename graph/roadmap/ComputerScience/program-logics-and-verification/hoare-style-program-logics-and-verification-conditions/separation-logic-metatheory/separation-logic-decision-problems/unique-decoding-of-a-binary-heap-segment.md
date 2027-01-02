# Unique decoding of a binary heap segment

Fix distinct variables $x,y,\hat 0,\hat 1$ and a [structure](progressing-connected-established-entailment.md)
$(s,h)$ with two fields per cell. Suppose the store $s$ is defined on all four variables and
$s(\hat 0)\ne s(\hat 1)$.

Let $u$ and $v$ be nonempty binary words. If $(s,h)$ [encodes](heap-segment-encoding-a-binary-word.md)
both $u$ and $v$ from $x$ to $y$, using the whole heap in each case, then $u=v$.
The endpoint $s(y)$ may be an allocated address, including $s(x)$.

## Depends on

- [Progressing, connected and established entailment problems](progressing-connected-established-entailment.md), for stores and heaps.
- [Heap segment encoding a binary word](heap-segment-encoding-a-binary-word.md)

## Proof depends on

None.

## Expansion

A more general decoding problem asks for uniqueness of the word and endpoint of a walk of
prescribed length from a fixed address, with distinct letter locations but no requirement
that the walk exhaust the heap.

## Sources

The lemma is derived here from the conventions of [Heap segment encoding a binary word](heap-segment-encoding-a-binary-word.md).
