# Tango trees

Let $P$ be a binary tree with keys in $[n]$, $n\ge1$, and take its [preferred paths](is-preferred-path.md) after a given sequence of accesses.

**Auxiliary trees.** An *auxiliary tree* of a preferred path is a [valid red-black tree](../../binary-search-trees-and-balanced-trees/red-black-tree/valid.md), ordered by keys, whose keys are exactly the keys on the path. It is augmented at every node with a depth and with the minimum and maximum of the stored depths in its subtree within the auxiliary tree. Each stored depth is the length of the path from the root of $P$ to a node with that key; if $P$ is a [reference tree](is-reference-tree.md), this is the depth of the key in $P$.

**Tango trees.** A *tango tree* for $P$ after these accesses is a single BST on $[n]$, containing each key exactly once. Each node also carries a color, the three depths, and a mark that says whether it is the root of an auxiliary tree. The root of the BST is marked, and the following hold.

1. Cut above its marked nodes, the BST falls into auxiliary trees of preferred paths of $P$. The auxiliary tree that contains the root is that of the preferred path through the root of $P$.
2. Call a preferred path $Q'$ a *child path* of a preferred path $Q$ if the first node of $Q'$ is a child in $P$ of a node of $Q$; then $Q$ is the *parent path* of $Q'$. The auxiliary trees that hang directly below the auxiliary tree of $Q$ are those of the child paths of $Q$, one for each child path.

## Remarks

The source's claims beyond the statement above.

In a tango tree each preferred path of $P$ is represented by one auxiliary tree. The order of the keys fixes the place where it hangs: below the node of the auxiliary tree of its parent path at which a search for its keys leaves.

In the access procedure the tree $P$ is the reference tree of the page [Preferred children and preferred paths](preferred-paths.md). An access to $x$ walks down, and every time the preferred child of some node of $P$ changes, it *cuts* off the old preferred suffix of the corresponding auxiliary tree at a depth, if there is one, and *joins* it with the auxiliary tree of the new suffix, if there is one, using red-black split and concatenate operations.

## Sources

- Erik D. Demaine, Dion Harmon, John Iacono, Mihai Pătraşcu, "Dynamic Optimality—Almost", SIAM Journal on Computing 37(1) (2007); FOCS (2004).
