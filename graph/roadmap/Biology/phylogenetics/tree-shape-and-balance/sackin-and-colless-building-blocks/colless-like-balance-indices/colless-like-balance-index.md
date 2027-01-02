# Colless-like balance index

Let $T$ be a finite rooted tree in which the children of each node are listed in some order, let $f : \mathbb N \to \mathbb R$ with the [$f$-size](f-size-of-a-rooted-tree.md) $\delta_f$, and let $D$ be a real-valued function on the finite sequences of real numbers, for example a [dissimilarity](dissimilarity-of-a-finite-sequence.md). For an internal node $v$, that is, a node with at least one child, let $v_1, \dots, v_k$ be its children in this order, and let $T_{v_i}$ be the subtree of $T$ with the root $v_i$. The *balance value* of $v$ is $\mathrm{bal}_{D,f}(v) = D\bigl(\delta_f(T_{v_1}), \dots, \delta_f(T_{v_k})\bigr)$, and the *Colless-like index* of $T$ is

$$C_{D,f}(T) = \sum_{v \in V_{int}(T)} \mathrm{bal}_{D,f}(v),$$

where $V_{int}(T)$ is the set of the internal nodes of $T$. It is $0$ for the tree with one node.

See [Fully symmetric rooted tree](fully-symmetric-rooted-tree.md) for the fully symmetric trees and [Sound Colless-like index](sound-colless-like-index.md) for soundness.

## Remarks

If $D$ is a dissimilarity, then $C_{D,f}(T)$ does not depend on the order in which the children are listed.

Mir, Rotger and Rosselló take a dissimilarity $D$, a function $f : \mathbb N \to \mathbb R_{\ge 0}$ and a tree $T$ without out-degree-1 nodes.

These remarks are not part of the definition.

## Sources

- A. Mir, L. Rotger and F. Rosselló, "Sound Colless-like balance indices for multifurcating trees", *PLoS ONE* 13(9) (2018) e0203401, Methods, Definition 4, Propositions 6–8, Definition 9, Lemma 10 and Propositions 16–17. <https://doi.org/10.1371/journal.pone.0203401> (PMC6155497)

The definition for all finite rooted trees, for functions $f$ with negative values and for every $D$ is introduced here.
