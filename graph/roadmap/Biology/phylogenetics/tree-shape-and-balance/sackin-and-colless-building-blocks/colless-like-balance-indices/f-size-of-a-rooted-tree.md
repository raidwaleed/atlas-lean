# The f-size of a rooted tree

Let $T$ be a finite (unlabeled) rooted tree, possibly multifurcating, and let $f : \mathbb N \to \mathbb R$. The *$f$-size* of $T$ is

$$\delta_f(T) = \sum_{v \in V(T)} f(\deg(v)),$$

where $V(T)$ is the set of the nodes of $T$ and $\deg(v)$ is the out-degree of $v$, its number of children. It satisfies $\delta_f(T_1 \star \cdots \star T_k) = \delta_f(T_1) + \cdots + \delta_f(T_k) + f(k)$ for the tree whose root has subtrees $T_1, \dots, T_k$, where $k \ge 0$; for $k = 0$ this is the tree with one node, and its $f$-size is $f(0)$.

See [Numbers of leaves and nodes as f-sizes](numbers-of-leaves-and-nodes-as-f-sizes.md).

## Remarks

Mir, Rotger and Rosselló take $T$ in the set $\mathcal T^*$ of the finite rooted trees without out-degree-1 nodes, and $f : \mathbb N \to \mathbb R_{\ge 0}$. This is not part of the definition.

## Sources

- A. Mir, L. Rotger and F. Rosselló, "Sound Colless-like balance indices for multifurcating trees", *PLoS ONE* 13(9) (2018) e0203401, Methods, Definition 4, Propositions 6–8, Definition 9, Lemma 10 and Propositions 16–17. <https://doi.org/10.1371/journal.pone.0203401> (PMC6155497)

The definition for all finite rooted trees and for functions with negative values is introduced here.
