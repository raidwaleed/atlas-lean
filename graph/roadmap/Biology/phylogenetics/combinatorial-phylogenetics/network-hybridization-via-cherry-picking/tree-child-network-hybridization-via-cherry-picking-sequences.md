# Tree-child network hybridization via cherry-picking sequences

**Networks.** A *network* with root $\rho$ is a finite directed acyclic graph without parallel arcs in which $\rho$ has no parent and exactly one child, and every other vertex is a *leaf* (one parent, no child), a *tree node* (one parent, two children) or a *reticulation* (at least two parents, one child). The leaves are named by their taxa. The *one-leaf tree* on $x$ is the single arc from $\rho$ to $x$. All networks of a statement have the same root. A network is *tree-child* if every tree node and every reticulation has a child that is not a reticulation. Its *reticulation number* $r(N)$ is the number of arcs into reticulations minus the number of reticulations.

**Reducing pairs.** Two distinct leaves $x,y$ form a *cherry* if they have the same parent. They form the *reticulated cherry* $(x,y)$ if the parent of $x$ is a reticulation and the parent of $y$ is a parent of that reticulation. To *suppress* a vertex with one parent and one child is to delete it and to join its parent to its child. Reducing a network by $(x,y)$ means: for a cherry, remove $x$ with its arc and suppress the common parent; for a reticulated cherry, delete the arc from the parent of $y$ to the parent of $x$ and suppress either of these two vertices if it is left with one parent and one child; otherwise, change nothing. A sequence of pairs reduces a network by its pairs in order.

**Sequences.** A *tree-child sequence* is a finite, possibly empty sequence $S=(x_1,y_1)\cdots(x_s,y_s)$ of pairs of distinct taxa such that every $y_i$ equals $x_j$ for some $j>i$ or equals $y_s$, and no $x_i$ equals $y_j$ for some $j>i$. It is a sequence *on* $X$ if all its entries lie in $X$. Its weight is $w(S)=|S|-|X|+1$, where $|S|=s$ is the number of pairs.

**Display.** A network $M$ *displays* a network $N$ if $N$ is obtained from $M$ as follows. First delete arcs into reticulations, remove vertices without children that are not leaves of $N$, and suppress vertices other than the root with one parent and one child, any number of times and in any order, until the result is a network with the leaves of $N$. Then contract arcs that do not start at the root and do not end at a leaf. Finally rename the vertices other than the root and the leaves.

**Theorem.** Let $X$ be a finite set of taxa.

1. Let all networks have their vertices in a fixed infinite set, and let $\mathcal N$ be a nonempty finite set of tree-child networks with leaf set $X$. Some tree-child network with leaf set $X$ displays every network of $\mathcal N$ if and only if there are a tree-child sequence $S$ on $X$ and a taxon $x$ such that $S$ reduces every network of $\mathcal N$ to the one-leaf tree on $x$. Moreover, for every integer $k\ge0$, some tree-child network $M$ with leaf set $X$ and $r(M)\le k$ displays every network of $\mathcal N$ if and only if some such sequence has $w(S)\le k$.
2. If $(x,y)$ is a reticulated cherry of a tree-child network $N$, then every tree-child sequence that reduces $N$ to a one-leaf tree contains the pair $(x,y)$. If $N_1$ and $N_2$ are tree-child networks with leaf set $X$, and $(x,y)$ is a reticulated cherry of $N_1$ and $(y,x)$ one of $N_2$, then no tree-child network with leaf set $X$ displays both.
3. Consider a random-access machine whose accumulator and registers hold natural numbers, with the instructions load, store, add, subtract (truncated at $0$), jump, jump if zero and halt, and with immediate, direct and indirect operands; each executed instruction is one step. There are one program and constants $C,d$ such that the following holds for every nonempty list of $n$ tree-child networks with leaf set $X$ whose vertices are natural numbers, each given by a list of its arcs in which arcs may be repeated, and for every integer $k\ge0$. Let $m$ be the total length of these lists. The input words are $\rho$, $k$, $n$ and then, for each network, the length of its list and the two endpoints of each listed arc. They stand in the registers $0,1,\ldots$, and the accumulator and the other registers start at $0$. The program halts within

$$
C\,(8k)^k\,(|X|+n+m+1)^d
$$

steps, where $0^0=1$. If some tree-child network with leaf set $X$ and reticulation number at most $k$ displays all $n$ networks, it ends with accumulator $1$ and gives such a network: register $0$ holds the number of words that follow in the next registers, and these words are the number of arcs of the network and the two endpoints of each arc, each arc listed once. Otherwise it ends with accumulator $0$.

## Remarks

- **Tree-child Network Hybridization** is the problem of finding, for a given set $\mathcal N$, a tree-child network with leaf set $X$ and least reticulation number $h_{\mathrm{tc}}(\mathcal N)$ that displays all of $\mathcal N$. If a displaying network exists, item 1 says that $h_{\mathrm{tc}}(\mathcal N)$ is the least weight of a tree-child sequence on $X$ that reduces every network of $\mathcal N$ to the same one-leaf tree. Such a weight is never negative: each of the $|X|-1$ taxa that disappear is removed by a pair of which it is the first entry, so $|S|\ge|X|-1$.
- Item 1 holds for infinite sets $\mathcal N$ of tree-child networks with leaf set $X$ as well.
- A displaying network may also have further taxa, which are removed when it displays a network. If such networks are admitted, the least reticulation number is still defined whenever some tree-child network displays all of $\mathcal N$, but items 1 and 2 fail in general.
- Item 3 says that the problem is fixed-parameter tractable in $k$.
- A reticulation with $j$ parents contributes $j-1$ to $r(N)$.
- Cherries and reticulated cherries are called *reducible pairs*.
- Networks need not be binary. The definitions also apply to networks whose root may have several children and whose tree nodes have two or more children. Then, in a tree-child network, the root too must have a child that is not a reticulation; the common parent of a cherry is suppressed only if it is left with one parent and one child; and in the definition of displaying, arcs that start at the root may be contracted as well. The theorem is for the networks defined at the top of this page.
- Item 1 also holds for the networks of the previous remark, whose tree nodes may have more than two children, if in the definition of displaying an arc is contracted only when this makes no two arcs parallel and no directed cycle. If arcs that become parallel are merged into one, it fails in general for them. Item 2 fails in general for such networks. Whether item 3 extends to them is not established here.

These remarks are not part of the formal statement.

## Proof sketch

(outline; not compared with the source's proof)

For a tree-child sequence on $X$ that reduces the networks of $\mathcal N$ as in item 1, the network built by adding its pairs in reverse order is tree-child, its reticulation number is the weight of the sequence, and it displays every network of $\mathcal N$. Conversely, a tree-child network $M$ with leaf set $X$ is reduced to a one-leaf tree by a tree-child sequence on $X$ of weight $r(M)$, and this sequence also reduces every network with leaf set $X$ that $M$ displays to the same one-leaf tree; this gives item 1. The algorithm branches on reducible pairs $(x,y)$ whose second entry has not been a first entry before: among these, pairs that are reducible in every network still containing $x$ ("trivial pairs") can be reduced first without loss, and once none remain, on the way to a solution of weight at most $k$, the total number of pairs to branch on across $\mathcal N$ is at most $8k$ (extending the bound of $4k$ cherries for sets of trees). Each branching step picks one of at most $8k$ pairs and increases the weight, so the search tree has at most $(8k)^k$ leaves.

(derived here from the prerequisites; not the source's proof)

For item 2, let $q$ be the parent of $y$ and $p$ the parent of $x$. The children of $q$ are $p$ and $y$. As long as the arc from $q$ to $p$ is there, no pair with first entry $y$ changes the network, and this arc is deleted by the pair $(x,y)$ alone. If the other arcs into $p$ are deleted before that, by pairs with first entry $x$, then $p$ is suppressed and $x,y$ become a cherry with parent $q$. At the end only one leaf is left, so this cherry has to be reduced by $(x,y)$ or $(y,x)$, and the second is excluded because $x$ was the first entry of an earlier pair. If a tree-child network with leaf set $X$ displayed both $N_1$ and $N_2$, a tree-child sequence that reduces it to a one-leaf tree would reduce both. It would therefore contain $(x,y)$ and $(y,x)$, and the later of the two would have as second entry the first entry of the earlier one.

For item 3, a search builds the sequence pair by pair. It uses only pairs that are reducible in some network and whose second entry has not been a first entry before. Call the number of pairs after which the first entry is still a leaf of some network the weight so far; at the end of a successful search it is $w(S)$. Pairs that are reducible in every network that still contains the first entry are reduced first. When no such pair is left and the networks are not all the same one-leaf tree, the search branches on the other pairs. Each of them raises the weight so far by one, because its first entry stays in some network. A branch ends without a solution when its weight so far would exceed $k$, when no pair is left, or when there are more than $8k$ pairs to branch on, which does not happen on the way to a solution of weight at most $k$, by the bound $8k$ of the cited article. So a branch has at most $k$ branchings, into at most $8k$ pairs each, which gives at most $(8k)^k$ leaves.

## Sources

- Remie Janssen, Mark Jones, Yukihiro Murakami, "Combining Networks using Cherry Picking Sequences", arXiv:1912.03999 (2019), Definitions 1–7, Lemmas 3–5 and 10, Theorem 1, <https://doi.org/10.48550/arXiv.1912.03999>.

## Related topics

- [Fixed-parameter algorithm for the tree-child hybridization number of many trees](../tree-child-hybridization-number/fixed-parameter-algorithm-for-the-tree-child-hybridization-number.md): the same question for a list of binary trees.
