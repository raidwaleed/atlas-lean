# Markov branching model

For a nonempty finite set $X$ of natural numbers, let $\mathbb T_X$ be the set of [rooted binary trees](../../../../../Combinatorics/elementary-enumeration/counting-binary-phylogenetic-trees/rooted-binary-tree.md) with tips labelled by $X$. If $A$ and $B$ are disjoint nonempty finite sets of natural numbers, $\tau'\in\mathbb T_A$ and $\tau''\in\mathbb T_B$, let $\tau'\oplus\tau''\in\mathbb T_{A\cup B}$ be the tree whose two subtrees at the root are $\tau'$ and $\tau''$.

Let $P=(P_X)$ be a family of probability laws, $P_X$ on $\mathbb T_X$, one for each nonempty finite set $X$ of natural numbers. For every $n\ge2$ let $q_n$ be a probability law on $\{1,\dots,n-1\}$ with $q_n(i)=q_n(n-i)$. Then $P$ is called a *Markov branching model* with *splitting laws* $(q_n)_{n\ge2}$ when

$$P_{A\cup B}(\tau'\oplus\tau'')=\frac{2\,q_n(i)}{\binom ni}\,P_A(\tau')\,P_B(\tau''),\qquad n=|A|+|B|,\quad i=|A|,$$

for all disjoint nonempty finite sets $A$ and $B$ of natural numbers, all $\tau'\in\mathbb T_A$ and all $\tau''\in\mathbb T_B$.

See [Sampling consistency of tree-shape models](sampling-consistency-of-tree-shape-models.md) for the deletion of a tip, [The uniform (PDA) model is Markov branching](uniform-pda-model-is-markov-branching.md) and [The Yule–Harding (ERM) model is Markov branching](yule-harding-erm-model-is-markov-branching.md) for two examples, and [Sampling-consistent Markov branching models](sampling-consistent-markov-branching-models.md) for the form of the splitting laws under sampling consistency.

## Remarks

Every $\tau\in\mathbb T_X$ with $|X|\ge2$ splits at the root as $\tau=\tau'\oplus\tau''$, where $\tau'\in\mathbb T_A$ and $\tau''\in\mathbb T_B$ for two disjoint nonempty sets $A$ and $B$ with $A\cup B=X$, so that $\tau'$ carries $|A|$ tips. This is not part of the definition.

## Sources

- Amaury Lambert, "Probabilistic Models for the (sub)Tree(s) of Life", arXiv:1603.03705: Definition 4.1 (Markov branching models). <https://doi.org/10.48550/arXiv.1603.03705> Published version: Brazilian Journal of Probability and Statistics 2017, 31(3) 415-475, <https://doi.org/10.1214/16-BJPS320>.
