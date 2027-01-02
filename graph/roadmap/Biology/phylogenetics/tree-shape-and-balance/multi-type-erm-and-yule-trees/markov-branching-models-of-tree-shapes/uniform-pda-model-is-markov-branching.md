# The uniform (PDA) model is Markov branching

For $n\ge1$ let $t_n=(2n-3)!!$, with $t_1=1$. For a nonempty finite set $X$ of natural numbers, the uniform (PDA) model gives every [rooted binary tree](../../../../../Combinatorics/elementary-enumeration/counting-binary-phylogenetic-trees/rooted-binary-tree.md) $\tau$ with tips labelled by $X$ the mass

$$P^{\rm pda}_X(\tau)=\frac1{t_{|X|}}.$$

**Theorem.** The family $P^{\rm pda}$ is a [Markov branching model](markov-branching-model.md) with the splitting laws

$$q_n^{\rm pda}(i)=\frac12\binom ni\frac{t_i\,t_{n-i}}{t_n},\qquad n\ge2,\quad 1\le i\le n-1.$$

See [Schröder's count of rooted binary phylogenetic trees](../../../../../Combinatorics/elementary-enumeration/counting-binary-phylogenetic-trees/nat-card-rooted-binary-tree.md) for the number $t_{|X|}$ of these trees, [The Yule–Harding (ERM) model is Markov branching](yule-harding-erm-model-is-markov-branching.md) for another model, and [Limit of the splitting laws of the uniform (PDA) model](limit-of-the-splitting-laws-of-the-uniform-pda-model.md) for large $n$.

## Sources

- Amaury Lambert, "Probabilistic Models for the (sub)Tree(s) of Life", arXiv:1603.03705: Proposition 2.5 ($t_n=(2n-3)!!$) and Theorem 4.4 (PDA and ERM as Markov branching models). <https://doi.org/10.48550/arXiv.1603.03705> Published version: Brazilian Journal of Probability and Statistics 2017, 31(3) 415-475, <https://doi.org/10.1214/16-BJPS320>.
