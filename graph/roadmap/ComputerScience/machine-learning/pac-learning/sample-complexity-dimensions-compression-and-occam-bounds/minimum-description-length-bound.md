# Minimum description length bound

Let $\mathcal{H}$ be a countable hypothesis class with a prefix-free description language
$d : \mathcal{H} \to \{0,1\}^*$, write $|h|$ for the length of $d(h)$, and let the loss take values in
$[0,1]$. For every $m$ and $\delta \in (0,1)$, with probability at least $1-\delta$ over $S \sim
\mathcal{D}^m$, for all $h \in \mathcal{H}$,

$$L_\mathcal{D}(h) \le L_S(h) + \sqrt{\frac{|h| + \ln(2/\delta)}{2m}}.$$


## Depends on

None.

## Proof depends on

- [Two-sided Hoeffding inequality for averages of bounded variables](../../../../Probability/concentration-inequalities/hoeffding-s-inequality/measure-real-abs-avg-sub-ge-le.md)
- [Uniform convergence property and eps-representative samples](../agnostic-pac-learning-and-uniform-convergence/uniform-convergence-property-and-eps-representative-samples.md)
- [Kraft's inequality for a prefix-free set of binary strings](../../../../InformationTheory/source-coding/kraft-mcmillan-inequality/kraft-inequality-for-a-prefix-free-set-of-strings.md)
- [Nonuniform learnability and structural risk minimization](nonuniform-learnability-and-structural-risk-minimization.md)
- [Uniform convergence for a singleton class](../agnostic-pac-learning-and-uniform-convergence/uniform-convergence-for-a-singleton-class.md)
- [Uniform deviation for a finite class](../../generalization-bounds-and-concentration/finite-class-uniform-deviation.md)
- [Agnostic PAC learning of a finite class](agnostic-finite-class/agnostic-finite-class-is-paclearner.md)

## Sources

- S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning: From Theory to Algorithms*, Cambridge University Press, 2014 (author copy), Theorem 7.7. <https://www.cs.huji.ac.il/~shais/UnderstandingMachineLearning/understanding-machine-learning-theory-algorithms.pdf>
- Author copy of Shalev-Shwartz and Ben-David (2014), `understanding-machine-learning-theory-algorithms.pdf`, SHA-256 5ad0c69c922e47e423f6b469e8cfbaf07beae6933185af746b670911a8d163f2, read; the step locators follow its printed pages.
