# The BD score is the sequential prediction product

**The BD score is the sequential prediction product** of the data: let $V$ be a finite set of
variables with finite value sets, and let $D$ be a finite list of cases, each assigning a value
to every variable. For each $v \in V$, let $\mathrm{Pa}(v) \subseteq V$ be its parents and
$\alpha_v$ give a real hyperparameter for each configuration of the family
$\{v\} \cup \mathrm{Pa}(v)$. The [sequential Pólya–Dirichlet product](seq-prob.md) of $D$
equals the [BD score](bd-score.md) of $\mathrm{Pa}$ for the same data and hyperparameters
(hence it does not depend on the order of the cases). This identity holds for all real
hyperparameters, with division by $0$ defined to give $0$ and empty products equal to $1$.

The identity does not assert normalization. For positive hyperparameters, each denominator
in the prediction factor for a case is positive, but this does not guarantee a probability
distribution. With cyclic parent maps, the prediction factors need not sum to one over all
next cases after a given history, nor need the products sum to one over all lists of a
fixed positive length.
