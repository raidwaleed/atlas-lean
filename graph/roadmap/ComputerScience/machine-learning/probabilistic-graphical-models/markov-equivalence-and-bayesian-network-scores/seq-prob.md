# Sequential Pólya–Dirichlet product of the data

Let $V$ be a finite set of variables with finite value sets. For each $v \in V$, let
$\mathrm{Pa}(v) \subseteq V$ be its parents and $\alpha_v$ give a real hyperparameter for
each configuration of the family $\{v\} \cup \mathrm{Pa}(v)$. A case assigns a value to each
variable. The sequential Pólya–Dirichlet product of a finite list of cases $D$ is its
[product after the empty list of prior cases](seq-prob-after.md): each case contributes
its [prediction factor](predictive.md) given the cases before it. The empty list has
product $1$, and division by $0$ in a prediction factor gives $0$.

The definition does not impose normalization. With cyclic parent maps, these products
need not sum to one over all lists of a fixed positive length, so they need not define a
probability distribution on those lists.
