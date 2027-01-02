# Sequential Pólya–Dirichlet prediction factor

Let $V$ be a finite set of variables, each $v$ taking values in a finite set $\sigma_v$.
For each $v$, let $\mathrm{Pa}(v) \subseteq V$ be its parent set and $\alpha_v$ give a real
hyperparameter for each configuration of the family $\{v\} \cup \mathrm{Pa}(v)$. A case assigns
a value to each variable. The sequential Pólya–Dirichlet prediction factor for a case $x$
after a finite list $D$ of cases is

$$\prod_{v \in V} \frac{\alpha_{v}(c_v) + N_{\{v\} \cup \mathrm{Pa}(v)}(c_v)}{\sum_{c \mapsto j_v} \alpha_v(c) + N_{\mathrm{Pa}(v)}(j_v)},$$

where $c_v$ and $j_v$ are the values of $x$ on the family $\{v\} \cup \mathrm{Pa}(v)$ and on
$\mathrm{Pa}(v)$, $N$ are the [counts](count.md) in $D$, the sum runs over the configurations $c$
of the family that restrict to $j_v$, and a quotient by $0$ is $0$. An empty product is $1$.

The definition does not impose normalization. For a fixed history $D$, the factors need
not form a conditional probability distribution: with cycles or self-parents, they need
not sum to one over all possible next cases $x$.
