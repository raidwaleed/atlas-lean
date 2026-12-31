# Sequential Pólya–Dirichlet product after prior cases

Let $V$ be a finite set of variables with finite value sets $\sigma_v$. Assume decidable equality
on $V$ and on each $\sigma_v$. A case assigns each $v \in V$ a value in $\sigma_v$; if any value
set is empty, there are no cases.

For each $v \in V$, choose any parent set $\mathrm{Pa}(v) \subseteq V$ and a real hyperparameter
$\alpha_v(c)$ for each assignment $c$ to the family $\{v\} \cup \mathrm{Pa}(v)$. Cycles and
self-parents are allowed.

Let $E$ and $D = (x_1, \ldots, x_m)$ be finite lists of cases. Write $\pi(x \mid H)$ for the
[prediction factor](predictive.md) of a case $x$ after a list $H$, counting each occurrence in
$H$ separately and setting $a/0 = 0$ for every real $a$. The sequential Pólya–Dirichlet product
of $D$ after $E$ is the real weight

$$
\prod_{i = 1}^{m} \pi(x_i \mid H_i),
$$

where $H_i$ is $E$ followed by the first $i-1$ cases of $D$. Empty products are $1$, both over
cases when $m = 0$ and over variables in $\pi$ when $V$ is empty. For fixed $E$ and $m$, no
normalization over lists $D$ of length $m$ is assumed.
