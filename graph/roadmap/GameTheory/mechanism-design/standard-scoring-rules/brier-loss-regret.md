# Brier Loss regret

The exact excess expected categorical Brier loss is the squared coordinate distance. For a
finite outcome set, real weights $p$ with $\sum_i p_i = 1$ and any real report $q$, with
$\mathrm{BS}(r, i) = \sum_j (r_j - [j = i])^2$ the categorical Brier loss,

$$\sum_i p_i\,\mathrm{BS}(q, i) - \sum_i p_i\,\mathrm{BS}(p, i) = \sum_i (p_i - q_i)^2 .$$

Nonnegativity of $p$ is not needed, so a belief $p$ in the probability simplex is the special
case.
