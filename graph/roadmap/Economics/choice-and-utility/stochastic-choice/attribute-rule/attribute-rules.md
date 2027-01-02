# Attribute rules

Let $S$ be a nonempty set, $\mathcal A$ the collection of finite subsets of $S$, $\mathcal A_+ = \mathcal A \setminus \{\emptyset\}$, and $\rho$ a random choice rule on $\mathcal A$, with $\rho_s(A) = \rho(\{s\}, A)$, as on the page [Under richness, independence characterizes the Luce rule](../luce-rule-and-stochastic-preference/luce-rule-characterization-by-independence.md).

An *attribute set* is a nonempty index set $Z$. An *attribute intensity* is a function $\eta : Z \times S \to \{0, 1, 2, \dots\}$, written $\eta^x_s$, such that for each $s \in S$ the set $X_s = \{x \in Z : \eta^x_s > 0\}$ is nonempty and finite, and such that distinct attributes $x \ne y$ have $\{s : \eta^x_s > 0\} \ne \{s : \eta^y_s > 0\}$. Write $\eta^x(A) = \sum_{s \in A} \eta^x_s$ and $X(A) = \{x \in Z : \eta^x(A) > 0\}$. An *attribute value* is a function $w : Z \to (0, \infty)$, with $w(X) = \sum_{x \in X} w_x$ for finite nonempty $X \subseteq Z$. The pair $(w, \eta)$ is an *attribute system*. It *represents* $\rho$ if for all $A \in \mathcal A_+$ and $s \in A$,

$$\rho_s(A) = \sum_{x \in X(A)} \frac{w_x}{w(X(A))} \cdot \frac{\eta^x_s}{\eta^x(A)},$$

and $\rho$ is an *attribute rule* if some attribute system represents it.

See also [Complete attribute rules](complete-attribute-rules.md) and [Duplicates, weak independence and strong richness](duplicates-weak-independence-and-strong-richness.md).

## Sources

- F. Gul, P. Natenzon and W. Pesendorfer, "Random choice as behavioral optimization", *Econometrica* 82(5) (2014), 1873–1912, <https://doi.org/10.3982/ECTA10621>, Section 3: attribute sets, intensities and values, the identification of attributes with sets of objects, and attribute rules (1), pp. 1879–1882.
    - The page requires distinct attributes to be had by distinct sets of objects for every $S$; footnote 8 drops this requirement when $S$ is finite.
