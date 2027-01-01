# Interpretation of ALCI concepts

Let $\mathcal I$ be an [ALC interpretation](../../../alc-description-logic/interpretation.md) with domain $\Delta^{\mathcal I}$. A role name $s$ denotes its relation $s^{\mathcal I}$, and the formal inverse of $s$ denotes the converse relation

$$
(s^-)^{\mathcal I}=\{(d,e)\mid (e,d)\in s^{\mathcal I}\}.
$$

The [ALCI concepts](alci-concepts.md) are interpreted in $\mathcal I$ by the ALC clauses on these relations: a concept name $A$ has the extension $A^{\mathcal I}$ that it has in $\mathcal I$, and

$$
\begin{aligned}
\bot^{\mathcal I}&=\varnothing, & (\neg C)^{\mathcal I}&=\Delta^{\mathcal I}\setminus C^{\mathcal I},\\
(C\sqcup D)^{\mathcal I}&=C^{\mathcal I}\cup D^{\mathcal I}, & (\exists r.C)^{\mathcal I}&=\{d\mid (d,e)\in r^{\mathcal I}\text{ for some }e\in C^{\mathcal I}\}
\end{aligned}
$$

for every role $r$. Hence $(\forall r.C)^{\mathcal I}=\{d\in\Delta^{\mathcal I}\mid e\in C^{\mathcal I}\text{ for every }e\text{ with }(d,e)\in r^{\mathcal I}\}$.

## Remarks

An inverse is not a second, independently interpreted role name.

## Sources

- P. A. Bonatti, C. Lutz and F. Wolter, [*The Complexity of Circumscription in Description Logic*](https://jair.org/index.php/jair/article/download/10620/25399), *Journal of Artificial Intelligence Research* 35 (2009), 717–773, doi:10.1613/jair.2763, §2, Figure 1 (p. 720) and the paragraph on the fragments of ALCQIO (p. 721).
