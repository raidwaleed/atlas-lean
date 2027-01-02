# Frame validity for ALC concepts

Let $R$ be a set of role names, and let $\mathrm{ALC}^{R}$ consist of the [ALC concepts](../../../alc-description-logic/concept.md) whose role names lie in $R$. An $R$-frame $\mathcal F$ has a nonempty domain $\Delta^{\mathcal F}$ and a binary relation $r^{\mathcal F}$ on $\Delta^{\mathcal F}$ for each $r\in R$. An [ALC interpretation](../../../alc-description-logic/interpretation.md) $\mathcal I$ is based on $\mathcal F$ if $\Delta^{\mathcal I}=\Delta^{\mathcal F}$ and $r^{\mathcal I}=r^{\mathcal F}$ for every $r\in R$.

For a concept $C\in\mathrm{ALC}^{R}$, write $\mathcal F\models C$ if $C^{\mathcal I}=\Delta^{\mathcal F}$ in every interpretation $\mathcal I$ based on $\mathcal F$.

See [Frame consequence for ALC concepts](alc-frame-consequence.md) and [Pointed frame validity for ALC concepts](alc-pointed-frame-validity.md).

## Sources

- P. A. Bonatti, C. Lutz and F. Wolter, [*The Complexity of Circumscription in Description Logic*](https://jair.org/index.php/jair/article/download/10620/25399), *Journal of Artificial Intelligence Research* 35 (2009), 717–773, doi:10.1613/jair.2763, §5, p. 746 (frame, frame validity and restriction to $R$).
