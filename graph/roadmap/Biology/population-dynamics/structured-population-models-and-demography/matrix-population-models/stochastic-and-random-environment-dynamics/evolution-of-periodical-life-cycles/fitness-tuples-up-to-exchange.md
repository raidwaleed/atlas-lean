# Fitness tuples up to exchanging the two species

There are $3^4=81$ tuples $(\nu_1,\nu_2,\nu_3,\nu_4)$ with entries in $\{-1,0,1\}$. Exchanging the two species maps $(\nu_1,\nu_2,\nu_3,\nu_4)$ to $(\nu_2,\nu_1,\nu_4,\nu_3)$. The sets $\{v,v'\}$ that consist of a tuple $v$ and its image $v'$ under this map are $45$ different sets.

See [Global fitness of two periodical species](arithmetic-fitness-model-of-periodical-species.md) for the use of these tuples.

## Proof sketch

A tuple is equal to its image when $\nu_1=\nu_2$ and $\nu_3=\nu_4$, which holds for $9$ tuples. The other $72$ tuples form $36$ pairs, and $9+36=45$.

## Remarks

Of the $45$ exchange classes $\{v,v'\}$, the source sets aside those of biologically irrelevant tuples and those for which one species always has negative global fitness (its Lemma 1). Its Table 1 lists the $18$ retained tuples $v_1,\dots,v_{18}$ in four ecological classes. By the [equalities of fixed-point sets](fitness-tuples-with-the-same-fixed-points.md) in its Lemma 2, one may omit $v_3=(0,1,1,1)$, $v_4=(0,0,1,1)$, $v_5=(-1,-1,1,1)$, $v_{12}=(0,1,1,-1)$ and $v_{13}=(0,1,1,0)$, leaving $13$ representatives for that analysis.

This is not part of the formal statement.

## Sources

- Eric Goles, Ivan Slapničar and Marco A. Lardies, "Universal evolutionary model for periodical species", arXiv (2020), Section 2 (fitness tuples and classes), <https://doi.org/10.48550/arXiv.2010.00940>.
