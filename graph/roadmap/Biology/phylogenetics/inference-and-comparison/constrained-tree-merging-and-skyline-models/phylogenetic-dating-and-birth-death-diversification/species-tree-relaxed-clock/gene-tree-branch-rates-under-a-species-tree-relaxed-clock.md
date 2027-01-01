# Gene-tree branch rates under a species-tree relaxed clock

Fix a gene-tree branch embedded in a dated species tree, with a finite nonempty set of species-tree branches $j$. Let $c > 0$ be the clock rate of the locus, $R_j > 0$ the relative rate of species-tree branch $j$, $L_j \ge 0$ the time the gene-tree branch spends inside branch $j$, and $l = \sum_j L_j > 0$ its total duration. Under the species-tree relaxed clock the expected number of substitutions per site accumulated inside branch $j$ is $S_j = (c R_j) L_j$. Then the total expected number of substitutions per site along the gene-tree branch is

$$E = \sum_j S_j = c \sum_j R_j L_j,$$

and the rate assigned to the gene-tree branch, the total expected number of substitutions divided by the total duration, is

$$r = \frac{E}{l} = c\,\frac{\sum_j R_j L_j}{\sum_j L_j}.$$

## Remarks

The source's claims beyond the statement above. Equations (7) and (8) give rates 0.0009 and 0.0011 for duration 1.5 (New Approaches, "Species Tree Relaxed Clocks").

Within each species branch the substitution process runs at constant rate $c R_j$, so expected substitutions add over the segments of the gene branch, and dividing by duration gives the mean rate. The model uses one parameter per species branch shared by all loci, rather than one per branch of every gene tree, and the $R_j$ can follow any branch-rate prior (uncorrelated lognormal, uncorrelated exponential or random local clocks). Ignoring incomplete lineage sorting can bias rate estimates: gene lineages coalesce deeper than speciation, which can inflate the apparent lengths of short species branches, so concatenation can infer spurious rate variation even from data simulated under a strict clock, whereas the species-tree relaxed clock gave more accurate estimates in the source's simulations.

## Sources

- H. A. Ogilvie, R. R. Bouckaert, A. J. Drummond, "StarBEAST2 brings faster species tree inference and accurate estimates of substitution rates", *Molecular Biology and Evolution* 34(8) (2017) 2101–2114, New Approaches, "Species Tree Relaxed Clocks" (Equations (7)–(8), Figure 1 and Table 1), and Results, "Species Tree Relaxed Clocks Prevent SPILS", <https://doi.org/10.1093/molbev/msx126> (PMC5850801).
