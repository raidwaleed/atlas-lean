# Path transmission does not order longwave fluxes

In the column of [the flux comparison](longwave-flux-ordering-by-layer-optical-depths.md), take two layers and one direction with $\mu=1$ and weight $1$. Let the surface source be $B_s=2$, and let the layer sources be $B_1\ge B_2$ with $B_1\le2$. The following pairs of columns have the same sources.

- **Path transmission.** Let $B_1=2$ and $B_2=1$, with a single bin of weight $1$. Layer transmissions $(t_1,t_2)=(\tfrac14,\tfrac12)$ give the path transmission $t_1t_2=\tfrac18$ and the outgoing flux $F^\uparrow_2=\tfrac32$. Layer transmissions $(1,\tfrac14)$ give the larger path transmission $\tfrac14$ and the smaller outgoing flux $\tfrac54$.
- **Mean layer transmissions.** Let $B_1=B_2=1$, with two bins of weight $\tfrac12$. If both layers have transmissions $(\tfrac34,\tfrac14)$ in the two bins, the outgoing flux is $\tfrac{21}{16}$. If the first layer has $(\tfrac34,\tfrac14)$ and the second $(\tfrac14,\tfrac34)$, it is $\tfrac{19}{16}$. The mean transmission of each layer is $\tfrac12$ in both columns.

So even when the sources do not increase with height, a larger path transmission can go with a smaller outgoing flux, and the mean transmissions of the layers do not determine that flux: it also depends on how the bins are paired between layers.

## Depends on

- [Ordering of longwave fluxes by layer optical depths](longwave-flux-ordering-by-layer-optical-depths.md), for the column and its fluxes

## Proof depends on

None.

## Sources

- The two examples are derived here.
