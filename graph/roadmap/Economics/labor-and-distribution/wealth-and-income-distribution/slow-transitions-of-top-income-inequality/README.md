
# Slow transitions of top income inequality

Gabaix, Lasry, Lions and Moll show that standard random-growth models of income generate stationary Pareto tails but transitions between them that are far too slow to explain the fast rise of top income inequality, and that the transition is slowest in the far tail. In the Steindl model, log income grows at a constant rate and resets at a constant rate.

## Idea

Write $\mu > 0$ for the growth rate, $\delta > 0$ for the reset rate and $p_0$ for the density at date $0$. At log income $x \ge 0$ and date $t \ge 0$ the density is $e^{-\delta t} p_0(x - \mu t)$ if $x > \mu t$, and $(\delta/\mu) e^{-(\delta/\mu) x}$ if $x < \mu t$. Along each path of constant growth the density only decays, at the reset rate: for $x > \mu t$ it is the initial density carried along the path, discounted, and for $x < \mu t$ it is the density $\delta/\mu$ that the reset flux $\delta$ keeps up at the origin, carried along the path, discounted. So ahead of the line $x = \mu t$ the density is the initial one, shifted and discounted, and behind it the initial density no longer enters.

## Statements

- [Transition of the Steindl model from an exponential initial density](the-steindl-transition-has-a-traveling-discontinuity.md)
- [Steindl model of random income growth](steindl-model-of-random-income-growth.md): the definitions

## Sources
- X. Gabaix, J.-M. Lasry, P.-L. Lions and B. Moll, "The dynamics of inequality", *Econometrica* 84(6):2071–2111, 2016, <https://doi.org/10.3982/ECTA13569>
