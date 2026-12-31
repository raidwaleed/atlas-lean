# Speed, accuracy and the optimal timing of choices

In the drift-diffusion model of choice, a decision maker watches a Brownian signal whose drift favors the better option and stops when its absolute value hits a boundary. Under the hypotheses of the theorem below, choice accuracy conditional on decision time rises, falls or stays constant exactly as the stopping boundary does. When the decision maker is uncertain about the utility difference and learns optimally at a flow cost, the optimal boundary can fall over time; slower decisions are then less accurate.

## Idea

Conditional on stopping at time $t > 0$, the odds that the choice is correct are $\exp(|\delta|\, b(t)/\alpha^2)$: the likelihood ratio of the path for the drifts $\delta$ and $-\delta$ depends only on its end point. So accuracy inherits the monotonicity of the boundary. The choices and decision times thus determine the scaled boundary $|\delta|\, b(t)/\alpha^2$, which links reaction-time data to a Bayesian optimal stopping problem.

## Statements

- [Accuracy and the boundary in a drift-diffusion model](ddm-accuracy-monotone-iff-boundary-monotone.md)

## Sources

- D. Fudenberg, P. Strack and T. Strzalecki, "Speed, accuracy, and the optimal timing of choices", *American Economic Review* 108(12) (2018), 3651–3684, <https://doi.org/10.1257/aer.20150742>.
