# Memory capacity of a threshold neuron

Let $n\in\mathbb N$, $w\in\mathbb R^n$, $0<\theta<\|w\|$ and $0<\phi<1$, and put

$$\alpha=\ln\frac{\|w\|}{\sqrt{\|w\|^2-\theta^2}} .$$

Then $\alpha>0$, and for every natural number $M\le\bigl\lfloor-\ln\phi\,(2e^{\alpha n}-1)\bigr\rfloor$

$$\Bigl(1-\tfrac12\bigl(1-(\theta/\|w\|)^2\bigr)^{n/2}\Bigr)^{M}\ \ge\ \phi .$$

The left side is the lower bound for the [selectivity of a neuron with fixed weights and threshold](selectivity-bound-for-fixed-weights-and-threshold.md) against $M$ background stimuli. The bound on $M$ is for the given $n$, $w$, $\theta$ and $\phi$.

## Sources

- I. Tyukin, A. N. Gorban, C. Calvo, J. Makarova, V. A. Makarov, "High-Dimensional Brain: A Tool for Encoding and Rapid Learning of Memories by Single Neurons", Bulletin of Mathematical Biology 81 (2019) 4856–4888, <https://doi.org/10.1007/s11538-018-0415-5>, Section 3, Corollary 1, (18), and Appendix C, (34)–(35) (not read; unverified).
