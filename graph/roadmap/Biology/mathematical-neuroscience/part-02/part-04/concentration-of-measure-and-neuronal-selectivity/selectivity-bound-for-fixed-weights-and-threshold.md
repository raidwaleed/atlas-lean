# Selectivity of a threshold neuron with fixed weights and threshold

Let $n,M\in\mathbb N$, let $w,x\in\mathbb R^n$ and let $\theta$ be a real number with $0<\theta<\|w\|$ and $\langle w,x\rangle>\theta$. A neuron with weights $w$ and threshold $\theta$ detects a stimulus $z\in\mathbb R^n$ when $\langle w,z\rangle>\theta$ and is silent on it when $\langle w,z\rangle\le\theta$. Let $x_1,\dots,x_M$ be independent background stimuli with the [uniform law on the closed unit ball](uniform-stimulus-law.md) of $\mathbb R^n$. Then

$$\mathbb P\bigl(\langle w,x\rangle>\theta\ \text{and}\ \langle w,x_i\rangle\le\theta\ \text{for}\ i=1,\dots,M\bigr)\ \ge\ \Bigl(1-\tfrac12\bigl(1-(\theta/\|w\|)^2\bigr)^{n/2}\Bigr)^{M}.$$

The weights, the threshold and the relevant stimulus $x$ are fixed: they do not depend on the background stimuli.

## Sources

- I. Tyukin, A. N. Gorban, C. Calvo, J. Makarova, V. A. Makarov, "High-Dimensional Brain: A Tool for Encoding and Rapid Learning of Memories by Single Neurons", Bulletin of Mathematical Biology 81 (2019) 4856–4888, <https://doi.org/10.1007/s11538-018-0415-5>, Section 3, Theorem 1, bound (15) (not read; unverified).
