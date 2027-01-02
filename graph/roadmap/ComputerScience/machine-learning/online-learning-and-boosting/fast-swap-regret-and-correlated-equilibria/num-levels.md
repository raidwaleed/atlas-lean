# Number of levels

For any real target $\varepsilon$, the number of levels is

$$
S = 1 + \left\lceil \log_2(1/\varepsilon) \right\rceil_+.
$$

The natural ceiling $\lceil x\rceil_+ = \max\{0,\lceil x\rceil\}$ is the least
nonnegative integer at least $x$. Here $1/0 = 0$ and $\log_2 0 = 0$, while
$\log_2 x = \ln|x|/\ln 2$ for $x \ne 0$.
