# Configurations of a stateful network

Fix a [stateful network](stateful-network.md). A *configuration* is a pair $(\sigma, \pi)$, where $\sigma$ gives each middlebox $m$ one of its own states $\sigma(m) \in \Sigma[m]$, and $\pi$ gives each channel $e$ a finite sequence $\pi(e)$ of packets of the network, the packets in transit on $e$, first packet first. The length of the sequences is not bounded.

## Sources

- Kalev Alpernas, Roman Manevich, Aurojit Panda, Mooly Sagiv, Scott Shenker, Sharon Shoham and Yaron Velner, "Abstract Interpretation of Stateful Networks", in *Static Analysis (SAS 2018)*, Lecture Notes in Computer Science 11002, Springer, 2018, pp. 86–106, <https://doi.org/10.1007/978-3-319-99725-4_8>; arXiv:1708.05904v3, <https://arxiv.org/abs/1708.05904v3>: Section 3 ("Network Semantics": ordered configurations), in the numbering of the arXiv version.
