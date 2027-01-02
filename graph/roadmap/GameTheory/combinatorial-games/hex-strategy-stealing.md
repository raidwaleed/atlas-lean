# Strategy stealing in Hex

Let $n \ge 1$. The Hex board with $n$ rows and $n$ columns has the cells $(i, j)$ with $1 \le i, j \le n$, where $i$ is the number of the row and $j$ the number of the column. The neighbours of a cell $(i, j)$ are those of the six pairs $(i \pm 1, j)$, $(i, j \pm 1)$, $(i + 1, j - 1)$ and $(i - 1, j + 1)$ that are cells of the board. Two players, Blue and Yellow, take turns, and Blue begins. In each turn a player colours one cell that is not yet coloured with the colour of the player, until all cells are coloured. Blue wins if there is then a chain of blue cells, each a neighbour of the next, that begins in the first column and ends in the last column; a chain may consist of one cell. Otherwise Yellow wins.

Then Blue, the player who moves first, has a winning strategy.

## Expansion

The game is finite and always has exactly one winner, so one of the players has a winning strategy. Suppose that it is Yellow. On every completely coloured board there is a blue chain from the first to the last column or a yellow chain from the first to the last row. So Yellow's strategy, used by the player who moves second, always leads to a yellow chain from the first to the last row. The reflection that exchanges $(i, j)$ and $(j, i)$ keeps neighbours and exchanges rows and columns. So, with the colours and the rows and columns exchanged, the strategy tells a Blue player who moves second how to get a blue chain from the first to the last column. Now Blue, moving first, colours any cell, treats it as if it were not coloured, and follows this strategy from then on. If the strategy asks for the cell that is treated as not coloured, Blue colours some other free cell, if there is one, and treats that cell as not coloured from then on. When the board is full, the imagined play is completed at its one remaining cell. If it is the turn of the imagined Blue, the cell is forced, and it is already blue on the real board; otherwise it is given to the imagined opponent. At the end Blue has coloured all cells that the strategy asked for. An additional blue cell does not destroy a blue chain, so Blue wins, a contradiction. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the book of Karlin and Peres or in the article of Gale for the theorem that the first player wins Hex, compare the board and the rules with the statement and give the place.

## Depends on

- [Hex neighbours](../not-yet-classified/part-02/hex/adjacent.md)

## Proof depends on

- [A filled Hex board has a crossing](../not-yet-classified/part-02/hex/filled-board-has-crossing.md)
- [Exactly one player can force a win](../noncooperative-games/extensive-form-repeated-and-bayesian-games/exists-unique-is-winning-strategy.md)

## Sources

- D. Gale, "The game of Hex and the Brouwer fixed-point theorem", *The American Mathematical Monthly* 86 (1979), 818–827 (not read; unverified).
- A. R. Karlin and Y. Peres, *Game Theory, Alive*, American Mathematical Society, 2017 (not read; unverified).
