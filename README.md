# A Sub-Square-Root Toughness Threshold for Hamilton-Connectedness

Private working repository for the manuscript *A sub-square-root toughness threshold for Hamilton-connectedness* by David Torcivia (with AI research and writing assistance from Gemini, Codex, and Claude).

## Main Result

For every sufficiently large $n$ and every $n$-vertex graph $G$,
$$\tau(G) \ge 1 + n^{2/5}(\ln n)^5 \quad\Longrightarrow\quad G \text{ is Hamilton-connected}$$
(with $1 + n^{2/5}(\ln n)^{21/5} g(n)$ for any $g(n) \to \infty$, and $j$-Hamilton-connectedness at $+ j/2$ for all $n \ge j + 3$). This provides the first polynomial improvement over the 1972 Chvátal–Erdős $\sqrt{n/2}$ threshold for arbitrary graphs with no forbidden subgraphs.

## Dependencies

The proof uses the independent vertex-sampling theorem of Christoph, Hunter, and Sudakov (`arXiv:2609.30165`, Theorem 1.2) as its sole modern input, together with four classical results: Hall (1935), Gallai (1961), Menger (1927), and Haxell (1995).

## Building the Manuscript and Lean 4 Formalization

```bash
tectonic paper/main.tex
lake build SubSqrtToughness
```
