# A Sub-Square-Root Toughness Threshold for Hamilton-Connectedness

Private working repository for the manuscript *A sub-square-root toughness threshold for Hamilton-connectedness* by David Torcivia (with AI research and writing assistance from Gemini, Codex, and Claude).

## Main Results

- **Hamilton-connectedness at toughness $n^{4/11}(\ln n)^2$ (Theorem 1.1 & Corollary 1.2):** For every sufficiently large $n$ and every $n$-vertex graph $G$ (with no forbidden subgraphs),
  $$\tau(G) \ge 1 + n^{4/11}(\ln n)^2 \quad\Longrightarrow\quad G \text{ is Hamilton-connected},$$
  and $\tau(G) \ge 1 + j/2 + n^{4/11}(\ln n)^2$ implies $j$-Hamilton-connectedness for all $n \ge j + 3$. This improves the 1972 Chvátal–Erdős $\sqrt{n/2}$ barrier by a factor of $n^{3/22}$.
- **Optimal linear-in-$(n/t^2)$ multi-path absorbers (Theorem 1.3 & Proposition 1.4):** For every $t \ge n^{1/3}(\ln n)^2$ and $|W| = o(t^2)$, every root admits a multi-path absorber of support size $O\bigl(1 + \frac{n}{t^2}(\ln n)^3(\ln\ln n)^2\bigr)$, matching an explicit exact-toughness path-of-cliques lower bound $\Theta(n/u^2)$ up to polylogarithmic factors.

## Dependencies

The proof uses the independent vertex-sampling theorem of Christoph, Hunter, and Sudakov (`arXiv:2609.30165`, Theorem 1.2) as its sole modern input, together with four classical results: Hall (1935), Gallai (1961), Menger (1927), and Haxell (1995). No regular-factor theorem is needed.

## Building

```bash
tectonic paper/main.tex
lake build SubSqrtToughness
```
