# A superlinear lower bound for weighted directed distance preservers with ⌊√n⌋ pairs

Peiwei Wu and Qian Peng · December 31, 2026

Correspondence to [Qian Peng](mailto:qianpeng@student.unimelb.edu.au).

## Result

An exact distance preserver keeps the distances of specified ordered pairs in a spanning subgraph with the original arc lengths. For every sufficiently large integer $n$, we construct an $n$-vertex digraph with exactly $\lfloor\sqrt n\rfloor$ distinct reachable pairs for which every exact preserver needs at least

$$
(1-o(1))\,n\sqrt{\frac{\log n}{\log\log n}}
$$

arcs. Each arc lies on a unique shortest path for a specified pair. The lengths are positive integers of $O(\log n)$ bits.

For every integer budget $p(n)=n^{1/2-\eta(n)}$ with $\eta(n)\ge 0$ and $\eta(n)\to 0$, the worst-case minimum size divided by $n$ tends to infinity. The full linear-size threshold and the tight growth rate at the square-root budget remain open. This argument gives no superlinear lower bound at a fixed exponent $1/2-\delta$ with $\delta>0$ and makes no corresponding claim for unweighted digraphs.

## Construction

Each vertex consists of $k$ points in a $q$-by-$q$ grid. Each of $k$ colors partitions the $N=q^{2k}$ vertices into paths. Color $j$ uses line labels in all grids except grid $j$, which it traverses in decreasing horizontal order. The line orders go in the opposite direction. Integer potentials separate the colors at the first grid on which two vertices differ.

There are $p_0\le k!q^{k-1}$ generating paths. Their ordered endpoints are distinct, and their unique shortest paths partition the $kN-p_0$ arcs. Choosing $q\ge k!$ gives $p_0\le\sqrt N$. The proof in `main.tex` treats every sufficiently large vertex count and shows how to add pairs without losing forced arcs. The bibliography is included in that file.

For the complementary upper bound, see Peng and Wu, [A power saving for exact distance preservers in weighted directed graphs](https://doi.org/10.5281/zenodo.25704866).

## Reproducing the finite checks

From the directory containing `verify.py`, run

```sh
python3 -I -B -W error verify.py
```

The program uses only the Python standard library. It needs no input files or network access. It uses integers for the graph and shortest-path checks and exact fractions for the linear programs. A successful run exits with status 0 and ends with `All finite checks passed.`

| $(k,q)$ | Vertices | Original pairs | Square-root budget | Arcs | Per-path reduced costs | Dijkstra runs |
| --- | ---: | ---: | ---: | ---: | --- | ---: |
| $(2,2)$ | 16 | 4 | 4 | 28 | All 4 paths | 4 |
| $(3,6)$ | 46,656 | 198 | 216 | 139,770 | All 198 paths and 18 added pairs | 198 |
| $(4,3)$ | 6,561 | 420 | 81 | 25,824 | Color potentials only | 0 |
| $(5,2)$ | 1,024 | 480 | 32 | 4,640 | All 480 paths | 0 |

On the 46,656-vertex graph, Dijkstra's algorithm recomputes all 198 original generating paths. The 18 added pairs are certified via reduced costs. The program tests 27,674,460 path–arc inequalities for the original paths and another 2,515,860 for the additions. The last two rows exercise small alphabets beyond the square-root budget.

For every graph in the table, the program checks the partitions, distinct ordered pairs, arc counts, length bounds, color potentials, head counts and implicit successors. It tests strong connectivity when $k\ge 3$. On the 16-vertex product it also solves the flow program in the appendix independently of the explicit metric.

The flow tests include all 728 nonempty three-vertex systems, of which 415 are realizable. Translated affine paths attain the full off-path capacities 18, 98 and 676. The smallest affine example also goes through the simplex solver. Positive examples include a primitive grid and three weighted rings with chords generated from fixed seeds. The counts of newly assigned arcs on the rings describe only those finite instances.

The remaining checks cover 151,814 local digit comparisons, 79 factorial sizes, 124 rounded vertex counts and 552 selected arcs with $q=k!$ and $k\in\{4,6,10,20\}$. The general lower bound and the asymptotic estimates are proved analytically in the manuscript.

## Inspecting one arc

The function `product_step(k, q, j, u)` returns the successor of vertex `u` in color `j` and its length, or `None` at a chain end. Colors in the program start at zero. The vertex number has exactly $2k$ base-$q$ digits, including leading zeros, in the coordinate order $x_1,y_1,\ldots,x_k,y_k$.

From the same directory, this query returns `(24, 1541)`.

```sh
python3 -B -c 'from verify import product_step; print(product_step(4, 24, 0, 0))'
```

It accesses a graph with 110,075,314,176 vertices, 315,840 generating paths and 440,300,940,864 arcs without constructing the whole graph.

## Formalization in Lean 4

The companion archive `weighted-directed-distance-preservers-lean4-v101.tar.gz` formalizes Theorems 1 and 2, Lemma 3, Corollary 4, and Propositions 5, 6, and 7.

Because the archive uses a flat directory layout containing its own `README.md` and `SCOPE.md`, unpack it into a dedicated subdirectory to avoid overwriting files in this repository:

```sh
mkdir -p lean4 && tar -xzf weighted-directed-distance-preservers-lean4-v101.tar.gz -C lean4 && (cd lean4 && shasum -a 256 -c SHA256SUMS && python3 -IB -W error audit.py)
```
