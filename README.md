# A classical diagonal proof for coanalytic tree separators

Zirun Nie · Qiuzhen College, Tsinghua University · Version 2 · 2026-12-12 · [Version 1, 2026-12-06](https://github.com/GhoulRabbit/coanalytic-tree-separators/tree/d2005379c1ecef8feaad78d61ff2d16eaaaf0e3e)

[Paper page and citation](https://ghoulrabbit.github.io/coanalytic-tree-separators/) · [Full text (PDF)](paper.pdf) · [TeX source](paper.tex) · [Lean proofs](lean/) · [Verification record](lean/verification.txt)

## Version 2

On the space of all downward-closed trees on the natural numbers, every nonempty proper coanalytic property invariant under homeomorphism of the branch space is coanalytic-complete by embeddings. Every countable disjoint sequence of nonempty proper classes of this kind is simultaneously complete. The presentations of Baire space form the least nonempty analytic invariant class. For Goh’s problem a single embedding serves countably many coanalytic separators and raises all the given source ranks by at least ω in the output tree and in each accepting witness tree.

[SepBaire.lean](lean/SepBaire.lean) proves the simultaneous ordinal estimate and identifies all paths in the negative case. [SepPrescribe.lean](lean/SepPrescribe.lean) realizes an arbitrary closed branch space or Baire space according to a coanalytic demand on the output itself. [SepInvariant.lean](lean/SepInvariant.lean) proves the hardness dichotomy and the completeness of each nontrivial coanalytic invariant class. The analytic upper bound for the Baire class and the countable prescribed-type theorem are proved in Sections 5 and 6 of the [paper](paper.pdf). The [scope and reproduction guide](lean/README.md) separates the formal theorems from the additional paper arguments.

在允许有终端结点的树编码中，任何仅由分支空间的同胚类型决定、又确实区分两棵树的余解析性质，都是余解析完备的。任意可数个两两不交的非空真类还可以同时归约。所有分支空间同胚于贝尔空间的树组成最小的非空同胚不变解析类。第 2 版还给出可数个分离集共用的嵌入，正例中输出树和每棵检验树的秩都至少达到各输入秩加 ω。Lean 重编 25 个模块，核查 193 个声明的公理依赖。第 9 节注明形式化范围。


## Coanalytic completeness of tree separators

Can the completeness of every coanalytic separator of well-founded trees and trees with a unique infinite branch be proved using classical descriptive set theory?

Yes. Jun Le Goh’s Tianyuan Problem 5 asks for a classical proof of his recursion-theoretic theorem. A closed set records the least legal winning replies in a tree comparison. An extra initial digit lets the test read the tree being constructed. An accepted tree would have at most one branch, so it must be well founded. On rejection its entire branch space is homeomorphic to Baire space. Section 7 also gives a proof for abstract complete pairs and sequences.

[Jun Le Goh, Tianyuan workshop Problem 5](https://arxiv.org/pdf/2507.03972#page=3) · [Goh’s earlier recursion-theoretic argument](https://bpb-us-w2.wpmucdn.com/blog.nus.edu.sg/dist/1/16136/files/2022/09/goh_inseparable_slides_BEST.pdf) · [Saint Raymond, Complete pairs of coanalytic sets](https://www.impan.pl/en/publishing-house/journals-and-series/fundamenta-mathematicae/all/194/3/89210/complete-pairs-of-coanalytic-sets)

## 树的分离集的余解析完备性

良基树与恰有一条无限分支的树之间的余解析分离集，为什么都是余解析完备的？能用经典描述集合论证明吗？

天元问题集第 5 题要求用经典描述集合论证明 Goh 的定理。把两棵树的比较过程记录在闭集里，借助额外的一位前缀，让检验读取正在构造的树。被接受的输出至多有一条分支，而恰有一条分支必遭拒绝，所以它只能是良基树。被拒绝时，整个分支空间同胚于贝尔空间。第 8 节还证明了识别分离集代码的有效性是 Π¹₂ 完备的。

**Subject areas** · Descriptive set theory · Coanalytic separators · Tianyuan Problem 5 · Complete pairs · Well-founded trees · Continuous reductions

**Citation** · Zirun Nie, *A classical diagonal proof for coanalytic tree separators*, preprint, version 2, 2026. [Paper page](https://ghoulrabbit.github.io/coanalytic-tree-separators/) · [Citation file](CITATION.cff).

## Acknowledgment

Astra, an AI assistant from OpenAI, developed the diagonal argument and comparison-record construction, derived the ordinal estimates, and wrote and checked the Lean proofs and the manuscript.
