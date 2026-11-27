# Non-Monotonicity of Closed Convexity and Locally Good Non-Convex Neural Codes (Sharp Threshold $n = 5$)

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24598229.svg)](https://doi.org/10.5281/zenodo.24598229)

**Author:** Weida Liu (`liuweid95@gmail.com`)  
**Permanent DOI:** [`10.5281/zenodo.24598229`](https://doi.org/10.5281/zenodo.24598229)  
**Lean Version:** Lean 4.33.1 + Mathlib (`v4.33.1`)  
**Verification Status:** `0 errors`, `0 warnings`, `0 sorry`, standard axioms only (`[propext, Classical.choice, Quot.sound]`)

---

## Latest Update — Sharp 5-Neuron Boundary (`NeuralCodes/Conjecture313_n5.lean`, 1,262 lines)

We have sharpened our 6-neuron result all the way to the **exact minimal threshold $n = 5$** (with maximum codeword size $4$), simultaneously resolving **Conjecture 3.13**, **Remark 3.4 (both neuron count and codeword size $\le 4$)**, and the sole remaining $5$-neuron simplicial complex $\Delta(\mathcal{C}_4)$ of Goldrup–Phillipson (2020):

$$\mathcal{C}_4 = \{\mathbf{2345},\ \mathbf{123},\ \mathbf{134},\ \mathbf{145},\ 13,\ 14,\ 23,\ 34,\ 45,\ 3,\ 4,\ \emptyset\}, \qquad \mathcal{C}_5' = \mathcal{C}_4 \cup \{25\}.$$

Formally verified in [`NeuralCodes/Conjecture313_n5.lean`](NeuralCodes/Conjecture313_n5.lean) (`five_neuron_sharp_breakthrough`, `0 errors`, `0 warnings`, `0 sorry`, axioms `[propext, Classical.choice, Quot.sound]`):
1. $\mathcal{C}_4 \subsetneq \mathcal{C}_5'$, $\Delta(\mathcal{C}_4) = \Delta(\mathcal{C}_5')$, and every codeword of $\mathcal{C}_5'$ has size at most $4$.
2. $\mathcal{C}_4$ admits an explicit **compact** (hence closed) convex realization in $B = [-5,5]\times[0,3] \subset \mathbb{R}^2$.
3. $\mathcal{C}_5'$ is **locally good** (all $11$ missing nonempty links are elementary collapsible).
4. $\mathcal{C}_5'$ admits **neither** an open convex **nor** a closed convex realization in $\mathbb{R}^d$ for any $d \ge 1$.

---

## Original 6-Neuron Overview (`NeuralCodes/Conjecture313_n6.lean`)

Gambacini, Jeffs, Macdonald, and Shiu (*Vietnam J. Math.* 50 (2022), 359–373, `arXiv:1912.00963`) proved that closed convexity of neural codes is not monotone under adding non-maximal codewords on $n = 8$ neurons, and constructed an $8$-neuron, $21$-codeword locally good neural code that is neither open convex nor closed convex. They posed two open questions:

1. **Conjecture 3.13:** Every locally good neural code on at most $7$ neurons is either open convex or closed convex.
2. **Remark 3.4:** Can non-monotonicity of closed convexity occur on fewer than $8$ neurons?

This repository contains the paper and complete Lean 4 formal verification resolving **both questions simultaneously on $n = 6$ neurons** via a single explicit pair $\mathcal{C}_{6,\mathrm{dup}} \subsetneq \mathcal{C}_6'$ of $12$ and $13$ codewords ($4$ maximal codewords, identical simplicial complex $\Delta$):

$$\mathcal{C}_{6,\mathrm{dup}} = \{\mathbf{23456},\ \mathbf{1236},\ \mathbf{134},\ \mathbf{145},\ 13,\ 14,\ 236,\ 34,\ 45,\ 3,\ 4,\ \emptyset\}, \qquad \mathcal{C}_6' = \mathcal{C}_{6,\mathrm{dup}} \cup \{56\}.$$

### Main Theorem (`six_neuron_double_breakthrough`)

We prove formally in [`NeuralCodes/Conjecture313_n6.lean`](NeuralCodes/Conjecture313_n6.lean) (1,296 lines):

1. $\mathcal{C}_{6,\mathrm{dup}} \subsetneq \mathcal{C}_6'$ and $\Delta(\mathcal{C}_{6,\mathrm{dup}}) = \Delta(\mathcal{C}_6')$.
2. $\mathcal{C}_{6,\mathrm{dup}}$ admits an explicit **compact** (hence closed) convex realization in $B = [-5,5] \times [0,3] \subset \mathbb{R}^2$.
3. $\mathcal{C}_6'$ is **locally good**: all $31$ missing nonempty faces in $\Delta(\mathcal{C}_6') \setminus \mathcal{C}_6'$ have elementary collapsible (hence contractible, by Whitehead's theorem) links.
4. $\mathcal{C}_6'$ admits **neither** an open convex **nor** a closed convex realization in $\mathbb{R}^d$ for any $d \ge 1$.

This disproves Conjecture 3.13 at $n = 6$ (and hence $n = 7$) and lowers the upper bound for non-monotonicity of closed convexity from $8$ to $6$ neurons, leaving $n = 5$ as the sole remaining boundary case.

We also include our companion $7$-neuron, $14$-codeword fiber-product counterexample to Conjecture 3.13 in [`NeuralCodes/Conjecture313.lean`](NeuralCodes/Conjecture313.lean) (833 lines).

---

## Repository Structure

```text
neural-codes-six-neurons/
├── lean-toolchain                                  # Pins leanprover/lean4:v4.33.1
├── lakefile.toml                                   # Standalone Lake / Mathlib configuration
├── lake-manifest.json                              # Locked dependency revisions
├── NeuralCodes.lean                                # Root Lean library file
├── NeuralCodes/
│   ├── Conjecture313_n6.lean                       # 6-neuron double breakthrough (1,296 lines, 0 sorry)
│   └── Conjecture313.lean                          # 7-neuron fiber-product disproof (833 lines, 0 sorry)
└── paper/
    ├── main.tex                                    # English AMS/arXiv LaTeX manuscript (with TikZ Fig. 1)
    ├── refs.bib                                    # Verified BibTeX bibliography (9 references)
    ├── Six_Neuron_Neural_Codes_arXiv_Weida_Liu.pdf # Compiled English arXiv preprint PDF
    ├── 论文3_六神经元闭凸非单调性与局部良好非凸神经编码_刘伟达.md
    └── 论文3_六神经元闭凸非单调性与局部良好非凸神经编码_刘伟达.pdf
```

---

## Reproducing the Lean 4 Verification

Install [elan](https://github.com/leanprover/elan), then run:

```bash
git clone https://github.com/liuweid95-hash/neural-codes-six-neurons.git
cd neural-codes-six-neurons
lake exe cache get
lake build
```

Both `NeuralCodes/Conjecture313_n6.lean` and `NeuralCodes/Conjecture313.lean` end with `#print axioms` statements, printing:

```text
'NeuralCodeSixNeurons.six_neuron_double_breakthrough' depends on axioms: [propext, Classical.choice, Quot.sound]
'NeuralCodeConjecture313.disprove_conjecture_3_13' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Paper-to-Lean Declaration Map (`NeuralCodes/Conjecture313_n6.lean`)

| Paper Result | Lean 4 Declaration | Method |
| :--- | :--- | :--- |
| Theorem 1.2(i) | `C6_dup_ssubset_C6_prime`, `deltaOf_C6_prime_eq` | Kernel `decide` |
| Proposition 3.1 | `C6_dup_isCompactConvex`, `C6_dup_isClosedConvex` | Explicit polygons in $B = [-5,5]\times[0,3]$ |
| Proposition 3.2 | `C6_prime_locallyGood`, `verifyCollapse_sound` | All 31 missing links via `decide` |
| Lemma 4.2 | `open_convex_triple_line_impossible` | General normed real vector space $E$ |
| Theorem 4.3 | `C6_prime_not_open_convex` | Connectedness + Lemma 4.2 |
| Theorem 4.4 | `C6_prime_not_closed_convex` | 2D affine pullback $\Phi$ + $2\times 2$ Jacobian |
| **Theorem 1.2** | **`six_neuron_double_breakthrough`** | Combined main theorem |

---

## Citation

```bibtex
@misc{Liu2026SixNeuronNeuralCodes,
  author       = {Weida Liu},
  title        = {Non-Monotonicity of Closed Convexity and Locally Good Non-Convex Neural Codes on Six Neurons},
  year         = {2026},
  publisher    = {Zenodo},
  doi          = {10.5281/zenodo.24598229},
  url          = {https://doi.org/10.5281/zenodo.24598229},
  note         = {Lean 4 formal verification and preprint, GitHub: https://github.com/liuweid95-hash/neural-codes-six-neurons}
}
```

## Acknowledgments and Formalization Note

AI assistants (Gemini / Antigravity) were used for exploratory combinatorial search and Lean 4 formalization engineering. All combinatorial, geometric, and logical claims in Theorem 1.2 were independently machine-verified from first principles by the Lean 4 kernel (`0 sorry`, standard axioms only), and the author takes full responsibility for the mathematical content.
