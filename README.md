# Sharp Threshold for Non-Monotonicity of Closed Convexity and Locally Good Non-Convex Neural Codes ($n = 5$)

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24598229.svg)](https://doi.org/10.5281/zenodo.24598229)

**Author:** Weida Liu (`liuweid95@gmail.com`)  
**Zenodo Concept DOI (always latest version):** [`10.5281/zenodo.24598229`](https://doi.org/10.5281/zenodo.24598229)  
**Lean Version:** Lean 4.33.1 + Mathlib (`v4.33.1`)  
**Verification Status:** `0 errors`, `0 warnings`, `0 sorry`, standard axioms only (`[propext, Classical.choice, Quot.sound]`)

---

## Overview

Gambacini, Jeffs, Macdonald, and Shiu (*Vietnam J. Math.* 50 (2022), 359–373, `arXiv:1912.00963`) proved that closed convexity of neural codes is not monotone under adding non-maximal codewords on $n = 8$ neurons (with a codeword of size $5$), and constructed an $8$-neuron, $21$-codeword locally good neural code that is neither open convex nor closed convex. They posed two open questions:

1. **Conjecture 3.13:** Every locally good neural code on at most $7$ neurons is either open convex or closed convex.
2. **Remark 3.4:** Can non-monotonicity of closed convexity occur on fewer than $8$ neurons, or when every codeword has size at most $4$?

This repository contains the paper and Lean 4 formal verification settling both questions at the **exact sharp threshold $n = 5$** (and maximum codeword size $4$) via a single explicit pair $\mathcal{C}_4 \subsetneq \mathcal{C}_5'$ of $12$ and $13$ codewords ($4$ maximal codewords, identical simplicial complex $\Delta(\mathcal{C}_4) = \Delta(\mathcal{C}_5')$):

$$\mathcal{C}_4 = \{\mathbf{2345},\ \mathbf{123},\ \mathbf{134},\ \mathbf{145},\ 13,\ 14,\ 23,\ 34,\ 45,\ 3,\ 4,\ \emptyset\}, \qquad \mathcal{C}_5' = \mathcal{C}_4 \cup \{25\},$$

where $\mathcal{C}_4$ is the classic $5$-neuron non-open-convex code of Lienkaemper, Shiu, and Woodstock (2017).

- This disproves **Conjecture 3.13** for all $n \ge 5$, answers **Remark 3.4** in full (both minimal neuron count $n = 5$ and maximum codeword size $\le 4$), and exhibits an explicit locally good non-convex code in the sole remaining $5$-neuron simplicial complex $\Delta(\mathcal{C}_4)$ left open by Goldrup and Phillipson (2020).
- The full closed-convexity classification of all $2^{12} = 4{,}096$ locally good codes sharing $\Delta(\mathcal{C}_4)$ remains open (Open Problem 6.1 in the paper).

---

## Main Result and Formalization Scope

### What Lean 4 Formally Verifies (`Theorem 1.2`)

The theorem `NeuralCodeFiveNeurons.five_neuron_sharp_breakthrough` in [`NeuralCodes/Conjecture313_n5.lean`](NeuralCodes/Conjecture313_n5.lean) (1,262 lines) formally verifies **all parts of Theorem 1.2** for the explicit $5$-neuron pair $\mathcal{C}_4 \subsetneq \mathcal{C}_5'$:

1. $\mathcal{C}_4 \subsetneq \mathcal{C}_5'$, $\Delta(\mathcal{C}_4) = \Delta(\mathcal{C}_5')$, and every codeword of $\mathcal{C}_5'$ has size at most $4$.
2. $\mathcal{C}_4$ admits an explicit **compact** (hence closed) convex realization in $B = [-5,5] \times [0,3] \subset \mathbb{R}^2$.
3. $\mathcal{C}_5'$ is **locally good**: all $11$ missing nonempty faces in $\Delta(\mathcal{C}_5') \setminus \mathcal{C}_5'$ have elementary collapsible (hence contractible, by Whitehead's theorem) links.
4. $\mathcal{C}_5'$ admits **neither** an open convex **nor** a closed convex realization in $\mathbb{R}^d$ for any $d \ge 1$.

### Minimality Bounds Proved in Prose (`Proposition 3.3` and `Corollary 1.3`)

The accompanying lower bounds are established by the paper's combinatorial arguments together with the cited literature (Goldrup–Phillipson 2020; Cruz–Giusti–Itskov–Kronholm 2019), rather than formalized inside `five_neuron_sharp_breakthrough`:

- **Minimal neuron count ($n = 5$, Proposition 3.3):** For $n \le 4$, every locally good code is max-intersection-complete, hence both open and closed convex, and closed convexity is monotone.
- **Minimal codeword count on $n = 5$ ($13$ codewords, Corollary 1.3):** By Goldrup–Phillipson (2020), any $5$-neuron locally good code containing $\emptyset$ that is neither open nor closed convex must have simplicial complex $\Delta(\mathcal{C}_4)$ and therefore must strictly contain the unique minimal locally good (and closed convex) code $\mathcal{C}_4$ ($12$ codewords), forcing at least $13$ codewords.

---

## Repository Structure

```text
neural-codes-six-neurons/
├── lean-toolchain                                                        # Pins leanprover/lean4:v4.33.1
├── lakefile.toml                                                         # Standalone Lake / Mathlib configuration
├── lake-manifest.json                                                    # Locked dependency revisions
├── NeuralCodes.lean                                                      # Root Lean library file
├── NeuralCodes/
│   ├── Conjecture313_n5.lean                                             # Sharp 5-neuron breakthrough (1,262 lines, 0 sorry)
│   ├── Conjecture313_n6.lean                                             # Earlier 6-neuron duplication proof (1,296 lines, 0 sorry)
│   └── Conjecture313.lean                                                # Earlier 7-neuron fiber-product proof (833 lines, 0 sorry)
└── paper/
    ├── main.tex                                                          # English AMS/arXiv LaTeX manuscript (5-neuron sharp threshold)
    ├── main.bbl                                                          # Precompiled bibliography for arXiv submission
    ├── refs.bib                                                          # Verified BibTeX bibliography (9 references)
    ├── Five_Neuron_Sharp_Threshold_arXiv_Weida_Liu.pdf                   # Compiled English preprint PDF (5-neuron)
    ├── 论文3_五神经元闭凸非单调性与局部良好非凸神经编码精确紧边界_刘伟达.md  # Chinese full manuscript (5-neuron)
    ├── 论文3_五神经元闭凸非单调性与局部良好非凸神经编码精确紧边界_刘伟达.pdf # Compiled Chinese PDF (5-neuron)
    ├── Six_Neuron_Neural_Codes_arXiv_Weida_Liu.pdf                       # Archived earlier 6-neuron English preprint (v1)
    ├── 论文3_六神经元闭凸非单调性与局部良好非凸神经编码_刘伟达.md          # Archived earlier 6-neuron Chinese manuscript (v1)
    └── 论文3_六神经元闭凸非单调性与局部良好非凸神经编码_刘伟达.pdf         # Archived earlier 6-neuron Chinese PDF (v1)
```

*(Note: The repository slug `neural-codes-six-neurons` is preserved from `v1.0.0` so existing links remain unbroken.)*

---

## Reproducing the Lean 4 Verification

Install [elan](https://github.com/leanprover/elan), then run:

```bash
git clone https://github.com/liuweid95-hash/neural-codes-six-neurons.git
cd neural-codes-six-neurons
lake exe cache get
lake build
```

All three Lean files end with `#print axioms` statements, printing standard axioms only:

```text
'NeuralCodeFiveNeurons.five_neuron_sharp_breakthrough' depends on axioms: [propext, Classical.choice, Quot.sound]
'NeuralCodeSixNeurons.six_neuron_double_breakthrough' depends on axioms: [propext, Classical.choice, Quot.sound]
'NeuralCodeConjecture313.disprove_conjecture_3_13' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Paper-to-Lean Declaration Map (`NeuralCodes/Conjecture313_n5.lean`)

| Paper Result | Lean 4 Declaration | Method |
| :--- | :--- | :--- |
| Theorem 1.2(i) | `C4_ssubset_C5_prime`, `deltaOf_C5_prime_eq`, `C5_prime_card_le_four` | Kernel `decide` |
| Proposition 3.1 | `C4_isCompactConvex`, `C4_isClosedConvex` | Explicit polygons in $B = [-5,5]\times[0,3]$ |
| Proposition 3.2 | `C5_prime_locallyGood`, `verifyCollapse_sound` | All 11 missing links via `decide` |
| Lemma 4.2 | `open_convex_triple_line_impossible` | General normed real vector space $E$ |
| Theorem 4.3 | `C5_prime_not_open_convex` | Connectedness + Lemma 4.2 |
| Theorem 4.4 | `C5_prime_not_closed_convex` | 2D affine pullback $\Phi$ + $2\times 2$ Jacobian |
| **Theorem 1.2** | **`five_neuron_sharp_breakthrough`** | Combined main theorem |

---

## Earlier Iterations Archived in This Repository

- **6-neuron neuron-duplication counterexample (`v1.0.0`):** [`NeuralCodes/Conjecture313_n6.lean`](NeuralCodes/Conjecture313_n6.lean) (`six_neuron_double_breakthrough`, 1,296 lines, `0 sorry`) constructs $\mathcal{C}_{6,\mathrm{dup}} \subsetneq \mathcal{C}_6' = \mathcal{C}_{6,\mathrm{dup}} \cup \{56\}$ on $6$ neurons.
- **7-neuron fiber-product counterexample (`v1.0.0`):** [`NeuralCodes/Conjecture313.lean`](NeuralCodes/Conjecture313.lean) (`disprove_conjecture_3_13`, 833 lines, `0 sorry`) constructs a $7$-neuron, $14$-codeword counterexample to Conjecture 3.13.

---

## Citation

```bibtex
@misc{Liu2026FiveNeuronSharpThreshold,
  author       = {Weida Liu},
  title        = {Sharp Threshold for Non-Monotonicity of Closed Convexity and Locally Good Non-Convex Neural Codes},
  year         = {2026},
  publisher    = {Zenodo},
  doi          = {10.5281/zenodo.24598229},
  url          = {https://doi.org/10.5281/zenodo.24598229},
  note         = {Lean 4 formal verification and preprint, GitHub: https://github.com/liuweid95-hash/neural-codes-six-neurons}
}
```

## Acknowledgments and Formalization Note

AI assistants (Gemini / Antigravity) were used for exploratory combinatorial search and Lean 4 formalization engineering. All combinatorial, geometric, and logical claims of Theorem 1.2 were independently machine-verified from first principles by the Lean 4 kernel (`0 sorry`, standard axioms only), and the author takes full responsibility for the mathematical content.
