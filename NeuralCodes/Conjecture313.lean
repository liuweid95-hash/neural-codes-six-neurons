import Mathlib

/-!
# Disproof of Conjecture 3.13 (Gambacini–Jeffs–Macdonald–Shiu, 2021)

We exhibit a 7-neuron, 14-codeword neural code `C7` (5 maximal codewords):
  `C7 = {23456, 1237, 1247, 1456, 1457, 127, 145, 147, 456, 23, 24, 2, 4, ∅}` (1-indexed)
and prove with zero `sorry` and only standard axioms:
  - Module A (`C7_locallyGood`): every missing nonempty face in `Δ(C7) \ C7` (all 46 of them)
    has an elementary collapsible link (verified by kernel `decide` + soundness lemma).
  - Module B (`IsOpenConvex.restrict`, `IsClosedConvex.restrict`): restriction along an injection
    preserves open convexity and closed convexity.
  - Module C (`C4_not_open_convex`, `C6_not_closed_convex`): `C7` restricts to `C4` (non-open-convex,
    Lienkaemper–Shiu–Woodstock 2017) and `C6` (non-closed-convex, Goldrup–Phillipson 2020).
-/

open Set Metric Filter

namespace NeuralCodeConjecture313

abbrev Codeword (n : ℕ) := Finset (Fin n)
abbrev NeuralCode (n : ℕ) := Finset (Codeword n)

noncomputable def codewordAt {n d : ℕ} (U : Fin n → Set (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) : Codeword n := by
  classical
  exact Finset.univ.filter (fun i => x ∈ U i)

def Realizes {n d : ℕ} (U : Fin n → Set (EuclideanSpace ℝ (Fin d))) (C : NeuralCode n) : Prop :=
  ∀ σ : Codeword n, σ ∈ C ↔ ∃ x : EuclideanSpace ℝ (Fin d), codewordAt U x = σ

def IsOpenConvex {n : ℕ} (C : NeuralCode n) : Prop :=
  ∃ (d : ℕ) (U : Fin n → Set (EuclideanSpace ℝ (Fin d))),
    (∀ i, IsOpen (U i) ∧ Convex ℝ (U i)) ∧ Realizes U C

def IsClosedConvex {n : ℕ} (C : NeuralCode n) : Prop :=
  ∃ (d : ℕ) (U : Fin n → Set (EuclideanSpace ℝ (Fin d))),
    (∀ i, IsClosed (U i) ∧ Convex ℝ (U i)) ∧ Realizes U C

/-! ## Module B: Restriction preserves open and closed convexity -/

def restrictCode {m n : ℕ} (f : Fin m ↪ Fin n) (C : NeuralCode n) : NeuralCode m :=
  C.image (fun σ => Finset.univ.filter (fun i => f i ∈ σ))

lemma codewordAt_comp {m n d : ℕ} (f : Fin m ↪ Fin n)
    (U : Fin n → Set (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) :
    codewordAt (U ∘ f) x = Finset.univ.filter (fun i => f i ∈ codewordAt U x) := by
  classical
  ext i
  simp [codewordAt]

theorem Realizes.restrict {m n d : ℕ} {U : Fin n → Set (EuclideanSpace ℝ (Fin d))}
    {C : NeuralCode n} (hU : Realizes U C) (f : Fin m ↪ Fin n) :
    Realizes (U ∘ f) (restrictCode f C) := by
  intro τ
  constructor
  · intro hτ
    rcases Finset.mem_image.mp hτ with ⟨σ, hσ, rfl⟩
    rcases (hU σ).mp hσ with ⟨x, hx⟩
    exact ⟨x, by rw [codewordAt_comp, hx]⟩
  · rintro ⟨x, hx⟩
    have hmem : codewordAt U x ∈ C := (hU (codewordAt U x)).mpr ⟨x, rfl⟩
    refine Finset.mem_image.mpr ⟨codewordAt U x, hmem, ?_⟩
    rw [← codewordAt_comp, hx]

theorem IsOpenConvex.restrict {m n : ℕ} {C : NeuralCode n} (h : IsOpenConvex C)
    (f : Fin m ↪ Fin n) : IsOpenConvex (restrictCode f C) := by
  rcases h with ⟨d, U, hU, hR⟩
  exact ⟨d, U ∘ f, fun i => hU (f i), hR.restrict f⟩

theorem IsClosedConvex.restrict {m n : ℕ} {C : NeuralCode n} (h : IsClosedConvex C)
    (f : Fin m ↪ Fin n) : IsClosedConvex (restrictCode f C) := by
  rcases h with ⟨d, U, hU, hR⟩
  exact ⟨d, U ∘ f, fun i => hU (f i), hR.restrict f⟩

/-! ## Module A: Simplicial complex, links, elementary collapsibility, and C7_locallyGood -/

def deltaOf {n : ℕ} (C : NeuralCode n) : Finset (Codeword n) :=
  C.biUnion Finset.powerset

def linkOf {n : ℕ} (Δ : Finset (Codeword n)) (σ : Codeword n) : Finset (Codeword n) :=
  Δ.filter (fun τ => τ.Nonempty ∧ Disjoint τ σ ∧ (τ ∪ σ) ∈ Δ)

def isFreePair {n : ℕ} (K : Finset (Codeword n)) (τ σ : Codeword n) : Bool :=
  decide (τ ∈ K ∧ σ ∈ K ∧ τ ⊂ σ ∧ σ.card = τ.card + 1 ∧ (K.filter (fun ρ => τ ⊆ ρ)).card = 2)

def elemCollapse {n : ℕ} (K : Finset (Codeword n)) (τ σ : Codeword n) : Finset (Codeword n) :=
  (K.erase σ).erase τ

inductive Collapsible {n : ℕ} : Finset (Codeword n) → Prop
  | point (v : Fin n) : Collapsible {{v}}
  | step {K : Finset (Codeword n)} {τ σ : Codeword n} :
      isFreePair K τ σ = true →
      Collapsible (elemCollapse K τ σ) →
      Collapsible K

def verifyCollapse {n : ℕ} (K : Finset (Codeword n))
    (steps : List (Codeword n × Codeword n)) (v : Fin n) : Bool :=
  match steps with
  | [] => decide (K = {{v}})
  | (τ, σ) :: rest =>
    if isFreePair K τ σ then verifyCollapse (elemCollapse K τ σ) rest v else false

theorem verifyCollapse_sound {n : ℕ} :
    ∀ (steps : List (Codeword n × Codeword n)) (K : Finset (Codeword n)) (v : Fin n),
      verifyCollapse K steps v = true → Collapsible K
  | [], K, v, h => by
      simp only [verifyCollapse, decide_eq_true_eq] at h
      subst h
      exact Collapsible.point v
  | (τ, σ) :: rest, K, v, h => by
      simp only [verifyCollapse] at h
      split at h
      · exact Collapsible.step ‹_› (verifyCollapse_sound rest _ v h)
      · contradiction

def LocallyGood {n : ℕ} (C : NeuralCode n) : Prop :=
  ∀ σ ∈ deltaOf C, σ.Nonempty → σ ∉ C → Collapsible (linkOf (deltaOf C) σ)

def C7 : NeuralCode 7 :=
  { {1, 2, 3, 4, 5}, {0, 1, 2, 6}, {0, 1, 3, 6}, {0, 3, 4, 5}, {0, 3, 4, 6},
    {0, 1, 6}, {0, 3, 4}, {0, 3, 6}, {3, 4, 5}, {1, 2}, {1, 3}, {1}, {3}, ∅ }

def C4 : NeuralCode 5 :=
  { {1, 2, 3, 4}, {0, 1, 2}, {0, 1, 3}, {0, 3, 4},
    {0, 1}, {0, 3}, {1, 2}, {1, 3}, {3, 4}, {1}, {3}, ∅ }

def C6 : NeuralCode 5 :=
  { {0, 1, 2}, {0, 1, 4}, {0, 3, 4}, {1, 2, 3},
    {0, 1}, {0, 4}, {1, 2}, {3}, ∅ }

def embC4 : Fin 5 ↪ Fin 7 :=
  ⟨fun i => ⟨i.val, by omega⟩, fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩

def embC6Fun : Fin 5 → Fin 7
  | ⟨0, _⟩ => 4
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 6
  | ⟨3, _⟩ => 1
  | ⟨4, _⟩ => 5

def embC6 : Fin 5 ↪ Fin 7 :=
  ⟨embC6Fun, by decide⟩

theorem restrict_C7_eq_C4 : restrictCode embC4 C7 = C4 := by decide
theorem restrict_C7_eq_C6 : restrictCode embC6 C7 = C6 := by decide

def witnessTableC7 : List (Codeword 7 × List (Codeword 7 × Codeword 7) × Fin 7) :=
[
  ({0}, ([({2, 6}, {1, 2, 6}), ({1, 6}, {1, 3, 6}), ({4, 5}, {3, 4, 5}), ({4, 6}, {3, 4, 6}), ({2}, {1, 2}), ({1}, {1, 3}), ({4}, {3, 4}), ({5}, {3, 5}), ({6}, {3, 6})], 3)),
  ({2}, ([({3, 4, 5}, {1, 3, 4, 5}), ({1, 6}, {0, 1, 6}), ({3, 4}, {1, 3, 4}), ({3, 5}, {1, 3, 5}), ({4, 5}, {1, 4, 5}), ({6}, {0, 6}), ({0}, {0, 1}), ({3}, {1, 3}), ({4}, {1, 4}), ({5}, {1, 5})], 1)),
  ({4}, ([({2, 3, 5}, {1, 2, 3, 5}), ({0, 5}, {0, 3, 5}), ({3, 6}, {0, 3, 6}), ({2, 3}, {1, 2, 3}), ({2, 5}, {1, 2, 5}), ({3, 5}, {1, 3, 5}), ({6}, {0, 6}), ({0}, {0, 3}), ({2}, {1, 2}), ({3}, {1, 3}), ({5}, {1, 5})], 1)),
  ({5}, ([({2, 3, 4}, {1, 2, 3, 4}), ({0, 4}, {0, 3, 4}), ({2, 3}, {1, 2, 3}), ({2, 4}, {1, 2, 4}), ({3, 4}, {1, 3, 4}), ({0}, {0, 3}), ({2}, {1, 2}), ({3}, {1, 3}), ({4}, {1, 4})], 1)),
  ({6}, ([({1, 2}, {0, 1, 2}), ({1, 3}, {0, 1, 3}), ({3, 4}, {0, 3, 4}), ({1}, {0, 1}), ({2}, {0, 2}), ({3}, {0, 3}), ({4}, {0, 4})], 0)),
  ({0, 1}, ([({2}, {2, 6}), ({6}, {3, 6})], 3)),
  ({0, 2}, ([({6}, {1, 6})], 1)),
  ({0, 3}, ([({1}, {1, 6}), ({5}, {4, 5}), ({6}, {4, 6})], 4)),
  ({0, 4}, ([({5}, {3, 5}), ({6}, {3, 6})], 3)),
  ({0, 5}, ([({4}, {3, 4})], 3)),
  ({0, 6}, ([({2}, {1, 2}), ({1}, {1, 3}), ({4}, {3, 4})], 3)),
  ({1, 4}, ([({3, 5}, {2, 3, 5}), ({3}, {2, 3}), ({5}, {2, 5})], 2)),
  ({1, 5}, ([({3, 4}, {2, 3, 4}), ({3}, {2, 3}), ({4}, {2, 4})], 2)),
  ({1, 6}, ([({2}, {0, 2}), ({3}, {0, 3})], 0)),
  ({2, 3}, ([({4, 5}, {1, 4, 5}), ({4}, {1, 4}), ({5}, {1, 5})], 1)),
  ({2, 4}, ([({3, 5}, {1, 3, 5}), ({3}, {1, 3}), ({5}, {1, 5})], 1)),
  ({2, 5}, ([({3, 4}, {1, 3, 4}), ({3}, {1, 3}), ({4}, {1, 4})], 1)),
  ({2, 6}, ([({1}, {0, 1})], 0)),
  ({3, 4}, ([({2, 5}, {1, 2, 5}), ({6}, {0, 6}), ({0}, {0, 5}), ({2}, {1, 2}), ({5}, {1, 5})], 1)),
  ({3, 5}, ([({2, 4}, {1, 2, 4}), ({0}, {0, 4}), ({2}, {1, 2}), ({4}, {1, 4})], 1)),
  ({3, 6}, ([({1}, {0, 1}), ({4}, {0, 4})], 0)),
  ({4, 5}, ([({2, 3}, {1, 2, 3}), ({0}, {0, 3}), ({2}, {1, 2}), ({3}, {1, 3})], 1)),
  ({4, 6}, ([({3}, {0, 3})], 0)),
  ({0, 1, 2}, ([], 6)),
  ({0, 1, 3}, ([], 6)),
  ({0, 2, 6}, ([], 1)),
  ({0, 3, 5}, ([], 4)),
  ({0, 4, 5}, ([], 3)),
  ({0, 4, 6}, ([], 3)),
  ({1, 2, 3}, ([({5}, {4, 5})], 4)),
  ({1, 2, 4}, ([({5}, {3, 5})], 3)),
  ({1, 2, 5}, ([({4}, {3, 4})], 3)),
  ({1, 2, 6}, ([], 0)),
  ({1, 3, 4}, ([({5}, {2, 5})], 2)),
  ({1, 3, 5}, ([({4}, {2, 4})], 2)),
  ({1, 3, 6}, ([], 0)),
  ({1, 4, 5}, ([({3}, {2, 3})], 2)),
  ({2, 3, 4}, ([({5}, {1, 5})], 1)),
  ({2, 3, 5}, ([({4}, {1, 4})], 1)),
  ({2, 4, 5}, ([({3}, {1, 3})], 1)),
  ({3, 4, 6}, ([], 0)),
  ({1, 2, 3, 4}, ([], 5)),
  ({1, 2, 3, 5}, ([], 4)),
  ({1, 2, 4, 5}, ([], 3)),
  ({1, 3, 4, 5}, ([], 2)),
  ({2, 3, 4, 5}, ([], 1))
]

def checkAllWitnessesC7 : Bool :=
  let Δ := deltaOf C7
  witnessTableC7.all fun p => verifyCollapse (linkOf Δ p.1) p.2.1 p.2.2

set_option maxRecDepth 20000 in
private lemma C7_missing_subset_table :
    ∀ σ ∈ (deltaOf C7).filter (fun σ => σ.Nonempty ∧ σ ∉ C7),
      (witnessTableC7.find? (fun p => p.1 == σ)).isSome = true := by decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 50000 in
private lemma C7_all_witnesses_valid : checkAllWitnessesC7 = true := by decide

theorem C7_locallyGood : LocallyGood C7 := by
  intro σ hΔ hne hnotC
  have hmem : σ ∈ (deltaOf C7).filter (fun σ => σ.Nonempty ∧ σ ∉ C7) :=
    Finset.mem_filter.mpr ⟨hΔ, hne, hnotC⟩
  have hsome := C7_missing_subset_table σ hmem
  cases hfind : witnessTableC7.find? (fun p => p.1 == σ) with
  | none =>
      rw [hfind] at hsome
      exact absurd hsome Bool.false_ne_true
  | some p =>
      rcases p with ⟨σ', steps, v⟩
      have hmem_tbl : (σ', steps, v) ∈ witnessTableC7 := List.mem_of_find?_eq_some hfind
      have hbeq := List.find?_some hfind
      have heq : σ' = σ := beq_iff_eq.mp (by simpa using hbeq)
      subst heq
      have hvalid := List.all_eq_true.mp C7_all_witnesses_valid (σ', steps, v) hmem_tbl
      exact verifyCollapse_sound steps _ v hvalid

/-! ## Helper lemmas for Module C -/

lemma mem_codewordAt_iff {n d : ℕ} (U : Fin n → Set (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    i ∈ codewordAt U x ↔ x ∈ U i := by
  classical
  simp [codewordAt]

/-- Connectedness of `[0, 1]` for two closed sets covering a segment. -/
lemma exists_inter_on_segment_closed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A B : Set E} (hA : IsClosed A) (hB : IsClosed B)
    {x y : E} (hx : x ∈ A) (hy : y ∈ B)
    (hcov : ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • x + t • y ∈ A ∪ B) :
    ∃ t ∈ Icc (0 : ℝ) 1, (1 - t) • x + t • y ∈ A ∩ B := by
  let γ : ℝ → E := fun t => (1 - t) • x + t • y
  have hcont : Continuous γ := by fun_prop
  by_contra hnone
  push Not at hnone
  have hsub : Icc (0 : ℝ) 1 ⊆ γ ⁻¹' A ∪ γ ⁻¹' B := fun t ht => hcov t ht
  have hdisj : Icc (0 : ℝ) 1 ∩ (γ ⁻¹' A ∩ γ ⁻¹' B) = ∅ := by
    ext t
    simp only [mem_inter_iff, mem_empty_iff_false, iff_false]
    rintro ⟨ht, htA, htB⟩
    exact hnone t ht ⟨htA, htB⟩
  have hconn := isPreconnected_iff_subset_of_disjoint_closed.mp
    (isPreconnected_Icc (a := (0 : ℝ)) (b := 1))
    (γ ⁻¹' A) (γ ⁻¹' B) (hA.preimage hcont) (hB.preimage hcont) hsub hdisj
  rcases hconn with hL | hR
  · have h1A : (1 : ℝ) ∈ γ ⁻¹' A := hL (right_mem_Icc.mpr zero_le_one)
    have h1B : (1 : ℝ) ∈ γ ⁻¹' B := by show γ 1 ∈ B; simp [γ, hy]
    exact hnone 1 (right_mem_Icc.mpr zero_le_one) ⟨h1A, h1B⟩
  · have h0A : (0 : ℝ) ∈ γ ⁻¹' A := by show γ 0 ∈ A; simp [γ, hx]
    have h0B : (0 : ℝ) ∈ γ ⁻¹' B := hR (left_mem_Icc.mpr zero_le_one)
    exact hnone 0 (left_mem_Icc.mpr zero_le_one) ⟨h0A, h0B⟩

/-- Connectedness of `[0, 1]` for two open sets covering a segment. -/
lemma exists_inter_on_segment_open {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A B : Set E} (hA : IsOpen A) (hB : IsOpen B)
    {x y : E} (hx : x ∈ A) (hy : y ∈ B)
    (hcov : ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • x + t • y ∈ A ∪ B) :
    ∃ t ∈ Icc (0 : ℝ) 1, (1 - t) • x + t • y ∈ A ∩ B := by
  let γ : ℝ → E := fun t => (1 - t) • x + t • y
  have hcont : Continuous γ := by fun_prop
  by_contra hnone
  push Not at hnone
  have hsub : Icc (0 : ℝ) 1 ⊆ γ ⁻¹' A ∪ γ ⁻¹' B := fun t ht => hcov t ht
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 ∩ γ ⁻¹' A := by
    refine ⟨left_mem_Icc.mpr zero_le_one, ?_⟩
    show γ 0 ∈ A; simp [γ, hx]
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 ∩ γ ⁻¹' B := by
    refine ⟨right_mem_Icc.mpr zero_le_one, ?_⟩
    show γ 1 ∈ B; simp [γ, hy]
  have hconn := isPreconnected_Icc (a := (0 : ℝ)) (b := 1)
  have hne := hconn (γ ⁻¹' A) (γ ⁻¹' B) (hA.preimage hcont) (hB.preimage hcont) hsub
    ⟨0, h0⟩ ⟨1, h1⟩
  rcases hne with ⟨t, ht, htA, htB⟩
  exact hnone t ht ⟨htA, htB⟩

/-- Open convex set property: if `q ∈ closure W`, `p ∈ W`, `W` is open convex, then `openSegment ℝ q p ⊆ W`. -/
lemma openSegment_subset_of_mem_closure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {W : Set E} (hWopen : IsOpen W) (hWconv : Convex ℝ W)
    {q p : E} (hq : q ∈ closure W) (hp : p ∈ W)
    {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    (1 - a) • q + a • p ∈ W := by
  rcases Metric.isOpen_iff.mp hWopen p hp with ⟨ε, hε, hball⟩
  have h1ma : 0 < 1 - a := by linarith
  have hδ : 0 < a * ε / (1 - a) := by positivity
  rcases Metric.mem_closure_iff.mp hq (a * ε / (1 - a)) hδ with ⟨w, hwW, hqw⟩
  let p' : E := p + ((1 - a) / a) • (q - w)
  have hp' : p' ∈ W := by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : p' - p = ((1 - a) / a) • (q - w) := by simp [p']
    rw [hsub, norm_smul, Real.norm_of_nonneg (by positivity)]
    have hqw' : ‖q - w‖ < a * ε / (1 - a) := by rwa [← dist_eq_norm]
    have hne_a : a ≠ 0 := ne_of_gt ha0
    have hne_1ma : 1 - a ≠ 0 := ne_of_gt h1ma
    calc ((1 - a) / a) * ‖q - w‖
        < ((1 - a) / a) * (a * ε / (1 - a)) := by
          exact mul_lt_mul_of_pos_left hqw' (by positivity)
      _ = ε := by field_simp
  have hcomb : (1 - a) • q + a • p = (1 - a) • w + a • p' := by
    simp only [p', smul_add, smul_smul, smul_sub]
    have hne_a : a ≠ 0 := ne_of_gt ha0
    have hcancel : a * ((1 - a) / a) = 1 - a := by field_simp
    rw [hcancel]
    abel
  rw [hcomb]
  exact hWconv hwW hp' (by linarith) (by linarith) (by ring)

/-! ## Module C1: C6 is not closed convex (10-line distance-contraction proof) -/

private lemma C6_0_sub : ∀ σ ∈ C6, (0 : Fin 5) ∈ σ → (1 : Fin 5) ∈ σ ∨ (4 : Fin 5) ∈ σ := by decide
private lemma C6_1_sub : ∀ σ ∈ C6, (1 : Fin 5) ∈ σ → (0 : Fin 5) ∈ σ ∨ (2 : Fin 5) ∈ σ := by decide
private lemma C6_no_24 : ∀ σ ∈ C6, ¬ ((2 : Fin 5) ∈ σ ∧ (4 : Fin 5) ∈ σ) := by decide
private lemma C6_no_013 : ∀ σ ∈ C6, ¬ ((0 : Fin 5) ∈ σ ∧ (1 : Fin 5) ∈ σ ∧ (3 : Fin 5) ∈ σ) := by decide
private lemma C6_no_134 : ∀ σ ∈ C6, ¬ ((1 : Fin 5) ∈ σ ∧ (3 : Fin 5) ∈ σ ∧ (4 : Fin 5) ∈ σ) := by decide
private lemma C6_no_023 : ∀ σ ∈ C6, ¬ ((0 : Fin 5) ∈ σ ∧ (2 : Fin 5) ∈ σ ∧ (3 : Fin 5) ∈ σ) := by decide
private lemma C6_012_in : ({0, 1, 2} : Codeword 5) ∈ C6 := by decide
private lemma C6_034_in : ({0, 3, 4} : Codeword 5) ∈ C6 := by decide
private lemma C6_123_in : ({1, 2, 3} : Codeword 5) ∈ C6 := by decide

set_option maxHeartbeats 800000 in
theorem C6_not_closed_convex : ¬ IsClosedConvex C6 := by
  rintro ⟨d, U, hU, hR⟩
  have hUcl : ∀ i, IsClosed (U i) := fun i => (hU i).1
  have hUcv : ∀ i, Convex ℝ (U i) := fun i => (hU i).2
  have hcw_mem : ∀ x, codewordAt U x ∈ C6 := fun x => (hR _).mpr ⟨x, rfl⟩
  have h0_sub : U 0 ⊆ U 1 ∪ U 4 := fun x hx => by
    have := C6_0_sub _ (hcw_mem x) ((mem_codewordAt_iff U x 0).mpr hx)
    simpa [mem_codewordAt_iff] using this
  have h1_sub : U 1 ⊆ U 0 ∪ U 2 := fun x hx => by
    have := C6_1_sub _ (hcw_mem x) ((mem_codewordAt_iff U x 1).mpr hx)
    simpa [mem_codewordAt_iff] using this
  have hno_24 : ∀ x, ¬ (x ∈ U 2 ∧ x ∈ U 4) := fun x hx =>
    C6_no_24 _ (hcw_mem x) ⟨(mem_codewordAt_iff U x 2).mpr hx.1, (mem_codewordAt_iff U x 4).mpr hx.2⟩
  have hno_013 : ∀ x, ¬ (x ∈ U 0 ∧ x ∈ U 1 ∧ x ∈ U 3) := fun x hx =>
    C6_no_013 _ (hcw_mem x)
      ⟨(mem_codewordAt_iff U x 0).mpr hx.1, (mem_codewordAt_iff U x 1).mpr hx.2.1,
       (mem_codewordAt_iff U x 3).mpr hx.2.2⟩
  have hno_134 : ∀ x, ¬ (x ∈ U 1 ∧ x ∈ U 3 ∧ x ∈ U 4) := fun x hx =>
    C6_no_134 _ (hcw_mem x)
      ⟨(mem_codewordAt_iff U x 1).mpr hx.1, (mem_codewordAt_iff U x 3).mpr hx.2.1,
       (mem_codewordAt_iff U x 4).mpr hx.2.2⟩
  have hno_023 : ∀ x, ¬ (x ∈ U 0 ∧ x ∈ U 2 ∧ x ∈ U 3) := fun x hx =>
    C6_no_023 _ (hcw_mem x)
      ⟨(mem_codewordAt_iff U x 0).mpr hx.1, (mem_codewordAt_iff U x 2).mpr hx.2.1,
       (mem_codewordAt_iff U x 3).mpr hx.2.2⟩
  -- Pick witness points x0 ∈ U0∩U1∩U2, y ∈ U0∩U3∩U4, z ∈ U1∩U2∩U3
  rcases (hR _).mp C6_012_in with ⟨x0, hx0⟩
  rcases (hR _).mp C6_034_in with ⟨y, hy⟩
  rcases (hR _).mp C6_123_in with ⟨z, hz⟩
  have hx0_mem : x0 ∈ U 0 ∩ U 1 ∩ U 2 := by
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> rw [← mem_codewordAt_iff, hx0] <;> simp
  have hy_mem : y ∈ U 0 ∩ U 3 ∩ U 4 := by
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> rw [← mem_codewordAt_iff, hy] <;> simp
  have hz_mem : z ∈ U 1 ∩ U 2 ∩ U 3 := by
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> rw [← mem_codewordAt_iff, hz] <;> simp
  -- Compact sets K and L
  let R : ℝ := max (dist x0 y) (dist z y)
  let K : Set (EuclideanSpace ℝ (Fin d)) := (U 0 ∩ U 1 ∩ U 2) ∩ closedBall y R
  let L : Set (EuclideanSpace ℝ (Fin d)) := segment ℝ y z
  have hK_closed : IsClosed K :=
    (((hUcl 0).inter (hUcl 1)).inter (hUcl 2)).inter isClosed_closedBall
  have hK_compact : IsCompact K :=
    (isCompact_closedBall y R).of_isClosed_subset hK_closed inter_subset_right
  have hL_compact : IsCompact L := by
    have hseg : L = (fun t : ℝ => (1 - t) • y + t • z) '' Icc 0 1 := segment_eq_image ℝ y z
    rw [hseg]
    exact isCompact_Icc.image (by fun_prop)
  have hK_ne : K.Nonempty := ⟨x0, hx0_mem, Metric.mem_closedBall.mpr (le_max_left _ _)⟩
  have hL_ne : L.Nonempty := ⟨y, left_mem_segment ℝ y z⟩
  have hKL_compact : IsCompact (K ×ˢ L) := hK_compact.prod hL_compact
  have hKL_ne : (K ×ˢ L).Nonempty := hK_ne.prod hL_ne
  -- Minimize dist on K ×ˢ L
  have hdist_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) => dist p.1 p.2) (K ×ˢ L) :=
    continuous_dist.continuousOn
  rcases hKL_compact.exists_isMinOn hKL_ne hdist_cont with ⟨⟨xm, qm⟩, ⟨hxmK, hqmL⟩, hmin⟩
  have hL_sub_U3 : L ⊆ U 3 := (hUcv 3).segment_subset hy_mem.1.2 hz_mem.2
  have hdm_pos : 0 < dist xm qm := by
    rw [dist_pos]
    intro heq
    rw [heq] at hxmK
    exact hno_013 qm ⟨hxmK.1.1.1, hxmK.1.1.2, hL_sub_U3 hqmL⟩
  -- Step 1: on segment xm..y ⊆ U0 ⊆ U1 ∪ U4, find w' ∈ U0 ∩ U1 ∩ U4
  have hxm_y_cov : ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • xm + t • y ∈ U 1 ∪ U 4 := by
    intro t ht
    apply h0_sub
    exact hUcv 0 hxmK.1.1.1 hy_mem.1.1 (by linarith [ht.2]) ht.1 (by ring)
  rcases exists_inter_on_segment_closed (hUcl 1) (hUcl 4) hxmK.1.1.2 hy_mem.2 hxm_y_cov with
    ⟨t, ht, hw1, hw4⟩
  let w' : EuclideanSpace ℝ (Fin d) := (1 - t) • xm + t • y
  have hw0 : w' ∈ U 0 := hUcv 0 hxmK.1.1.1 hy_mem.1.1 (by linarith [ht.2]) ht.1 (by ring)
  have ht_pos : 0 < t := by
    rcases eq_or_lt_of_le ht.1 with rfl | hpos
    · simp only [sub_zero, one_smul, zero_smul, add_zero] at hw4
      exact absurd ⟨hxmK.1.2, hw4⟩ (hno_24 xm)
    · exact hpos
  have ht_lt1 : t < 1 := by
    rcases eq_or_lt_of_le ht.2 with rfl | hlt
    · simp only [sub_self, zero_smul, one_smul, zero_add] at hw1
      exact absurd ⟨hw1, hy_mem.1.2, hy_mem.2⟩ (hno_134 y)
    · exact hlt
  -- Step 2: on segment w'..z ⊆ U1 ⊆ U0 ∪ U2, find x' ∈ U0 ∩ U1 ∩ U2
  have hw_z_cov : ∀ s ∈ Icc (0 : ℝ) 1, (1 - s) • w' + s • z ∈ U 0 ∪ U 2 := by
    intro s hs
    apply h1_sub
    exact hUcv 1 hw1 hz_mem.1.1 (by linarith [hs.2]) hs.1 (by ring)
  rcases exists_inter_on_segment_closed (hUcl 0) (hUcl 2) hw0 hz_mem.1.2 hw_z_cov with
    ⟨s, hs, hx'0, hx'2⟩
  let x' : EuclideanSpace ℝ (Fin d) := (1 - s) • w' + s • z
  have hx'1 : x' ∈ U 1 := hUcv 1 hw1 hz_mem.1.1 (by linarith [hs.2]) hs.1 (by ring)
  have hs_pos : 0 < s := by
    rcases eq_or_lt_of_le hs.1 with rfl | hpos
    · simp only [sub_zero, one_smul, zero_smul, add_zero] at hx'2
      exact absurd ⟨hx'2, hw4⟩ (hno_24 w')
    · exact hpos
  have hs_lt1 : s < 1 := by
    rcases eq_or_lt_of_le hs.2 with rfl | hlt
    · simp only [sub_self, zero_smul, one_smul, zero_add] at hx'0
      exact absurd ⟨hx'0, hz_mem.1.2, hz_mem.2⟩ (hno_023 z)
    · exact hlt
  -- Show x' ∈ K using convexity of closedBall y R
  have hball_cv : Convex ℝ (closedBall y R) := convex_closedBall y R
  have hy_ball : y ∈ closedBall y R := by
    rw [Metric.mem_closedBall, dist_self]
    exact le_trans dist_nonneg (le_max_left _ _)
  have hz_ball : z ∈ closedBall y R := Metric.mem_closedBall.mpr (le_max_right _ _)
  have hw'_ball : w' ∈ closedBall y R :=
    hball_cv hxmK.2 hy_ball (by linarith) ht.1 (by ring)
  have hx'_ball : x' ∈ closedBall y R :=
    hball_cv hw'_ball hz_ball (by linarith) hs.1 (by ring)
  have hx'_K : x' ∈ K := ⟨⟨⟨hx'0, hx'1⟩, hx'2⟩, hx'_ball⟩
  -- Construct q2 ∈ L with dist x' q2 = (1 - s) * (1 - t) * dist xm qm < dist xm qm
  have hL_cv : Convex ℝ L := convex_segment y z
  let q1 : EuclideanSpace ℝ (Fin d) := (1 - t) • qm + t • y
  have hq1_L : q1 ∈ L := hL_cv hqmL (left_mem_segment ℝ y z) (by linarith) ht.1 (by ring)
  let q2 : EuclideanSpace ℝ (Fin d) := (1 - s) • q1 + s • z
  have hq2_L : q2 ∈ L := hL_cv hq1_L (right_mem_segment ℝ y z) (by linarith) hs.1 (by ring)
  have hdiff : x' - q2 = ((1 - s) * (1 - t)) • (xm - qm) := by
    simp only [x', w', q2, q1]
    module
  have hdist_eq : dist x' q2 = ((1 - s) * (1 - t)) * dist xm qm := by
    rw [dist_eq_norm, dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg (by nlinarith)]
  have hfactor_lt1 : (1 - s) * (1 - t) < 1 := by nlinarith
  have hdist_lt : dist x' q2 < dist xm qm := by
    rw [hdist_eq]
    nlinarith
  have hle : dist xm qm ≤ dist x' q2 :=
    isMinOn_iff.mp hmin (x', q2) (Set.mk_mem_prod hx'_K hq2_L)
  linarith

/-! ## Module C2: C4 is not open convex (LSW Lemma 3.2 + Theorem 3.1) -/

private lemma C4_0_sub : ∀ σ ∈ C4, (0 : Fin 5) ∈ σ → (1 : Fin 5) ∈ σ ∨ (3 : Fin 5) ∈ σ := by decide
private lemma C4_no_01234 : ∀ σ ∈ C4, ¬ ((0 : Fin 5) ∈ σ ∧ (1 : Fin 5) ∈ σ ∧ (2 : Fin 5) ∈ σ ∧ (3 : Fin 5) ∈ σ ∧ (4 : Fin 5) ∈ σ) := by decide
private lemma C4_123_to_4 : ∀ σ ∈ C4, (1 : Fin 5) ∈ σ → (2 : Fin 5) ∈ σ → (3 : Fin 5) ∈ σ → (4 : Fin 5) ∈ σ := by decide
private lemma C4_134_to_2 : ∀ σ ∈ C4, (1 : Fin 5) ∈ σ → (3 : Fin 5) ∈ σ → (4 : Fin 5) ∈ σ → (2 : Fin 5) ∈ σ := by decide
private lemma C4_012_in : ({0, 1, 2} : Codeword 5) ∈ C4 := by decide
private lemma C4_034_in : ({0, 3, 4} : Codeword 5) ∈ C4 := by decide
private lemma C4_1234_in : ({1, 2, 3, 4} : Codeword 5) ∈ C4 := by decide

theorem C4_not_open_convex : ¬ IsOpenConvex C4 := by
  rintro ⟨d, U, hU, hR⟩
  have hUop : ∀ i, IsOpen (U i) := fun i => (hU i).1
  have hUcv : ∀ i, Convex ℝ (U i) := fun i => (hU i).2
  have hcw_mem : ∀ x, codewordAt U x ∈ C4 := fun x => (hR _).mpr ⟨x, rfl⟩
  -- Define W1, W2, W3, W123
  let W1 : Set (EuclideanSpace ℝ (Fin d)) := U 1 ∩ U 2
  let W2 : Set (EuclideanSpace ℝ (Fin d)) := U 1 ∩ U 3
  let W3 : Set (EuclideanSpace ℝ (Fin d)) := U 3 ∩ U 4
  let W123 : Set (EuclideanSpace ℝ (Fin d)) := U 1 ∩ U 2 ∩ U 3 ∩ U 4
  have hW1_op : IsOpen W1 := (hUop 1).inter (hUop 2)
  have hW2_op : IsOpen W2 := (hUop 1).inter (hUop 3)
  have hW3_op : IsOpen W3 := (hUop 3).inter (hUop 4)
  have hW123_op : IsOpen W123 := (((hUop 1).inter (hUop 2)).inter (hUop 3)).inter (hUop 4)
  have hW1_cv : Convex ℝ W1 := (hUcv 1).inter (hUcv 2)
  have hW2_cv : Convex ℝ W2 := (hUcv 1).inter (hUcv 3)
  have hW3_cv : Convex ℝ W3 := (hUcv 3).inter (hUcv 4)
  have hW123_cv : Convex ℝ W123 := (((hUcv 1).inter (hUcv 2)).inter (hUcv 3)).inter (hUcv 4)
  have hW1_inter_W2 : ∀ x, x ∈ W1 → x ∈ W2 → x ∈ W123 := by
    intro x hx1 hx2
    have h4 : x ∈ U 4 := (mem_codewordAt_iff U x 4).mp <|
      C4_123_to_4 _ (hcw_mem x) ((mem_codewordAt_iff U x 1).mpr hx1.1)
        ((mem_codewordAt_iff U x 2).mpr hx1.2) ((mem_codewordAt_iff U x 3).mpr hx2.2)
    exact ⟨⟨⟨hx1.1, hx1.2⟩, hx2.2⟩, h4⟩
  have hW3_inter_W2 : ∀ x, x ∈ W3 → x ∈ W2 → x ∈ W123 := by
    intro x hx3 hx2
    have h2 : x ∈ U 2 := (mem_codewordAt_iff U x 2).mp <|
      C4_134_to_2 _ (hcw_mem x) ((mem_codewordAt_iff U x 1).mpr hx2.1)
        ((mem_codewordAt_iff U x 3).mpr hx2.2) ((mem_codewordAt_iff U x 4).mpr hx3.2)
    exact ⟨⟨⟨hx2.1, h2⟩, hx2.2⟩, hx3.2⟩
  have h0_sub : U 0 ⊆ U 1 ∪ U 3 := fun x hx => by
    have := C4_0_sub _ (hcw_mem x) ((mem_codewordAt_iff U x 0).mpr hx)
    simpa [mem_codewordAt_iff] using this
  have h0_disj_W123 : ∀ x, x ∈ U 0 → x ∉ W123 := fun x hx0 hxW =>
    C4_no_01234 _ (hcw_mem x)
      ⟨(mem_codewordAt_iff U x 0).mpr hx0,
       (mem_codewordAt_iff U x 1).mpr hxW.1.1.1,
       (mem_codewordAt_iff U x 2).mpr hxW.1.1.2,
       (mem_codewordAt_iff U x 3).mpr hxW.1.2,
       (mem_codewordAt_iff U x 4).mpr hxW.2⟩
  -- Pick p1 with codeword {0,1,2}, p3 with codeword {0,3,4}, pc with codeword {1,2,3,4}
  rcases (hR _).mp C4_012_in with ⟨p1, hp1⟩
  rcases (hR _).mp C4_034_in with ⟨p3, hp3⟩
  rcases (hR _).mp C4_1234_in with ⟨pc, hpc⟩
  have hp1_0 : p1 ∈ U 0 := by rw [← mem_codewordAt_iff, hp1]; decide
  have hp1_1 : p1 ∈ U 1 := by rw [← mem_codewordAt_iff, hp1]; decide
  have hp1_2 : p1 ∈ U 2 := by rw [← mem_codewordAt_iff, hp1]; decide
  have hp1_not3 : p1 ∉ U 3 := by rw [← mem_codewordAt_iff, hp1]; decide
  have hp3_0 : p3 ∈ U 0 := by rw [← mem_codewordAt_iff, hp3]; decide
  have hp3_not1 : p3 ∉ U 1 := by rw [← mem_codewordAt_iff, hp3]; decide
  have hp3_3 : p3 ∈ U 3 := by rw [← mem_codewordAt_iff, hp3]; decide
  have hp3_4 : p3 ∈ U 4 := by rw [← mem_codewordAt_iff, hp3]; decide
  have hpc_W123 : pc ∈ W123 := by
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩ <;> rw [← mem_codewordAt_iff, hpc] <;> decide
  -- Find p2 = (1 - t0) • p1 + t0 • p3 ∈ U0 ∩ W2 with 0 < t0 < 1
  have hp1_p3_cov : ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • p1 + t • p3 ∈ U 1 ∪ U 3 := by
    intro t ht
    apply h0_sub
    exact hUcv 0 hp1_0 hp3_0 (by linarith [ht.2]) ht.1 (by ring)
  rcases exists_inter_on_segment_open (hUop 1) (hUop 3) hp1_1 hp3_3 hp1_p3_cov with
    ⟨t0, ht0, hp2_1, hp2_3⟩
  let p2 : EuclideanSpace ℝ (Fin d) := (1 - t0) • p1 + t0 • p3
  have hp2_0 : p2 ∈ U 0 := hUcv 0 hp1_0 hp3_0 (by linarith [ht0.2]) ht0.1 (by ring)
  have hp2_W2 : p2 ∈ W2 := ⟨hp2_1, hp2_3⟩
  have ht0_pos : 0 < t0 := by
    rcases eq_or_lt_of_le ht0.1 with rfl | hpos
    · simp at hp2_3
      exact absurd hp2_3 hp1_not3
    · exact hpos
  have ht0_lt1 : t0 < 1 := by
    rcases eq_or_lt_of_le ht0.2 with rfl | hlt
    · simp at hp2_1
      exact absurd hp2_1 hp3_not1
    · exact hlt
  -- Walk along γ(s) = (1 - s) • p2 + s • pc ∈ W2
  let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun s => (1 - s) • p2 + s • pc
  have hγ_cont : Continuous γ := by fun_prop
  have hγ_W2 : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ W2 := fun s hs =>
    hW2_cv hp2_W2 ⟨hpc_W123.1.1.1, hpc_W123.1.2⟩ (by linarith [hs.2]) hs.1 (by ring)
  let S : Set ℝ := {s ∈ Icc (0 : ℝ) 1 | γ s ∉ W123}
  have h0_S : (0 : ℝ) ∈ S := by
    refine ⟨left_mem_Icc.mpr zero_le_one, ?_⟩
    show γ 0 ∉ W123
    have : γ 0 = p2 := by simp [γ]
    rw [this]
    exact h0_disj_W123 p2 hp2_0
  have hS_ne : S.Nonempty := ⟨0, h0_S⟩
  have hS_bdd : BddAbove S := ⟨1, fun s hs => hs.1.2⟩
  have hS_closed : IsClosed S := isClosed_Icc.inter (hW123_op.isClosed_compl.preimage hγ_cont)
  let sStar : ℝ := sSup S
  have hsStar_S : sStar ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
  have hsStar_ge0 : 0 ≤ sStar := hsStar_S.1.1
  have hsStar_lt1 : sStar < 1 := by
    rcases eq_or_lt_of_le hsStar_S.1.2 with heq | hlt
    · have : γ sStar = pc := by simp [γ, heq]
      exact absurd (this ▸ hpc_W123) hsStar_S.2
    · exact hlt
  have hγ_gt_W123 : ∀ s, sStar < s → s ≤ 1 → γ s ∈ W123 := by
    intro s hgt hle
    by_contra hnot
    have hsS : s ∈ S := ⟨⟨by linarith, hle⟩, hnot⟩
    have := le_csSup hS_bdd hsS
    linarith
  let q : EuclideanSpace ℝ (Fin d) := γ sStar
  have hq_W2 : q ∈ W2 := hγ_W2 sStar hsStar_S.1
  have hq_not_W123 : q ∉ W123 := hsStar_S.2
  -- By openness of W2 at q, find δ > 0 small enough
  rcases Metric.isOpen_iff.mp hW2_op q hq_W2 with ⟨ε, hε, hball⟩
  let D : ℝ := ‖p3 - p1‖ + 1
  have hD_pos : 0 < D := by positivity
  let δ : ℝ := min (min (ε / (2 * D)) ((1 - sStar) * min t0 (1 - t0) / 2)) (min t0 (1 - t0) / 2)
  have hδ_pos : 0 < δ := by
    have h1 : 0 < ε / (2 * D) := by positivity
    have h2 : 0 < min t0 (1 - t0) := lt_min ht0_pos (by linarith)
    have h3 : 0 < (1 - sStar) * min t0 (1 - t0) / 2 := by
      have : 0 < 1 - sStar := by linarith
      positivity
    have h4 : 0 < min t0 (1 - t0) / 2 := by positivity
    exact lt_min (lt_min h1 h3) h4
  have hδ_lt_t0 : δ < t0 := by
    have h1 : δ ≤ min t0 (1 - t0) / 2 := min_le_right _ _
    have h2 : min t0 (1 - t0) ≤ t0 := min_le_left _ _
    linarith
  have hδ_lt_1mt0 : δ < 1 - t0 := by
    have h1 : δ ≤ min t0 (1 - t0) / 2 := min_le_right _ _
    have h2 : min t0 (1 - t0) ≤ 1 - t0 := min_le_right _ _
    linarith
  have hδ_norm : δ * ‖p3 - p1‖ < ε := by
    have h1 : δ ≤ ε / (2 * D) := le_trans (min_le_left _ _) (min_le_left _ _)
    have h2 : ‖p3 - p1‖ < D := by simp [D]
    have h3 : δ * ‖p3 - p1‖ ≤ (ε / (2 * D)) * ‖p3 - p1‖ :=
      mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    have h4 : (ε / (2 * D)) * ‖p3 - p1‖ < (ε / (2 * D)) * D :=
      mul_lt_mul_of_pos_left h2 (by positivity)
    have h5 : (ε / (2 * D)) * D = ε / 2 := by field_simp
    linarith
  let l : EuclideanSpace ℝ (Fin d) := q - δ • (p3 - p1)
  let r : EuclideanSpace ℝ (Fin d) := q + δ • (p3 - p1)
  have hl_W2 : l ∈ W2 := by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm]
    have : l - q = -(δ • (p3 - p1)) := by simp [l]
    rw [this, norm_neg, norm_smul, Real.norm_of_nonneg (le_of_lt hδ_pos)]
    exact hδ_norm
  have hr_W2 : r ∈ W2 := by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm]
    have : r - q = δ • (p3 - p1) := by simp [r]
    rw [this, norm_smul, Real.norm_of_nonneg (le_of_lt hδ_pos)]
    exact hδ_norm
  -- Show l ∈ W1 and r ∈ W3 in both cases sStar = 0 and sStar > 0
  have hl_W1 : l ∈ W1 := by
    rcases eq_or_lt_of_le hsStar_ge0 with hzero | hpos
    · -- Case sStar = 0: q = p2 ∈ closure W1, and l = (1 - δ/t0) • q + (δ/t0) • p1
      have hq_cl : q ∈ closure W1 := by
        rw [Metric.mem_closure_iff]
        intro η hη
        let M : ℝ := ‖pc - p2‖ + 1
        let s' : ℝ := min (η / (2 * M)) 1
        have hs'_pos : 0 < s' := lt_min (by positivity) zero_lt_one
        have hs'_le1 : s' ≤ 1 := min_le_right _ _
        have hγs' : γ s' ∈ W1 := by
          have hmem := hγ_gt_W123 s' (by linarith) hs'_le1
          exact ⟨hmem.1.1.1, hmem.1.1.2⟩
        refine ⟨γ s', hγs', ?_⟩
        rw [dist_eq_norm]
        have hdiff : q - γ s' = (-s') • (pc - p2) := by
          simp only [q, γ, ← hzero]
          module
        rw [hdiff, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hs'_pos]
        have hs'_le : s' ≤ η / (2 * M) := min_le_left _ _
        have hM_gt : ‖pc - p2‖ < M := by simp [M]
        have h1 : s' * ‖pc - p2‖ ≤ (η / (2 * M)) * ‖pc - p2‖ :=
          mul_le_mul_of_nonneg_right hs'_le (norm_nonneg _)
        have h2 : (η / (2 * M)) * ‖pc - p2‖ < (η / (2 * M)) * M :=
          mul_lt_mul_of_pos_left hM_gt (by positivity)
        have hM_ne : M ≠ 0 := by positivity
        have h3 : (η / (2 * M)) * M = η / 2 := by field_simp
        linarith
      have hα0 : 0 < δ / t0 := by positivity
      have hα1 : δ / t0 < 1 := (div_lt_one ht0_pos).mpr hδ_lt_t0
      have hl_eq : l = (1 - δ / t0) • q + (δ / t0) • p1 := by
        have hqp2 : q = p2 := by simp [q, γ, ← hzero]
        have ht0_ne : t0 ≠ 0 := ne_of_gt ht0_pos
        rw [show l = q - δ • (p3 - p1) from rfl, hqp2]
        simp only [p2, smul_add, smul_sub, smul_smul]
        have hc1 : (1 - δ / t0) * (1 - t0) + δ / t0 = 1 - t0 + δ := by
          field_simp; ring
        have hc2 : (1 - δ / t0) * t0 = t0 - δ := by
          field_simp
        have h1 : (1 - t0) • p1 + t0 • p3 - (δ • p3 - δ • p1) = (1 - t0 + δ) • p1 + (t0 - δ) • p3 := by
          module
        have h2 : ((1 - δ / t0) * (1 - t0)) • p1 + ((1 - δ / t0) * t0) • p3 + (δ / t0) • p1 =
            ((1 - δ / t0) * (1 - t0) + δ / t0) • p1 + ((1 - δ / t0) * t0) • p3 := by
          module
        rw [h1, h2, hc1, hc2]
      rw [hl_eq]
      exact openSegment_subset_of_mem_closure hW1_op hW1_cv hq_cl ⟨hp1_1, hp1_2⟩ hα0 hα1
    · -- Case sStar > 0: l = (1 - α) • γ(s1) + α • p1 with s1 = sStar / (1 - α) ∈ (sStar, 1)
      let α : ℝ := δ / t0
      have hα_pos : 0 < α := by positivity
      have hα_lt : α < 1 - sStar := by
        have h1 : δ ≤ (1 - sStar) * min t0 (1 - t0) / 2 :=
          le_trans (min_le_left _ _) (min_le_right _ _)
        have h2 : min t0 (1 - t0) ≤ t0 := min_le_left _ _
        have h3 : (1 - sStar) * min t0 (1 - t0) / 2 ≤ (1 - sStar) * t0 / 2 := by
          have : 0 ≤ 1 - sStar := by linarith
          nlinarith
        have h4 : δ < (1 - sStar) * t0 := by nlinarith
        exact (div_lt_iff₀ ht0_pos).mpr h4
      have h1mα_pos : 0 < 1 - α := by linarith
      let s1 : ℝ := sStar / (1 - α)
      have hs1_gt : sStar < s1 := by
        rw [lt_div_iff₀ h1mα_pos]
        nlinarith
      have hs1_le1 : s1 ≤ 1 := by
        rw [div_le_one h1mα_pos]
        linarith
      have hγs1 : γ s1 ∈ W1 := by
        have hmem := hγ_gt_W123 s1 hs1_gt hs1_le1
        exact ⟨hmem.1.1.1, hmem.1.1.2⟩
      have hl_eq : l = (1 - α) • γ s1 + α • p1 := by
        have h1mα_ne : 1 - α ≠ 0 := ne_of_gt h1mα_pos
        have ht0_ne : t0 ≠ 0 := ne_of_gt ht0_pos
        have hcancel1 : (1 - α) * s1 = sStar := by simp [s1]; field_simp
        have hcancel2 : α * t0 = δ := by simp [α]; field_simp
        have hc1 : (1 - α) * ((1 - s1) * (1 - t0)) + α = (1 - sStar) * (1 - t0) + δ := by
          have : (1 - α) * (1 - s1) = 1 - α - sStar := by nlinarith
          nlinarith
        have hc2 : (1 - α) * ((1 - s1) * t0) = (1 - sStar) * t0 - δ := by
          have : (1 - α) * (1 - s1) = 1 - α - sStar := by nlinarith
          nlinarith
        simp only [l, q, γ, p2, smul_add, smul_sub, smul_smul]
        have hL : ((1 - sStar) * (1 - t0)) • p1 + ((1 - sStar) * t0) • p3 + sStar • pc - (δ • p3 - δ • p1) =
            ((1 - sStar) * (1 - t0) + δ) • p1 + ((1 - sStar) * t0 - δ) • p3 + sStar • pc := by module
        have hR' : ((1 - α) * ((1 - s1) * (1 - t0))) • p1 + ((1 - α) * ((1 - s1) * t0)) • p3 +
            ((1 - α) * s1) • pc + α • p1 =
            ((1 - α) * ((1 - s1) * (1 - t0)) + α) • p1 + ((1 - α) * ((1 - s1) * t0)) • p3 +
            ((1 - α) * s1) • pc := by module
        rw [hL, hR', hc1, hc2, hcancel1]
      rw [hl_eq]
      exact hW1_cv hγs1 ⟨hp1_1, hp1_2⟩ (le_of_lt h1mα_pos) (le_of_lt hα_pos) (by ring)
  have hr_W3 : r ∈ W3 := by
    rcases eq_or_lt_of_le hsStar_ge0 with hzero | hpos
    · -- Case sStar = 0: q = p2 ∈ closure W3, and r = (1 - δ/(1-t0)) • q + (δ/(1-t0)) • p3
      have hq_cl : q ∈ closure W3 := by
        rw [Metric.mem_closure_iff]
        intro η hη
        let M : ℝ := ‖pc - p2‖ + 1
        let s' : ℝ := min (η / (2 * M)) 1
        have hs'_pos : 0 < s' := lt_min (by positivity) zero_lt_one
        have hs'_le1 : s' ≤ 1 := min_le_right _ _
        have hγs' : γ s' ∈ W3 := by
          have hmem := hγ_gt_W123 s' (by linarith) hs'_le1
          exact ⟨hmem.1.2, hmem.2⟩
        refine ⟨γ s', hγs', ?_⟩
        rw [dist_eq_norm]
        have hdiff : q - γ s' = (-s') • (pc - p2) := by
          simp only [q, γ, ← hzero]
          module
        rw [hdiff, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hs'_pos]
        have hs'_le : s' ≤ η / (2 * M) := min_le_left _ _
        have hM_gt : ‖pc - p2‖ < M := by simp [M]
        have h1 : s' * ‖pc - p2‖ ≤ (η / (2 * M)) * ‖pc - p2‖ :=
          mul_le_mul_of_nonneg_right hs'_le (norm_nonneg _)
        have h2 : (η / (2 * M)) * ‖pc - p2‖ < (η / (2 * M)) * M :=
          mul_lt_mul_of_pos_left hM_gt (by positivity)
        have hM_ne : M ≠ 0 := by positivity
        have h3 : (η / (2 * M)) * M = η / 2 := by field_simp
        linarith
      have h1mt0_pos : 0 < 1 - t0 := by linarith
      have hβ0 : 0 < δ / (1 - t0) := by positivity
      have hβ1 : δ / (1 - t0) < 1 := (div_lt_one h1mt0_pos).mpr hδ_lt_1mt0
      have hr_eq : r = (1 - δ / (1 - t0)) • q + (δ / (1 - t0)) • p3 := by
        have hqp2 : q = p2 := by simp [q, γ, ← hzero]
        have h1mt0_ne : 1 - t0 ≠ 0 := ne_of_gt h1mt0_pos
        rw [show r = q + δ • (p3 - p1) from rfl, hqp2]
        simp only [p2, smul_add, smul_sub, smul_smul]
        have hc1 : (1 - δ / (1 - t0)) * (1 - t0) = 1 - t0 - δ := by
          field_simp
        have hc2 : (1 - δ / (1 - t0)) * t0 + δ / (1 - t0) = t0 + δ := by
          field_simp; ring
        have h1 : (1 - t0) • p1 + t0 • p3 + (δ • p3 - δ • p1) = (1 - t0 - δ) • p1 + (t0 + δ) • p3 := by
          module
        have h2 : ((1 - δ / (1 - t0)) * (1 - t0)) • p1 + ((1 - δ / (1 - t0)) * t0) • p3 + (δ / (1 - t0)) • p3 =
            ((1 - δ / (1 - t0)) * (1 - t0)) • p1 + ((1 - δ / (1 - t0)) * t0 + δ / (1 - t0)) • p3 := by
          module
        rw [h1, h2, hc1, hc2]
      rw [hr_eq]
      exact openSegment_subset_of_mem_closure hW3_op hW3_cv hq_cl ⟨hp3_3, hp3_4⟩ hβ0 hβ1
    · -- Case sStar > 0: r = (1 - β) • γ(s2) + β • p3 with s2 = sStar / (1 - β) ∈ (sStar, 1)
      have h1mt0_pos : 0 < 1 - t0 := by linarith
      let β : ℝ := δ / (1 - t0)
      have hβ_pos : 0 < β := by positivity
      have hβ_lt : β < 1 - sStar := by
        have h1 : δ ≤ (1 - sStar) * min t0 (1 - t0) / 2 :=
          le_trans (min_le_left _ _) (min_le_right _ _)
        have h2 : min t0 (1 - t0) ≤ 1 - t0 := min_le_right _ _
        have h3 : (1 - sStar) * min t0 (1 - t0) / 2 ≤ (1 - sStar) * (1 - t0) / 2 := by
          have : 0 ≤ 1 - sStar := by linarith
          nlinarith
        have h4 : δ < (1 - sStar) * (1 - t0) := by nlinarith
        exact (div_lt_iff₀ h1mt0_pos).mpr h4
      have h1mβ_pos : 0 < 1 - β := by linarith
      let s2 : ℝ := sStar / (1 - β)
      have hs2_gt : sStar < s2 := by
        rw [lt_div_iff₀ h1mβ_pos]
        nlinarith
      have hs2_le1 : s2 ≤ 1 := by
        rw [div_le_one h1mβ_pos]
        linarith
      have hγs2 : γ s2 ∈ W3 := by
        have hmem := hγ_gt_W123 s2 hs2_gt hs2_le1
        exact ⟨hmem.1.2, hmem.2⟩
      have hr_eq : r = (1 - β) • γ s2 + β • p3 := by
        have h1mβ_ne : 1 - β ≠ 0 := ne_of_gt h1mβ_pos
        have h1mt0_ne : 1 - t0 ≠ 0 := ne_of_gt h1mt0_pos
        have hcancel1 : (1 - β) * s2 = sStar := by simp [s2]; field_simp
        have hcancel2 : β * (1 - t0) = δ := by simp [β]; field_simp
        have hc1 : (1 - β) * ((1 - s2) * (1 - t0)) = (1 - sStar) * (1 - t0) - δ := by
          have : (1 - β) * (1 - s2) = 1 - β - sStar := by nlinarith
          nlinarith
        have hc2 : (1 - β) * ((1 - s2) * t0) + β = (1 - sStar) * t0 + δ := by
          have : (1 - β) * (1 - s2) = 1 - β - sStar := by nlinarith
          nlinarith
        simp only [r, q, γ, p2, smul_add, smul_sub, smul_smul]
        have hL : ((1 - sStar) * (1 - t0)) • p1 + ((1 - sStar) * t0) • p3 + sStar • pc + (δ • p3 - δ • p1) =
            ((1 - sStar) * (1 - t0) - δ) • p1 + ((1 - sStar) * t0 + δ) • p3 + sStar • pc := by module
        have hR' : ((1 - β) * ((1 - s2) * (1 - t0))) • p1 + ((1 - β) * ((1 - s2) * t0)) • p3 +
            ((1 - β) * s2) • pc + β • p3 =
            ((1 - β) * ((1 - s2) * (1 - t0))) • p1 + ((1 - β) * ((1 - s2) * t0) + β) • p3 +
            ((1 - β) * s2) • pc := by module
        rw [hL, hR', hc1, hc2, hcancel1]
      rw [hr_eq]
      exact hW3_cv hγs2 ⟨hp3_3, hp3_4⟩ (le_of_lt h1mβ_pos) (le_of_lt hβ_pos) (by ring)
  -- Finally l, r ∈ W123, so q = (1/2) • l + (1/2) • r ∈ W123, contradiction!
  have hl_W123 : l ∈ W123 := hW1_inter_W2 l hl_W1 hl_W2
  have hr_W123 : r ∈ W123 := hW3_inter_W2 r hr_W3 hr_W2
  have hq_mid : q = ((1 : ℝ) / 2) • l + ((1 : ℝ) / 2) • r := by
    simp only [l, r]
    module
  have hq_in : q ∈ W123 := by
    rw [hq_mid]
    exact hW123_cv hl_W123 hr_W123 (by norm_num) (by norm_num) (by norm_num)
  exact hq_not_W123 hq_in

/-! ## Main Theorem: Disproof of Conjecture 3.13 -/

theorem disprove_conjecture_3_13 :
    ∃ C : NeuralCode 7, LocallyGood C ∧ ¬ IsOpenConvex C ∧ ¬ IsClosedConvex C := by
  refine ⟨C7, C7_locallyGood, ?_, ?_⟩
  · intro h
    have h4 := h.restrict embC4
    rw [restrict_C7_eq_C4] at h4
    exact C4_not_open_convex h4
  · intro h
    have h6 := h.restrict embC6
    rw [restrict_C7_eq_C6] at h6
    exact C6_not_closed_convex h6

#print axioms disprove_conjecture_3_13

end NeuralCodeConjecture313
