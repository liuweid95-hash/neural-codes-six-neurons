import Mathlib

/-!
# 6-Neuron Double Breakthrough: Disproof of Conjecture 3.13 & Non-Monotonicity of Closed Convexity on 6 Neurons

We exhibit a pair of 6-neuron neural codes `C6_dup ⊂ C6_prime` (12 and 13 codewords, 4 maximal codewords)
sharing the exact same simplicial complex `Δ(C6_dup) = Δ(C6_prime)`:
- `C6_dup   = {23456, 1236, 134, 145, 13, 14, 236, 34, 45, 3, 4, ∅}` (1-indexed)
- `C6_prime = C6_dup ∪ {56}` (1-indexed)

and formally prove with zero `sorry` and only standard axioms `[propext, Classical.choice, Quot.sound]`:
1. `C6_dup_isClosedConvex`: `C6_dup` has an explicit closed convex realization in `ℝ²` (using 2-halfplane intersections).
2. `C6_prime_locallyGood`: all 31 missing nonempty faces in `Δ(C6_prime) \ C6_prime` have elementary collapsible links.
3. `C6_prime_not_open_convex`: `C6_prime` has no open convex realization in any `ℝ^d`.
4. `C6_prime_not_closed_convex`: `C6_prime` has no closed convex realization in any `ℝ^d`.

This simultaneously disproves Gambacini–Jeffs–Macdonald–Shiu (2021) Conjecture 3.13 down to `n = 6`
and lowers the known upper bound for non-monotonicity of closed convexity (Remark 3.4) from `n = 8` to `n = 6`.
-/

open Set Metric Filter

namespace NeuralCodeSixNeurons

abbrev Codeword (n : ℕ) := Finset (Fin n)
abbrev NeuralCode (n : ℕ) := Finset (Codeword n)

noncomputable def codewordAt {n d : ℕ} (U : Fin n → Set (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) : Codeword n := by
  classical
  exact Finset.univ.filter (fun i => x ∈ U i)

lemma mem_codewordAt_iff {n d : ℕ} (U : Fin n → Set (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    i ∈ codewordAt U x ↔ x ∈ U i := by
  classical
  simp [codewordAt]

def Realizes {n d : ℕ} (U : Fin n → Set (EuclideanSpace ℝ (Fin d))) (C : NeuralCode n) : Prop :=
  ∀ σ : Codeword n, σ ∈ C ↔ ∃ x : EuclideanSpace ℝ (Fin d), codewordAt U x = σ

def IsOpenConvex {n : ℕ} (C : NeuralCode n) : Prop :=
  ∃ (d : ℕ) (U : Fin n → Set (EuclideanSpace ℝ (Fin d))),
    (∀ i, IsOpen (U i) ∧ Convex ℝ (U i)) ∧ Realizes U C

def IsClosedConvex {n : ℕ} (C : NeuralCode n) : Prop :=
  ∃ (d : ℕ) (U : Fin n → Set (EuclideanSpace ℝ (Fin d))),
    (∀ i, IsClosed (U i) ∧ Convex ℝ (U i)) ∧ Realizes U C

def IsCompactConvex {n : ℕ} (C : NeuralCode n) : Prop :=
  ∃ (d : ℕ) (U : Fin n → Set (EuclideanSpace ℝ (Fin d))),
    (∀ i, IsCompact (U i) ∧ Convex ℝ (U i)) ∧ Realizes U C

lemma IsCompactConvex.toClosedConvex {n : ℕ} {C : NeuralCode n} (h : IsCompactConvex C) :
    IsClosedConvex C := by
  rcases h with ⟨d, U, hU, hR⟩
  exact ⟨d, U, fun i => ⟨(hU i).1.isClosed, (hU i).2⟩, hR⟩

/-! ## Simplicial complex, links, and elementary collapsibility -/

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

/-! ## The 6-neuron codes `C6_dup` and `C6_prime` (0-indexed) -/

def C6_dup : NeuralCode 6 :=
  { {1, 2, 3, 4, 5}, {0, 1, 2, 5}, {0, 2, 3}, {0, 3, 4},
    {0, 2}, {0, 3}, {1, 2, 5}, {2, 3}, {3, 4}, {2}, {3}, ∅ }

def C6_prime : NeuralCode 6 :=
  insert {4, 5} C6_dup

theorem C6_dup_ssubset_C6_prime : C6_dup ⊂ C6_prime := by decide

set_option maxRecDepth 20000 in
theorem deltaOf_C6_prime_eq : deltaOf C6_dup = deltaOf C6_prime := by decide

/-! ## Part 1: `C6_prime` is locally good (all 31 missing nonempty faces collapsible) -/

def witnessTableN6 : List (Codeword 6 × List (Codeword 6 × Codeword 6) × Fin 6) :=
[
  ({0}, [({2, 5}, {1, 2, 5}), ({5}, {1, 5}), ({1}, {1, 2}), ({2}, {2, 3}), ({4}, {3, 4})], 3),
  ({1}, [({3, 4, 5}, {2, 3, 4, 5}), ({0, 5}, {0, 2, 5}), ({3, 4}, {2, 3, 4}), ({3, 5}, {2, 3, 5}), ({4, 5}, {2, 4, 5}), ({0}, {0, 2}), ({3}, {2, 3}), ({4}, {2, 4}), ({5}, {2, 5})], 2),
  ({4}, [({2, 3, 5}, {1, 2, 3, 5}), ({2, 3}, {1, 2, 3}), ({2, 5}, {1, 2, 5}), ({3, 5}, {1, 3, 5}), ({0}, {0, 3}), ({2}, {1, 2}), ({3}, {1, 3}), ({5}, {1, 5})], 1),
  ({5}, [({2, 3, 4}, {1, 2, 3, 4}), ({0, 2}, {0, 1, 2}), ({2, 3}, {1, 2, 3}), ({2, 4}, {1, 2, 4}), ({3, 4}, {1, 3, 4}), ({0}, {0, 1}), ({2}, {1, 2}), ({3}, {1, 3}), ({4}, {1, 4})], 1),
  ({0, 1}, [({5}, {2, 5})], 2),
  ({0, 4}, [], 3),
  ({0, 5}, [({2}, {1, 2})], 1),
  ({1, 2}, [({4, 5}, {3, 4, 5}), ({0}, {0, 5}), ({4}, {3, 4}), ({5}, {3, 5})], 3),
  ({1, 3}, [({4, 5}, {2, 4, 5}), ({4}, {2, 4}), ({5}, {2, 5})], 2),
  ({1, 4}, [({3, 5}, {2, 3, 5}), ({3}, {2, 3}), ({5}, {2, 5})], 2),
  ({1, 5}, [({3, 4}, {2, 3, 4}), ({0}, {0, 2}), ({3}, {2, 3}), ({4}, {2, 4})], 2),
  ({2, 4}, [({3, 5}, {1, 3, 5}), ({3}, {1, 3}), ({5}, {1, 5})], 1),
  ({2, 5}, [({3, 4}, {1, 3, 4}), ({0}, {0, 1}), ({3}, {1, 3}), ({4}, {1, 4})], 1),
  ({3, 5}, [({2, 4}, {1, 2, 4}), ({2}, {1, 2}), ({4}, {1, 4})], 1),
  ({0, 1, 2}, [], 5),
  ({0, 1, 5}, [], 2),
  ({0, 2, 5}, [], 1),
  ({1, 2, 3}, [({5}, {4, 5})], 4),
  ({1, 2, 4}, [({5}, {3, 5})], 3),
  ({1, 3, 4}, [({5}, {2, 5})], 2),
  ({1, 3, 5}, [({4}, {2, 4})], 2),
  ({1, 4, 5}, [({3}, {2, 3})], 2),
  ({2, 3, 4}, [({5}, {1, 5})], 1),
  ({2, 3, 5}, [({4}, {1, 4})], 1),
  ({2, 4, 5}, [({3}, {1, 3})], 1),
  ({3, 4, 5}, [({2}, {1, 2})], 1),
  ({1, 2, 3, 4}, [], 5),
  ({1, 2, 3, 5}, [], 4),
  ({1, 2, 4, 5}, [], 3),
  ({1, 3, 4, 5}, [], 2),
  ({2, 3, 4, 5}, [], 1)
]

def checkAllWitnessesN6 : Bool :=
  let Δ := deltaOf C6_prime
  witnessTableN6.all fun p => verifyCollapse (linkOf Δ p.1) p.2.1 p.2.2

set_option maxRecDepth 20000 in
private lemma C6_prime_missing_subset_table :
    ∀ σ ∈ (deltaOf C6_prime).filter (fun σ => σ.Nonempty ∧ σ ∉ C6_prime),
      (witnessTableN6.find? (fun p => p.1 == σ)).isSome = true := by decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 50000 in
private lemma C6_prime_all_witnesses_valid : checkAllWitnessesN6 = true := by decide

theorem C6_prime_locallyGood : LocallyGood C6_prime := by
  intro σ hΔ hne hnotC
  have hmem : σ ∈ (deltaOf C6_prime).filter (fun σ => σ.Nonempty ∧ σ ∉ C6_prime) :=
    Finset.mem_filter.mpr ⟨hΔ, hne, hnotC⟩
  have hsome := C6_prime_missing_subset_table σ hmem
  cases hfind : witnessTableN6.find? (fun p => p.1 == σ) with
  | none =>
      rw [hfind] at hsome
      exact absurd hsome Bool.false_ne_true
  | some p =>
      rcases p with ⟨σ', steps, v⟩
      have hmem_tbl : (σ', steps, v) ∈ witnessTableN6 := List.mem_of_find?_eq_some hfind
      have hbeq := List.find?_some hfind
      have heq : σ' = σ := beq_iff_eq.mp (by simpa using hbeq)
      subst heq
      have hvalid := List.all_eq_true.mp C6_prime_all_witnesses_valid (σ', steps, v) hmem_tbl
      exact verifyCollapse_sound steps _ v hvalid

/-! ## Part 2: `C6_dup` is compact (hence closed) convex in `ℝ²` (explicit bounded polygon realization) -/

private def mkPt (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.equiv 2 (Fin 2 → ℝ) |>.symm ![x, y]

private def box2D : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | -5 ≤ p 0 ∧ p 0 ≤ 5 ∧ 0 ≤ p 1 ∧ p 1 ≤ 3}

private def U6dup : Fin 6 → Set (EuclideanSpace ℝ (Fin 2))
  | ⟨0, _⟩ => {p | -5 ≤ p 0 ∧ p 0 ≤ 5 ∧ 1 ≤ p 1 ∧ p 1 ≤ 2}
  | ⟨1, _⟩ => {p | -5 ≤ p 0 ∧ p 0 ≤ 5 ∧ 0 ≤ p 1 ∧ p 1 ≤ 3 ∧ p 0 ≤ -2 * p 1}
  | ⟨2, _⟩ => {p | -5 ≤ p 0 ∧ p 0 ≤ 5 ∧ 0 ≤ p 1 ∧ p 1 ≤ 3 ∧ p 0 ≤ p 1}
  | ⟨3, _⟩ => {p | -5 ≤ p 0 ∧ p 0 ≤ 5 ∧ 0 ≤ p 1 ∧ p 1 ≤ 3 ∧ -p 1 ≤ p 0}
  | ⟨4, _⟩ => {p | -5 ≤ p 0 ∧ p 0 ≤ 5 ∧ 0 ≤ p 1 ∧ p 1 ≤ 3 ∧ 2 * p 1 ≤ p 0}
  | ⟨5, _⟩ => {p | -5 ≤ p 0 ∧ p 0 ≤ 5 ∧ 0 ≤ p 1 ∧ p 1 ≤ 3 ∧ p 0 ≤ -2 * p 1}

private lemma continuous_coord (j : Fin 2) :
    Continuous (fun p : EuclideanSpace ℝ (Fin 2) => p j) :=
  (EuclideanSpace.proj j).continuous

private lemma isClosed_linear_le (a b c : ℝ) :
    IsClosed {p : EuclideanSpace ℝ (Fin 2) | a * p 0 + b * p 1 ≤ c} := by
  have hcont : Continuous (fun p : EuclideanSpace ℝ (Fin 2) => a * p 0 + b * p 1) :=
    (continuous_const.mul (continuous_coord 0)).add (continuous_const.mul (continuous_coord 1))
  exact isClosed_le hcont continuous_const

private lemma convex_linear_le (a b c : ℝ) :
    Convex ℝ {p : EuclideanSpace ℝ (Fin 2) | a * p 0 + b * p 1 ≤ c} := by
  intro x hx y hy s t hs ht hst
  simp only [mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
  have h1 : s * (a * x 0 + b * x 1) ≤ s * c := mul_le_mul_of_nonneg_left hx hs
  have h2 : t * (a * y 0 + b * y 1) ≤ t * c := mul_le_mul_of_nonneg_left hy ht
  have h3 : a * (s * x 0 + t * y 0) + b * (s * x 1 + t * y 1) =
      s * (a * x 0 + b * x 1) + t * (a * y 0 + b * y 1) := by ring
  have h4 : s * c + t * c = c := by rw [← add_mul, hst, one_mul]
  linarith

private lemma box2D_compact_convex : IsCompact box2D ∧ Convex ℝ box2D := by
  have heq : box2D =
      ({p | (-1) * p 0 + 0 * p 1 ≤ 5} ∩ {p | 1 * p 0 + 0 * p 1 ≤ 5}) ∩
      ({p | 0 * p 0 + (-1) * p 1 ≤ 0} ∩ {p | 0 * p 0 + 1 * p 1 ≤ 3}) := by
    ext p
    simp only [box2D, mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩; exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hcl : IsClosed box2D := by
    rw [heq]
    exact ((isClosed_linear_le _ _ _).inter (isClosed_linear_le _ _ _)).inter
          ((isClosed_linear_le _ _ _).inter (isClosed_linear_le _ _ _))
  have hcv : Convex ℝ box2D := by
    rw [heq]
    exact ((convex_linear_le _ _ _).inter (convex_linear_le _ _ _)).inter
          ((convex_linear_le _ _ _).inter (convex_linear_le _ _ _))
  have hsub : box2D ⊆ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 10 := by
    intro p ⟨h1, h2, h3, h4⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖p‖ ^ 2 ≤ 10 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
      nlinarith
    nlinarith [norm_nonneg p]
  exact ⟨(isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 10).of_isClosed_subset hcl hsub, hcv⟩

private lemma U6dup_compact_convex (i : Fin 6) : IsCompact (U6dup i) ∧ Convex ℝ (U6dup i) := by
  have hbox_cp : IsCompact box2D := box2D_compact_convex.1
  have hbox_cv : Convex ℝ box2D := box2D_compact_convex.2
  fin_cases i
  · change IsCompact (U6dup 0) ∧ Convex ℝ (U6dup 0)
    have heq : U6dup 0 = box2D ∩ ({p | 0 * p 0 + (-1) * p 1 ≤ -1} ∩ {p | 0 * p 0 + 1 * p 1 ≤ 2}) := by
      ext p; simp only [U6dup, box2D, mem_inter_iff, mem_ofPred_eq]
      constructor
      · rintro ⟨h1, h2, h3, h4⟩; exact ⟨⟨h1, h2, by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      · rintro ⟨⟨h1, h2, _, _⟩, ⟨h3, h4⟩⟩; exact ⟨h1, h2, by linarith, by linarith⟩
    rw [heq]
    exact ⟨hbox_cp.inter_right ((isClosed_linear_le _ _ _).inter (isClosed_linear_le _ _ _)),
           hbox_cv.inter ((convex_linear_le _ _ _).inter (convex_linear_le _ _ _))⟩
  · change IsCompact (U6dup 1) ∧ Convex ℝ (U6dup 1)
    have heq : U6dup 1 = box2D ∩ {p | 1 * p 0 + 2 * p 1 ≤ 0} := by
      ext p; simp only [U6dup, box2D, mem_inter_iff, mem_ofPred_eq]
      constructor
      · rintro ⟨h1, h2, h3, h4, h5⟩; exact ⟨⟨h1, h2, h3, h4⟩, by linarith⟩
      · rintro ⟨⟨h1, h2, h3, h4⟩, h5⟩; exact ⟨h1, h2, h3, h4, by linarith⟩
    rw [heq]
    exact ⟨hbox_cp.inter_right (isClosed_linear_le _ _ _), hbox_cv.inter (convex_linear_le _ _ _)⟩
  · change IsCompact (U6dup 2) ∧ Convex ℝ (U6dup 2)
    have heq : U6dup 2 = box2D ∩ {p | 1 * p 0 + (-1) * p 1 ≤ 0} := by
      ext p; simp only [U6dup, box2D, mem_inter_iff, mem_ofPred_eq]
      constructor
      · rintro ⟨h1, h2, h3, h4, h5⟩; exact ⟨⟨h1, h2, h3, h4⟩, by linarith⟩
      · rintro ⟨⟨h1, h2, h3, h4⟩, h5⟩; exact ⟨h1, h2, h3, h4, by linarith⟩
    rw [heq]
    exact ⟨hbox_cp.inter_right (isClosed_linear_le _ _ _), hbox_cv.inter (convex_linear_le _ _ _)⟩
  · change IsCompact (U6dup 3) ∧ Convex ℝ (U6dup 3)
    have heq : U6dup 3 = box2D ∩ {p | (-1) * p 0 + (-1) * p 1 ≤ 0} := by
      ext p; simp only [U6dup, box2D, mem_inter_iff, mem_ofPred_eq]
      constructor
      · rintro ⟨h1, h2, h3, h4, h5⟩; exact ⟨⟨h1, h2, h3, h4⟩, by linarith⟩
      · rintro ⟨⟨h1, h2, h3, h4⟩, h5⟩; exact ⟨h1, h2, h3, h4, by linarith⟩
    rw [heq]
    exact ⟨hbox_cp.inter_right (isClosed_linear_le _ _ _), hbox_cv.inter (convex_linear_le _ _ _)⟩
  · change IsCompact (U6dup 4) ∧ Convex ℝ (U6dup 4)
    have heq : U6dup 4 = box2D ∩ {p | (-1) * p 0 + 2 * p 1 ≤ 0} := by
      ext p; simp only [U6dup, box2D, mem_inter_iff, mem_ofPred_eq]
      constructor
      · rintro ⟨h1, h2, h3, h4, h5⟩; exact ⟨⟨h1, h2, h3, h4⟩, by linarith⟩
      · rintro ⟨⟨h1, h2, h3, h4⟩, h5⟩; exact ⟨h1, h2, h3, h4, by linarith⟩
    rw [heq]
    exact ⟨hbox_cp.inter_right (isClosed_linear_le _ _ _), hbox_cv.inter (convex_linear_le _ _ _)⟩
  · change IsCompact (U6dup 5) ∧ Convex ℝ (U6dup 5)
    have heq : U6dup 5 = box2D ∩ {p | 1 * p 0 + 2 * p 1 ≤ 0} := by
      ext p; simp only [U6dup, box2D, mem_inter_iff, mem_ofPred_eq]
      constructor
      · rintro ⟨h1, h2, h3, h4, h5⟩; exact ⟨⟨h1, h2, h3, h4⟩, by linarith⟩
      · rintro ⟨⟨h1, h2, h3, h4⟩, h5⟩; exact ⟨h1, h2, h3, h4, by linarith⟩
    rw [heq]
    exact ⟨hbox_cp.inter_right (isClosed_linear_le _ _ _), hbox_cv.inter (convex_linear_le _ _ _)⟩

private lemma mkPt_apply_0 (x y : ℝ) : (mkPt x y) 0 = x := rfl
private lemma mkPt_apply_1 (x y : ℝ) : (mkPt x y) 1 = y := rfl

private lemma codewordAt_U6dup_eq_of_iff (p : EuclideanSpace ℝ (Fin 2)) (σ : Codeword 6)
    (h0 : (0 : Fin 6) ∈ σ ↔ p ∈ U6dup 0)
    (h1 : (1 : Fin 6) ∈ σ ↔ p ∈ U6dup 1)
    (h2 : (2 : Fin 6) ∈ σ ↔ p ∈ U6dup 2)
    (h3 : (3 : Fin 6) ∈ σ ↔ p ∈ U6dup 3)
    (h4 : (4 : Fin 6) ∈ σ ↔ p ∈ U6dup 4)
    (h5 : (5 : Fin 6) ∈ σ ↔ p ∈ U6dup 5) : codewordAt U6dup p = σ := by
  ext i
  rw [mem_codewordAt_iff]
  fin_cases i
  · exact h0.symm
  · exact h1.symm
  · exact h2.symm
  · exact h3.symm
  · exact h4.symm
  · exact h5.symm

set_option maxHeartbeats 800000 in
private lemma codewordAt_U6dup_mem (p : EuclideanSpace ℝ (Fin 2)) :
    codewordAt U6dup p ∈ C6_dup := by
  obtain ⟨x, hx⟩ : ∃ x, p 0 = x := ⟨p 0, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, p 1 = y := ⟨p 1, rfl⟩
  by_cases hbox : -5 ≤ x ∧ x ≤ 5 ∧ 0 ≤ y ∧ y ≤ 3
  · rcases hbox with ⟨hxL, hxR, hy0, hy3⟩
    by_cases hy0eq : y = 0
    · by_cases hx0 : x < 0
      · have h : codewordAt U6dup p = {1, 2, 5} := codewordAt_U6dup_eq_of_iff p {1, 2, 5}
          (by simp only [U6dup, hx, hy, mem_ofPred_eq]; constructor <;> intro h
              · exact absurd h (by decide)
              · linarith)
          (by simp only [U6dup, hx, hy, mem_ofPred_eq]; exact ⟨fun _ => ⟨hxL, hxR, hy0, hy3, by linarith⟩, fun _ => by decide⟩)
          (by simp only [U6dup, hx, hy, mem_ofPred_eq]; exact ⟨fun _ => ⟨hxL, hxR, hy0, hy3, by linarith⟩, fun _ => by decide⟩)
          (by simp only [U6dup, hx, hy, mem_ofPred_eq]; exact ⟨fun h => absurd h (by decide), fun h => by linarith⟩)
          (by simp only [U6dup, hx, hy, mem_ofPred_eq]; exact ⟨fun h => absurd h (by decide), fun h => by linarith⟩)
          (by simp only [U6dup, hx, hy, mem_ofPred_eq]; exact ⟨fun _ => ⟨hxL, hxR, hy0, hy3, by linarith⟩, fun _ => by decide⟩)
        rw [h]; decide
      · push Not at hx0
        by_cases hx0eq : x = 0
        · have h : codewordAt U6dup p = {1, 2, 3, 4, 5} := codewordAt_U6dup_eq_of_iff p {1, 2, 3, 4, 5}
            (by simp only [U6dup, hx, hy, mem_ofPred_eq]; exact ⟨fun h => absurd h (by decide), fun h => by linarith⟩)
            (by simp only [U6dup, hx, hy, mem_ofPred_eq]; exact ⟨fun _ => ⟨hxL, hxR, hy0, hy3, by linarith⟩, fun _ => by decide⟩)
            (by simp only [U6dup, hx, hy, mem_ofPred_eq]; exact ⟨fun _ => ⟨hxL, hxR, hy0, hy3, by linarith⟩, fun _ => by decide⟩)
            (by simp only [U6dup, hx, hy, mem_ofPred_eq]; exact ⟨fun _ => ⟨hxL, hxR, hy0, hy3, by linarith⟩, fun _ => by decide⟩)
            (by simp only [U6dup, hx, hy, mem_ofPred_eq]; exact ⟨fun _ => ⟨hxL, hxR, hy0, hy3, by linarith⟩, fun _ => by decide⟩)
            (by simp only [U6dup, hx, hy, mem_ofPred_eq]; exact ⟨fun _ => ⟨hxL, hxR, hy0, hy3, by linarith⟩, fun _ => by decide⟩)
          rw [h]; decide
        · have hxpos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hx0eq)
          have h : codewordAt U6dup p = {3, 4} := codewordAt_U6dup_eq_of_iff p {3, 4}
            (by simp only [U6dup, hx, hy, mem_ofPred_eq]; exact ⟨fun h => absurd h (by decide), fun h => by linarith⟩)
            (by simp only [U6dup, hx, hy, mem_ofPred_eq]; exact ⟨fun h => absurd h (by decide), fun h => by linarith⟩)
            (by simp only [U6dup, hx, hy, mem_ofPred_eq]; exact ⟨fun h => absurd h (by decide), fun h => by linarith⟩)
            (by simp only [U6dup, hx, hy, mem_ofPred_eq]; exact ⟨fun _ => ⟨hxL, hxR, hy0, hy3, by linarith⟩, fun _ => by decide⟩)
            (by simp only [U6dup, hx, hy, mem_ofPred_eq]; exact ⟨fun _ => ⟨hxL, hxR, hy0, hy3, by linarith⟩, fun _ => by decide⟩)
            (by simp only [U6dup, hx, hy, mem_ofPred_eq]; exact ⟨fun h => absurd h (by decide), fun h => by linarith⟩)
          rw [h]; decide
    · have hypos : 0 < y := lt_of_le_of_ne hy0 (Ne.symm hy0eq)
      by_cases hband : 1 ≤ y ∧ y ≤ 2
      · by_cases h1 : x ≤ -2 * y
        · have h : codewordAt U6dup p = {0, 1, 2, 5} := codewordAt_U6dup_eq_of_iff p {0, 1, 2, 5}
            (by simp only [U6dup, hx, hy, mem_ofPred_eq]; exact ⟨fun _ => ⟨hxL, hxR, hband.1, hband.2⟩, fun _ => by decide⟩)
            (by simp only [U6dup, hx, hy, mem_ofPred_eq]; exact ⟨fun _ => ⟨hxL, hxR, hy0, hy3, by linarith⟩, fun _ => by decide⟩)
            (by simp only [U6dup, hx, hy, mem_ofPred_eq]; exact ⟨fun _ => ⟨hxL, hxR, hy0, hy3, by linarith⟩, fun _ => by decide⟩)
            (by simp only [U6dup, hx, hy, mem_ofPred_eq]; exact ⟨fun h => absurd h (by decide), fun h => by linarith⟩)
            (by simp only [U6dup, hx, hy, mem_ofPred_eq]; exact ⟨fun h => absurd h (by decide), fun h => by linarith⟩)
            (by simp only [U6dup, hx, hy, mem_ofPred_eq]; exact ⟨fun _ => ⟨hxL, hxR, hy0, hy3, by linarith⟩, fun _ => by decide⟩)
          rw [h]; decide
        · by_cases h2 : x < -y
          · have h : codewordAt U6dup p = {0, 2} := codewordAt_U6dup_eq_of_iff p {0, 2}
              (by simp only [U6dup, hx, hy, mem_ofPred_eq]; exact ⟨fun _ => ⟨hxL, hxR, hband.1, hband.2⟩, fun _ => by decide⟩)
              (by simp only [U6dup, hx, hy, mem_ofPred_eq]; exact ⟨fun h => absurd h (by decide), fun h => by linarith⟩)
              (by simp only [U6dup, hx, hy, mem_ofPred_eq]; exact ⟨fun _ => ⟨hxL, hxR, hy0, hy3, by linarith⟩, fun _ => by decide⟩)
              (by simp only [U6dup, hx, hy, mem_ofPred_eq]; exact ⟨fun h => absurd h (by decide), fun h => by linarith⟩)
              (by simp only [U6dup, hx, hy, mem_ofPred_eq]; exact ⟨fun h => absurd h (by decide), fun h => by linarith⟩)
              (by simp only [U6dup, hx, hy, mem_ofPred_eq]; exact ⟨fun h => absurd h (by decide), fun h => by linarith⟩)
            rw [h]; decide
          · by_cases h3 : x ≤ y
            · have h : codewordAt U6dup p = {0, 2, 3} := codewordAt_U6dup_eq_of_iff p {0, 2, 3}
                (by simp only [U6dup, hx, hy, mem_ofPred_eq]; exact ⟨fun _ => ⟨hxL, hxR, hband.1, hband.2⟩, fun _ => by decide⟩)
                (by simp only [U6dup, hx, hy, mem_ofPred_eq]; exact ⟨fun h => absurd h (by decide), fun h => by linarith⟩)
                (by simp only [U6dup, hx, hy, mem_ofPred_eq]; exact ⟨fun _ => ⟨hxL, hxR, hy0, hy3, by linarith⟩, fun _ => by decide⟩)
                (by simp only [U6dup, hx, hy, mem_ofPred_eq]; exact ⟨fun _ => ⟨hxL, hxR, hy0, hy3, by linarith⟩, fun _ => by decide⟩)
                (by simp only [U6dup, hx, hy, mem_ofPred_eq]; exact ⟨fun h => absurd h (by decide), fun h => by linarith⟩)
                (by simp only [U6dup, hx, hy, mem_ofPred_eq]; exact ⟨fun h => absurd h (by decide), fun h => by linarith⟩)
              rw [h]; decide
            · by_cases h4 : x < 2 * y
              · have h : codewordAt U6dup p = {0, 3} := codewordAt_U6dup_eq_of_iff p {0, 3}
                  (by simp only [U6dup, hx, hy, mem_ofPred_eq]; exact ⟨fun _ => ⟨hxL, hxR, hband.1, hband.2⟩, fun _ => by decide⟩)
                  (by simp only [U6dup, hx, hy, mem_ofPred_eq]; exact ⟨fun h => absurd h (by decide), fun h => by linarith⟩)
                  (by simp only [U6dup, hx, hy, mem_ofPred_eq]; exact ⟨fun h => absurd h (by decide), fun h => by linarith⟩)
                  (by simp only [U6dup, hx, hy, mem_ofPred_eq]; exact ⟨fun _ => ⟨hxL, hxR, hy0, hy3, by linarith⟩, fun _ => by decide⟩)
                  (by simp only [U6dup, hx, hy, mem_ofPred_eq]; exact ⟨fun h => absurd h (by decide), fun h => by linarith⟩)
                  (by simp only [U6dup, hx, hy, mem_ofPred_eq]; exact ⟨fun h => absurd h (by decide), fun h => by linarith⟩)
                rw [h]; decide
              · have h : codewordAt U6dup p = {0, 3, 4} := codewordAt_U6dup_eq_of_iff p {0, 3, 4}
                  (by simp only [U6dup, hx, hy, mem_ofPred_eq]; exact ⟨fun _ => ⟨hxL, hxR, hband.1, hband.2⟩, fun _ => by decide⟩)
                  (by simp only [U6dup, hx, hy, mem_ofPred_eq]; exact ⟨fun h => absurd h (by decide), fun h => by linarith⟩)
                  (by simp only [U6dup, hx, hy, mem_ofPred_eq]; exact ⟨fun h => absurd h (by decide), fun h => by linarith⟩)
                  (by simp only [U6dup, hx, hy, mem_ofPred_eq]; exact ⟨fun _ => ⟨hxL, hxR, hy0, hy3, by linarith⟩, fun _ => by decide⟩)
                  (by simp only [U6dup, hx, hy, mem_ofPred_eq]; exact ⟨fun _ => ⟨hxL, hxR, hy0, hy3, by linarith⟩, fun _ => by decide⟩)
                  (by simp only [U6dup, hx, hy, mem_ofPred_eq]; exact ⟨fun h => absurd h (by decide), fun h => by linarith⟩)
                rw [h]; decide
      · have hnot0 : p ∉ U6dup 0 := by
          simp only [U6dup, hx, hy, mem_ofPred_eq]
          rintro ⟨_, _, h1, h2⟩
          exact hband ⟨h1, h2⟩
        by_cases h1 : x ≤ -2 * y
        · have h : codewordAt U6dup p = {1, 2, 5} := codewordAt_U6dup_eq_of_iff p {1, 2, 5}
            ⟨fun h => absurd h (by decide), fun h => absurd h hnot0⟩
            (by simp only [U6dup, hx, hy, mem_ofPred_eq]; exact ⟨fun _ => ⟨hxL, hxR, hy0, hy3, by linarith⟩, fun _ => by decide⟩)
            (by simp only [U6dup, hx, hy, mem_ofPred_eq]; exact ⟨fun _ => ⟨hxL, hxR, hy0, hy3, by linarith⟩, fun _ => by decide⟩)
            (by simp only [U6dup, hx, hy, mem_ofPred_eq]; exact ⟨fun h => absurd h (by decide), fun h => by linarith⟩)
            (by simp only [U6dup, hx, hy, mem_ofPred_eq]; exact ⟨fun h => absurd h (by decide), fun h => by linarith⟩)
            (by simp only [U6dup, hx, hy, mem_ofPred_eq]; exact ⟨fun _ => ⟨hxL, hxR, hy0, hy3, by linarith⟩, fun _ => by decide⟩)
          rw [h]; decide
        · by_cases h2 : x < -y
          · have h : codewordAt U6dup p = {2} := codewordAt_U6dup_eq_of_iff p {2}
              ⟨fun h => absurd h (by decide), fun h => absurd h hnot0⟩
              (by simp only [U6dup, hx, hy, mem_ofPred_eq]; exact ⟨fun h => absurd h (by decide), fun h => by linarith⟩)
              (by simp only [U6dup, hx, hy, mem_ofPred_eq]; exact ⟨fun _ => ⟨hxL, hxR, hy0, hy3, by linarith⟩, fun _ => by decide⟩)
              (by simp only [U6dup, hx, hy, mem_ofPred_eq]; exact ⟨fun h => absurd h (by decide), fun h => by linarith⟩)
              (by simp only [U6dup, hx, hy, mem_ofPred_eq]; exact ⟨fun h => absurd h (by decide), fun h => by linarith⟩)
              (by simp only [U6dup, hx, hy, mem_ofPred_eq]; exact ⟨fun h => absurd h (by decide), fun h => by linarith⟩)
            rw [h]; decide
          · by_cases h3 : x ≤ y
            · have h : codewordAt U6dup p = {2, 3} := codewordAt_U6dup_eq_of_iff p {2, 3}
                ⟨fun h => absurd h (by decide), fun h => absurd h hnot0⟩
                (by simp only [U6dup, hx, hy, mem_ofPred_eq]; exact ⟨fun h => absurd h (by decide), fun h => by linarith⟩)
                (by simp only [U6dup, hx, hy, mem_ofPred_eq]; exact ⟨fun _ => ⟨hxL, hxR, hy0, hy3, by linarith⟩, fun _ => by decide⟩)
                (by simp only [U6dup, hx, hy, mem_ofPred_eq]; exact ⟨fun _ => ⟨hxL, hxR, hy0, hy3, by linarith⟩, fun _ => by decide⟩)
                (by simp only [U6dup, hx, hy, mem_ofPred_eq]; exact ⟨fun h => absurd h (by decide), fun h => by linarith⟩)
                (by simp only [U6dup, hx, hy, mem_ofPred_eq]; exact ⟨fun h => absurd h (by decide), fun h => by linarith⟩)
              rw [h]; decide
            · by_cases h4 : x < 2 * y
              · have h : codewordAt U6dup p = {3} := codewordAt_U6dup_eq_of_iff p {3}
                  ⟨fun h => absurd h (by decide), fun h => absurd h hnot0⟩
                  (by simp only [U6dup, hx, hy, mem_ofPred_eq]; exact ⟨fun h => absurd h (by decide), fun h => by linarith⟩)
                  (by simp only [U6dup, hx, hy, mem_ofPred_eq]; exact ⟨fun h => absurd h (by decide), fun h => by linarith⟩)
                  (by simp only [U6dup, hx, hy, mem_ofPred_eq]; exact ⟨fun _ => ⟨hxL, hxR, hy0, hy3, by linarith⟩, fun _ => by decide⟩)
                  (by simp only [U6dup, hx, hy, mem_ofPred_eq]; exact ⟨fun h => absurd h (by decide), fun h => by linarith⟩)
                  (by simp only [U6dup, hx, hy, mem_ofPred_eq]; exact ⟨fun h => absurd h (by decide), fun h => by linarith⟩)
                rw [h]; decide
              · have h : codewordAt U6dup p = {3, 4} := codewordAt_U6dup_eq_of_iff p {3, 4}
                  ⟨fun h => absurd h (by decide), fun h => absurd h hnot0⟩
                  (by simp only [U6dup, hx, hy, mem_ofPred_eq]; exact ⟨fun h => absurd h (by decide), fun h => by linarith⟩)
                  (by simp only [U6dup, hx, hy, mem_ofPred_eq]; exact ⟨fun h => absurd h (by decide), fun h => by linarith⟩)
                  (by simp only [U6dup, hx, hy, mem_ofPred_eq]; exact ⟨fun _ => ⟨hxL, hxR, hy0, hy3, by linarith⟩, fun _ => by decide⟩)
                  (by simp only [U6dup, hx, hy, mem_ofPred_eq]; exact ⟨fun _ => ⟨hxL, hxR, hy0, hy3, by linarith⟩, fun _ => by decide⟩)
                  (by simp only [U6dup, hx, hy, mem_ofPred_eq]; exact ⟨fun h => absurd h (by decide), fun h => by linarith⟩)
                rw [h]; decide
  · have h : codewordAt U6dup p = ∅ := codewordAt_U6dup_eq_of_iff p ∅
      (by simp only [U6dup, hx, hy, mem_ofPred_eq]; exact ⟨fun h => absurd h (by decide), fun ⟨a, b, c, d⟩ => False.elim (hbox ⟨a, b, by linarith, by linarith⟩)⟩)
      (by simp only [U6dup, hx, hy, mem_ofPred_eq]; exact ⟨fun h => absurd h (by decide), fun ⟨a, b, c, d, _⟩ => False.elim (hbox ⟨a, b, c, d⟩)⟩)
      (by simp only [U6dup, hx, hy, mem_ofPred_eq]; exact ⟨fun h => absurd h (by decide), fun ⟨a, b, c, d, _⟩ => False.elim (hbox ⟨a, b, c, d⟩)⟩)
      (by simp only [U6dup, hx, hy, mem_ofPred_eq]; exact ⟨fun h => absurd h (by decide), fun ⟨a, b, c, d, _⟩ => False.elim (hbox ⟨a, b, c, d⟩)⟩)
      (by simp only [U6dup, hx, hy, mem_ofPred_eq]; exact ⟨fun h => absurd h (by decide), fun ⟨a, b, c, d, _⟩ => False.elim (hbox ⟨a, b, c, d⟩)⟩)
      (by simp only [U6dup, hx, hy, mem_ofPred_eq]; exact ⟨fun h => absurd h (by decide), fun ⟨a, b, c, d, _⟩ => False.elim (hbox ⟨a, b, c, d⟩)⟩)
    rw [h]; decide

set_option maxHeartbeats 800000 in
theorem C6_dup_isCompactConvex : IsCompactConvex C6_dup := by
  refine ⟨2, U6dup, U6dup_compact_convex, ?_⟩
  intro σ
  constructor
  · intro hσ
    have hcheck : ∀ (x y : ℝ) (τ : Codeword 6),
        (∀ i : Fin 6, i ∈ τ ↔ mkPt x y ∈ U6dup i) → codewordAt U6dup (mkPt x y) = τ := by
      intro x y τ h
      ext i; rw [mem_codewordAt_iff, h i]
    simp only [C6_dup, Finset.mem_insert, Finset.mem_singleton] at hσ
    rcases hσ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨mkPt 0 0, hcheck _ _ _ fun i => by fin_cases i <;> simp [U6dup, mkPt_apply_0, mkPt_apply_1]⟩
    · exact ⟨mkPt (-3) (3/2), hcheck _ _ _ fun i => by fin_cases i <;> simp [U6dup, mkPt_apply_0, mkPt_apply_1] <;> norm_num⟩
    · exact ⟨mkPt 0 (3/2), hcheck _ _ _ fun i => by fin_cases i <;> simp [U6dup, mkPt_apply_0, mkPt_apply_1] <;> norm_num⟩
    · exact ⟨mkPt 3 (3/2), hcheck _ _ _ fun i => by fin_cases i <;> simp [U6dup, mkPt_apply_0, mkPt_apply_1] <;> norm_num⟩
    · exact ⟨mkPt (-2) (3/2), hcheck _ _ _ fun i => by fin_cases i <;> simp [U6dup, mkPt_apply_0, mkPt_apply_1] <;> norm_num⟩
    · exact ⟨mkPt 2 (3/2), hcheck _ _ _ fun i => by fin_cases i <;> simp [U6dup, mkPt_apply_0, mkPt_apply_1] <;> norm_num⟩
    · exact ⟨mkPt (-1) 0, hcheck _ _ _ fun i => by fin_cases i <;> simp [U6dup, mkPt_apply_0, mkPt_apply_1] <;> norm_num⟩
    · exact ⟨mkPt 0 (1/2), hcheck _ _ _ fun i => by fin_cases i <;> simp [U6dup, mkPt_apply_0, mkPt_apply_1] <;> norm_num⟩
    · exact ⟨mkPt 1 0, hcheck _ _ _ fun i => by fin_cases i <;> simp [U6dup, mkPt_apply_0, mkPt_apply_1] <;> norm_num⟩
    · exact ⟨mkPt (-3/4) (1/2), hcheck _ _ _ fun i => by fin_cases i <;> simp [U6dup, mkPt_apply_0, mkPt_apply_1] <;> norm_num⟩
    · exact ⟨mkPt (3/4) (1/2), hcheck _ _ _ fun i => by fin_cases i <;> simp [U6dup, mkPt_apply_0, mkPt_apply_1] <;> norm_num⟩
    · exact ⟨mkPt 0 (-1), hcheck _ _ _ fun i => by fin_cases i <;> simp [U6dup, mkPt_apply_0, mkPt_apply_1]⟩
  · rintro ⟨p, rfl⟩
    exact codewordAt_U6dup_mem p

theorem C6_dup_isClosedConvex : IsClosedConvex C6_dup :=
  C6_dup_isCompactConvex.toClosedConvex

/-! ## Core Euclidean Convex Geometry Lemmas (shared by Parts 3 and 4) -/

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
        < ((1 - a) / a) * (a * ε / (1 - a)) := mul_lt_mul_of_pos_left hqw' (by positivity)
      _ = ε := by field_simp
  have hcomb : (1 - a) • q + a • p = (1 - a) • w + a • p' := by
    simp only [p', smul_add, smul_smul, smul_sub]
    have hne_a : a ≠ 0 := ne_of_gt ha0
    have hcancel : a * ((1 - a) / a) = 1 - a := by field_simp
    rw [hcancel]
    abel
  rw [hcomb]
  exact hWconv hwW hp' (by linarith) (by linarith) (by ring)

lemma convex_mem_interior_of_mem_of_mem_interior {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} (hC : Convex ℝ C) {x y : E} (hx : x ∈ C) (hy : y ∈ interior C)
    {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    (1 - lam) • x + lam • y ∈ interior C := by
  have hball_sub := Metric.isOpen_iff.mp isOpen_interior y hy
  rcases hball_sub with ⟨ε, hε, hball⟩
  rw [mem_interior]
  refine ⟨ball ((1 - lam) • x + lam • y) (lam * ε), ?_, isOpen_ball, Metric.mem_ball_self (by positivity)⟩
  intro z hz
  rw [Metric.mem_ball, dist_eq_norm] at hz
  let y' : E := y + (1 / lam) • (z - ((1 - lam) • x + lam • y))
  have hy'_in : y' ∈ C := by
    apply interior_subset
    apply hball
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : y' - y = (1 / lam) • (z - ((1 - lam) • x + lam • y)) := by simp [y']
    rw [hsub, norm_smul, Real.norm_of_nonneg (by positivity)]
    have hne : lam ≠ 0 := ne_of_gt hlam0
    calc (1 / lam) * ‖z - ((1 - lam) • x + lam • y)‖
        < (1 / lam) * (lam * ε) := mul_lt_mul_of_pos_left hz (by positivity)
      _ = ε := by field_simp
  have hz_eq : z = (1 - lam) • x + lam • y' := by
    have hne : lam ≠ 0 := ne_of_gt hlam0
    have hcancel : lam * (1 / lam) = 1 := by field_simp
    simp only [y', smul_add, smul_smul, hcancel, one_smul]
    abel
  rw [hz_eq]
  exact hC hx hy'_in (by linarith) (le_of_lt hlam0) (by ring)

/-- Abstract LSW Lemma 3.2: Three open convex sets `W1, W2, W3` with `W1 ∩ W2 = W3 ∩ W2 = W123`
cannot have a segment `p1 — p2 — p3` with `p1 ∈ W1`, `p2 ∈ W2 \ W123`, `p3 ∈ W3` when `W123` is nonempty. -/
theorem open_convex_triple_line_impossible {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {W1 W2 W3 W123 : Set E}
    (hW1_op : IsOpen W1) (hW2_op : IsOpen W2) (hW3_op : IsOpen W3) (hW123_op : IsOpen W123)
    (hW1_cv : Convex ℝ W1) (hW2_cv : Convex ℝ W2) (hW3_cv : Convex ℝ W3) (hW123_cv : Convex ℝ W123)
    (hsub1 : W123 ⊆ W1) (hsub2 : W123 ⊆ W2) (hsub3 : W123 ⊆ W3)
    (h12 : ∀ x, x ∈ W1 → x ∈ W2 → x ∈ W123)
    (h32 : ∀ x, x ∈ W3 → x ∈ W2 → x ∈ W123)
    {p1 p3 pc : E} {t0 : ℝ} (ht0_pos : 0 < t0) (ht0_lt1 : t0 < 1)
    (hp1 : p1 ∈ W1) (hp3 : p3 ∈ W3)
    (hp2_W2 : (1 - t0) • p1 + t0 • p3 ∈ W2)
    (hp2_not : (1 - t0) • p1 + t0 • p3 ∉ W123)
    (hpc : pc ∈ W123) : False := by
  let p2 : E := (1 - t0) • p1 + t0 • p3
  let γ : ℝ → E := fun s => (1 - s) • p2 + s • pc
  have hγ_cont : Continuous γ := by fun_prop
  have hγ_W2 : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ W2 := fun s hs =>
    hW2_cv hp2_W2 (hsub2 hpc) (by linarith [hs.2]) hs.1 (by ring)
  let S : Set ℝ := {s ∈ Icc (0 : ℝ) 1 | γ s ∉ W123}
  have h0_S : (0 : ℝ) ∈ S := by
    refine ⟨left_mem_Icc.mpr zero_le_one, ?_⟩
    show γ 0 ∉ W123
    have : γ 0 = p2 := by simp [γ]
    rw [this]
    exact hp2_not
  have hS_ne : S.Nonempty := ⟨0, h0_S⟩
  have hS_bdd : BddAbove S := ⟨1, fun s hs => hs.1.2⟩
  have hS_closed : IsClosed S := isClosed_Icc.inter (hW123_op.isClosed_compl.preimage hγ_cont)
  let sStar : ℝ := sSup S
  have hsStar_S : sStar ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
  have hsStar_ge0 : 0 ≤ sStar := hsStar_S.1.1
  have hsStar_lt1 : sStar < 1 := by
    rcases eq_or_lt_of_le hsStar_S.1.2 with heq | hlt
    · have : γ sStar = pc := by simp [γ, heq]
      exact absurd (this ▸ hpc) hsStar_S.2
    · exact hlt
  have hγ_gt_W123 : ∀ s, sStar < s → s ≤ 1 → γ s ∈ W123 := by
    intro s hgt hle
    by_contra hnot
    have hsS : s ∈ S := ⟨⟨by linarith, hle⟩, hnot⟩
    have := le_csSup hS_bdd hsS
    linarith
  let q : E := γ sStar
  have hq_W2 : q ∈ W2 := hγ_W2 sStar hsStar_S.1
  have hq_not_W123 : q ∉ W123 := hsStar_S.2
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
    have hD_ne : D ≠ 0 := ne_of_gt hD_pos
    have h5 : (ε / (2 * D)) * D = ε / 2 := by field_simp
    linarith
  let l : E := q - δ • (p3 - p1)
  let r : E := q + δ • (p3 - p1)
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
  have hl_W1 : l ∈ W1 := by
    rcases eq_or_lt_of_le hsStar_ge0 with hzero | hpos
    · have hq_cl : q ∈ closure W1 := by
        rw [Metric.mem_closure_iff]
        intro η hη
        let M : ℝ := ‖pc - p2‖ + 1
        let s' : ℝ := min (η / (2 * M)) 1
        have hs'_pos : 0 < s' := lt_min (by positivity) zero_lt_one
        have hs'_le1 : s' ≤ 1 := min_le_right _ _
        refine ⟨γ s', hsub1 (hγ_gt_W123 s' (by linarith) hs'_le1), ?_⟩
        rw [dist_eq_norm]
        have hdiff : q - γ s' = (-s') • (pc - p2) := by
          simp only [q, γ, ← hzero]; module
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
        have hc1 : (1 - δ / t0) * (1 - t0) + δ / t0 = 1 - t0 + δ := by field_simp; ring
        have hc2 : (1 - δ / t0) * t0 = t0 - δ := by field_simp
        have h1 : (1 - t0) • p1 + t0 • p3 - (δ • p3 - δ • p1) = (1 - t0 + δ) • p1 + (t0 - δ) • p3 := by module
        have h2 : ((1 - δ / t0) * (1 - t0)) • p1 + ((1 - δ / t0) * t0) • p3 + (δ / t0) • p1 =
            ((1 - δ / t0) * (1 - t0) + δ / t0) • p1 + ((1 - δ / t0) * t0) • p3 := by module
        rw [h1, h2, hc1, hc2]
      rw [hl_eq]
      exact openSegment_subset_of_mem_closure hW1_op hW1_cv hq_cl hp1 hα0 hα1
    · let α : ℝ := δ / t0
      have hα_pos : 0 < α := by positivity
      have hα_lt : α < 1 - sStar := by
        have h1 : δ ≤ (1 - sStar) * min t0 (1 - t0) / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
        have h2 : min t0 (1 - t0) ≤ t0 := min_le_left _ _
        have h3 : (1 - sStar) * min t0 (1 - t0) / 2 ≤ (1 - sStar) * t0 / 2 := by
          have : 0 ≤ 1 - sStar := by linarith
          nlinarith
        have h4 : δ < (1 - sStar) * t0 := by nlinarith
        exact (div_lt_iff₀ ht0_pos).mpr h4
      have h1mα_pos : 0 < 1 - α := by linarith
      let s1 : ℝ := sStar / (1 - α)
      have hs1_gt : sStar < s1 := by rw [lt_div_iff₀ h1mα_pos]; nlinarith
      have hs1_le1 : s1 ≤ 1 := by rw [div_le_one h1mα_pos]; linarith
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
      exact hW1_cv (hsub1 (hγ_gt_W123 s1 hs1_gt hs1_le1)) hp1 (le_of_lt h1mα_pos) (le_of_lt hα_pos) (by ring)
  have hr_W3 : r ∈ W3 := by
    rcases eq_or_lt_of_le hsStar_ge0 with hzero | hpos
    · have hq_cl : q ∈ closure W3 := by
        rw [Metric.mem_closure_iff]
        intro η hη
        let M : ℝ := ‖pc - p2‖ + 1
        let s' : ℝ := min (η / (2 * M)) 1
        have hs'_pos : 0 < s' := lt_min (by positivity) zero_lt_one
        have hs'_le1 : s' ≤ 1 := min_le_right _ _
        refine ⟨γ s', hsub3 (hγ_gt_W123 s' (by linarith) hs'_le1), ?_⟩
        rw [dist_eq_norm]
        have hdiff : q - γ s' = (-s') • (pc - p2) := by
          simp only [q, γ, ← hzero]; module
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
        have hc1 : (1 - δ / (1 - t0)) * (1 - t0) = 1 - t0 - δ := by field_simp
        have hc2 : (1 - δ / (1 - t0)) * t0 + δ / (1 - t0) = t0 + δ := by field_simp; ring
        have h1 : (1 - t0) • p1 + t0 • p3 + (δ • p3 - δ • p1) = (1 - t0 - δ) • p1 + (t0 + δ) • p3 := by module
        have h2 : ((1 - δ / (1 - t0)) * (1 - t0)) • p1 + ((1 - δ / (1 - t0)) * t0) • p3 + (δ / (1 - t0)) • p3 =
            ((1 - δ / (1 - t0)) * (1 - t0)) • p1 + ((1 - δ / (1 - t0)) * t0 + δ / (1 - t0)) • p3 := by module
        rw [h1, h2, hc1, hc2]
      rw [hr_eq]
      exact openSegment_subset_of_mem_closure hW3_op hW3_cv hq_cl hp3 hβ0 hβ1
    · have h1mt0_pos : 0 < 1 - t0 := by linarith
      let β : ℝ := δ / (1 - t0)
      have hβ_pos : 0 < β := by positivity
      have hβ_lt : β < 1 - sStar := by
        have h1 : δ ≤ (1 - sStar) * min t0 (1 - t0) / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
        have h2 : min t0 (1 - t0) ≤ 1 - t0 := min_le_right _ _
        have h3 : (1 - sStar) * min t0 (1 - t0) / 2 ≤ (1 - sStar) * (1 - t0) / 2 := by
          have : 0 ≤ 1 - sStar := by linarith
          nlinarith
        have h4 : δ < (1 - sStar) * (1 - t0) := by nlinarith
        exact (div_lt_iff₀ h1mt0_pos).mpr h4
      have h1mβ_pos : 0 < 1 - β := by linarith
      let s2 : ℝ := sStar / (1 - β)
      have hs2_gt : sStar < s2 := by rw [lt_div_iff₀ h1mβ_pos]; nlinarith
      have hs2_le1 : s2 ≤ 1 := by rw [div_le_one h1mβ_pos]; linarith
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
      exact hW3_cv (hsub3 (hγ_gt_W123 s2 hs2_gt hs2_le1)) hp3 (le_of_lt h1mβ_pos) (le_of_lt hβ_pos) (by ring)
  have hl_W123 : l ∈ W123 := h12 l hl_W1 hl_W2
  have hr_W123 : r ∈ W123 := h32 r hr_W3 hr_W2
  have hq_mid : q = ((1 : ℝ) / 2) • l + ((1 : ℝ) / 2) • r := by simp only [l, r]; module
  exact hq_not_W123 (hq_mid ▸ hW123_cv hl_W123 hr_W123 (by norm_num) (by norm_num) (by norm_num))

/-! ## Combinatorial properties of `C6_prime` (verified by `decide`) -/

private lemma C6p_0_sub : ∀ σ ∈ C6_prime, (0 : Fin 6) ∈ σ → (2 : Fin 6) ∈ σ ∨ (3 : Fin 6) ∈ σ := by decide
private lemma C6p_5_sub : ∀ σ ∈ C6_prime, (5 : Fin 6) ∈ σ → (1 : Fin 6) ∈ σ ∨ (4 : Fin 6) ∈ σ := by decide
private lemma C6p_4_sub : ∀ σ ∈ C6_prime, (4 : Fin 6) ∈ σ → (5 : Fin 6) ∈ σ ∨ (3 : Fin 6) ∈ σ := by decide
private lemma C6p_14_all : ∀ σ ∈ C6_prime, (1 : Fin 6) ∈ σ → (4 : Fin 6) ∈ σ →
    (2 : Fin 6) ∈ σ ∧ (3 : Fin 6) ∈ σ ∧ (5 : Fin 6) ∈ σ := by decide
private lemma C6p_35_all : ∀ σ ∈ C6_prime, (3 : Fin 6) ∈ σ → (5 : Fin 6) ∈ σ →
    (1 : Fin 6) ∈ σ ∧ (2 : Fin 6) ∈ σ ∧ (4 : Fin 6) ∈ σ := by decide
private lemma C6p_123_all : ∀ σ ∈ C6_prime, (1 : Fin 6) ∈ σ → (2 : Fin 6) ∈ σ → (3 : Fin 6) ∈ σ →
    (4 : Fin 6) ∈ σ ∧ (5 : Fin 6) ∈ σ := by decide
private lemma C6p_234_all : ∀ σ ∈ C6_prime, (2 : Fin 6) ∈ σ → (3 : Fin 6) ∈ σ → (4 : Fin 6) ∈ σ →
    (1 : Fin 6) ∈ σ ∧ (5 : Fin 6) ∈ σ := by decide
private lemma C6p_no_014 : ∀ σ ∈ C6_prime, ¬ ((0 : Fin 6) ∈ σ ∧ (1 : Fin 6) ∈ σ ∧ (4 : Fin 6) ∈ σ) := by decide
private lemma C6p_0125_in : ({0, 1, 2, 5} : Codeword 6) ∈ C6_prime := by decide
private lemma C6p_45_in : ({4, 5} : Codeword 6) ∈ C6_prime := by decide
private lemma C6p_034_in : ({0, 3, 4} : Codeword 6) ∈ C6_prime := by decide
private lemma C6p_12345_in : ({1, 2, 3, 4, 5} : Codeword 6) ∈ C6_prime := by decide

/-! ## Part 3: `C6_prime` is NOT open convex -/

theorem C6_prime_not_open_convex : ¬ IsOpenConvex C6_prime := by
  rintro ⟨d, U, hU, hR⟩
  have hUop : ∀ i, IsOpen (U i) := fun i => (hU i).1
  have hUcv : ∀ i, Convex ℝ (U i) := fun i => (hU i).2
  have hcw : ∀ x, codewordAt U x ∈ C6_prime := fun x => (hR _).mpr ⟨x, rfl⟩
  let W1 := U 1 ∩ U 2
  let W2 := U 2 ∩ U 3
  let W3 := U 3 ∩ U 4
  let W123 := U 1 ∩ U 2 ∩ U 3 ∩ U 4
  rcases (hR _).mp C6p_0125_in with ⟨p1, hp1⟩
  rcases (hR _).mp C6p_034_in with ⟨p3, hp3⟩
  rcases (hR _).mp C6p_12345_in with ⟨pc, hpc⟩
  have hp1_0 : p1 ∈ U 0 := by rw [← mem_codewordAt_iff, hp1]; simp
  have hp1_1 : p1 ∈ U 1 := by rw [← mem_codewordAt_iff, hp1]; simp
  have hp1_2 : p1 ∈ U 2 := by rw [← mem_codewordAt_iff, hp1]; simp
  have hp1_not3 : p1 ∉ U 3 := by rw [← mem_codewordAt_iff, hp1]; decide
  have hp3_0 : p3 ∈ U 0 := by rw [← mem_codewordAt_iff, hp3]; simp
  have hp3_not2 : p3 ∉ U 2 := by rw [← mem_codewordAt_iff, hp3]; decide
  have hp3_3 : p3 ∈ U 3 := by rw [← mem_codewordAt_iff, hp3]; simp
  have hp3_4 : p3 ∈ U 4 := by rw [← mem_codewordAt_iff, hp3]; simp
  have hpc_W123 : pc ∈ W123 := by
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩ <;> rw [← mem_codewordAt_iff, hpc] <;> simp
  have h0_sub : U 0 ⊆ U 2 ∪ U 3 := fun x hx => by
    have := C6p_0_sub _ (hcw x) ((mem_codewordAt_iff U x 0).mpr hx)
    simpa [mem_codewordAt_iff] using this
  have hp1_p3_cov : ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • p1 + t • p3 ∈ U 2 ∪ U 3 := fun t ht =>
    h0_sub (hUcv 0 hp1_0 hp3_0 (by linarith [ht.2]) ht.1 (by ring))
  rcases exists_inter_on_segment_open (hUop 2) (hUop 3) hp1_2 hp3_3 hp1_p3_cov with
    ⟨t0, ht0, hp2_2, hp2_3⟩
  have ht0_pos : 0 < t0 := by
    rcases eq_or_lt_of_le ht0.1 with rfl | hpos
    · simp only [sub_zero, one_smul, zero_smul, add_zero] at hp2_3
      exact absurd hp2_3 hp1_not3
    · exact hpos
  have ht0_lt1 : t0 < 1 := by
    rcases eq_or_lt_of_le ht0.2 with rfl | hlt
    · simp only [sub_self, zero_smul, one_smul, zero_add] at hp2_2
      exact absurd hp2_2 hp3_not2
    · exact hlt
  have hp2_0 : (1 - t0) • p1 + t0 • p3 ∈ U 0 :=
    hUcv 0 hp1_0 hp3_0 (by linarith [ht0.2]) ht0.1 (by ring)
  have hp2_not : (1 - t0) • p1 + t0 • p3 ∉ W123 := fun hW =>
    C6p_no_014 _ (hcw _)
      ⟨(mem_codewordAt_iff U _ 0).mpr hp2_0,
       (mem_codewordAt_iff U _ 1).mpr hW.1.1.1,
       (mem_codewordAt_iff U _ 4).mpr hW.2⟩
  exact open_convex_triple_line_impossible
    ((hUop 1).inter (hUop 2)) ((hUop 2).inter (hUop 3)) ((hUop 3).inter (hUop 4))
    ((((hUop 1).inter (hUop 2)).inter (hUop 3)).inter (hUop 4))
    ((hUcv 1).inter (hUcv 2)) ((hUcv 2).inter (hUcv 3)) ((hUcv 3).inter (hUcv 4))
    ((((hUcv 1).inter (hUcv 2)).inter (hUcv 3)).inter (hUcv 4))
    (fun _ hx => ⟨hx.1.1.1, hx.1.1.2⟩) (fun _ hx => ⟨hx.1.1.2, hx.1.2⟩) (fun _ hx => ⟨hx.1.2, hx.2⟩)
    (fun x hx1 hx2 => by
      have h45 := C6p_123_all _ (hcw x) ((mem_codewordAt_iff U x 1).mpr hx1.1)
        ((mem_codewordAt_iff U x 2).mpr hx1.2) ((mem_codewordAt_iff U x 3).mpr hx2.2)
      exact ⟨⟨⟨hx1.1, hx1.2⟩, hx2.2⟩, (mem_codewordAt_iff U x 4).mp h45.1⟩)
    (fun x hx3 hx2 => by
      have h15 := C6p_234_all _ (hcw x) ((mem_codewordAt_iff U x 2).mpr hx2.1)
        ((mem_codewordAt_iff U x 3).mpr hx2.2) ((mem_codewordAt_iff U x 4).mpr hx3.2)
      exact ⟨⟨⟨(mem_codewordAt_iff U x 1).mp h15.1, hx2.1⟩, hx2.2⟩, hx3.2⟩)
    ht0_pos ht0_lt1 ⟨hp1_1, hp1_2⟩ ⟨hp3_3, hp3_4⟩ ⟨hp2_2, hp2_3⟩ hp2_not hpc_W123

/-! ## Part 4: `C6_prime` is NOT closed convex (affine pullback to `ℝ²` + interior triangle + LSW Lemma 3.2) -/

/-- Any non-degenerate triangle `conv {(0, a), (b, 0), o}` in `ℝ × ℝ` has its barycenter in its interior. -/
private lemma barycenter_mem_interior_triangle {K : Set (ℝ × ℝ)} (hK : Convex ℝ K)
    {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1)
    (hq1 : ((0 : ℝ), a) ∈ K) (hq2 : (b, (0 : ℝ)) ∈ K)
    (ho : (b * (1 - a) / (1 - a * b), a * (1 - b) / (1 - a * b)) ∈ K) :
    ((1 : ℝ) / 3) • ((0 : ℝ), a) + ((1 : ℝ) / 3) • (b, (0 : ℝ)) +
      ((1 : ℝ) / 3) • (b * (1 - a) / (1 - a * b), a * (1 - b) / (1 - a * b)) ∈ interior K := by
  let q1 : ℝ × ℝ := (0, a)
  let q2 : ℝ × ℝ := (b, 0)
  let o : ℝ × ℝ := (b * (1 - a) / (1 - a * b), a * (1 - b) / (1 - a * b))
  let pc : ℝ × ℝ := ((1 : ℝ) / 3) • q1 + ((1 : ℝ) / 3) • q2 + ((1 : ℝ) / 3) • o
  have hab : 0 < 1 - a * b := by nlinarith
  have hdet : 0 < a * b * (1 - a) * (1 - b) / (1 - a * b) := by
    have : 0 < 1 - a := by linarith
    have : 0 < 1 - b := by linarith
    positivity
  let D : ℝ := a * b * (1 - a) * (1 - b) / (1 - a * b)
  let Cbound : ℝ := (|a * b * (1 - a) / (1 - a * b)| + |b * (1 - a) / (1 - a * b)| + |a| + |b| + 1) / D
  have hCbound_pos : 0 < Cbound := by positivity
  let ε : ℝ := 1 / (6 * Cbound)
  have hε_pos : 0 < ε := by positivity
  rw [mem_interior]
  refine ⟨ball pc ε, ?_, isOpen_ball, Metric.mem_ball_self hε_pos⟩
  intro z hz
  rw [Metric.mem_ball, dist_eq_norm] at hz
  have hdx : |z.1 - pc.1| < ε := by
    have hle : ‖z.1 - pc.1‖ ≤ ‖z - pc‖ := norm_fst_le (z - pc)
    rw [Real.norm_eq_abs] at hle
    linarith
  have hdy : |z.2 - pc.2| < ε := by
    have hle : ‖z.2 - pc.2‖ ≤ ‖z - pc‖ := norm_snd_le (z - pc)
    rw [Real.norm_eq_abs] at hle
    linarith
  let dx : ℝ := z.1 - pc.1
  let dy : ℝ := z.2 - pc.2
  let du : ℝ := (-(a * b * (1 - a) / (1 - a * b)) * dx - (b * (1 - a) / (1 - a * b)) * dy) / D
  let dv : ℝ := (a * dx + b * dy) / D
  have hdu_abs : |du| < 1 / 6 := by
    have h1 : |-(a * b * (1 - a) / (1 - a * b)) * dx - (b * (1 - a) / (1 - a * b)) * dy|
        ≤ |a * b * (1 - a) / (1 - a * b)| * |dx| + |b * (1 - a) / (1 - a * b)| * |dy| := by
      calc |-(a * b * (1 - a) / (1 - a * b)) * dx - (b * (1 - a) / (1 - a * b)) * dy|
          ≤ |-(a * b * (1 - a) / (1 - a * b)) * dx| + |(b * (1 - a) / (1 - a * b)) * dy| := abs_sub _ _
        _ = |a * b * (1 - a) / (1 - a * b)| * |dx| + |b * (1 - a) / (1 - a * b)| * |dy| := by
            rw [abs_mul, abs_neg, abs_mul]
    rw [show |du| = |-(a * b * (1 - a) / (1 - a * b)) * dx - (b * (1 - a) / (1 - a * b)) * dy| / D by
      simp only [du, abs_div]; rw [abs_of_pos (show 0 < D from hdet)]]
    have h3 : (|a * b * (1 - a) / (1 - a * b)| + |b * (1 - a) / (1 - a * b)| + |a| + |b| + 1) * ε / D = 1 / 6 := by
      simp only [ε, Cbound]
      have hD_ne : D ≠ 0 := ne_of_gt hdet
      have hnum_ne : |a * b * (1 - a) / (1 - a * b)| + |b * (1 - a) / (1 - a * b)| + |a| + |b| + 1 ≠ 0 := by positivity
      field_simp
    have hlt_strict : |a * b * (1 - a) / (1 - a * b)| * |dx| + |b * (1 - a) / (1 - a * b)| * |dy|
        < (|a * b * (1 - a) / (1 - a * b)| + |b * (1 - a) / (1 - a * b)| + |a| + |b| + 1) * ε := by
      nlinarith [abs_nonneg (a * b * (1 - a) / (1 - a * b)), abs_nonneg (b * (1 - a) / (1 - a * b)),
                 abs_nonneg a, abs_nonneg b]
    have hdiv : |-(a * b * (1 - a) / (1 - a * b)) * dx - (b * (1 - a) / (1 - a * b)) * dy| / D
        < (|a * b * (1 - a) / (1 - a * b)| + |b * (1 - a) / (1 - a * b)| + |a| + |b| + 1) * ε / D :=
      div_lt_div_of_pos_right (lt_of_le_of_lt h1 hlt_strict) hdet
    linarith
  have hdv_abs : |dv| < 1 / 6 := by
    have h1 : |a * dx + b * dy| ≤ |a| * |dx| + |b| * |dy| := by
      calc |a * dx + b * dy| ≤ |a * dx| + |b * dy| := abs_add_le _ _
        _ = |a| * |dx| + |b| * |dy| := by rw [abs_mul, abs_mul]
    have hlt_strict : |a| * |dx| + |b| * |dy|
        < (|a * b * (1 - a) / (1 - a * b)| + |b * (1 - a) / (1 - a * b)| + |a| + |b| + 1) * ε := by
      nlinarith [abs_nonneg (a * b * (1 - a) / (1 - a * b)), abs_nonneg (b * (1 - a) / (1 - a * b)),
                 abs_nonneg a, abs_nonneg b]
    rw [show |dv| = |a * dx + b * dy| / D by
      simp only [dv, abs_div]; rw [abs_of_pos (show 0 < D from hdet)]]
    have h3 : (|a * b * (1 - a) / (1 - a * b)| + |b * (1 - a) / (1 - a * b)| + |a| + |b| + 1) * ε / D = 1 / 6 := by
      simp only [ε, Cbound]
      have hD_ne : D ≠ 0 := ne_of_gt hdet
      have hnum_ne : |a * b * (1 - a) / (1 - a * b)| + |b * (1 - a) / (1 - a * b)| + |a| + |b| + 1 ≠ 0 := by positivity
      field_simp
    have hdiv : |a * dx + b * dy| / D
        < (|a * b * (1 - a) / (1 - a * b)| + |b * (1 - a) / (1 - a * b)| + |a| + |b| + 1) * ε / D :=
      div_lt_div_of_pos_right (lt_of_le_of_lt h1 hlt_strict) hdet
    linarith
  let w2 : ℝ := 1 / 3 + du
  let w3 : ℝ := 1 / 3 + dv
  let w1 : ℝ := 1 / 3 - du - dv
  have hdu_bnd := abs_lt.mp hdu_abs
  have hdv_bnd := abs_lt.mp hdv_abs
  have hw1 : 0 ≤ w1 := by simp only [w1]; linarith [hdu_bnd.2, hdv_bnd.2]
  have hw2 : 0 ≤ w2 := by simp only [w2]; linarith [hdu_bnd.1]
  have hw3 : 0 ≤ w3 := by simp only [w3]; linarith [hdv_bnd.1]
  have hz_eq : z = w1 • q1 + w2 • q2 + w3 • o := by
    have hne1 : 1 - a * b ≠ 0 := ne_of_gt hab
    have hne2 : 1 - a ≠ 0 := by linarith
    have hne3 : 1 - b ≠ 0 := by linarith
    have hne_a : a ≠ 0 := ne_of_gt ha0
    have hne_b : b ≠ 0 := ne_of_gt hb0
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, w1, w2, w3, q1, q2, o, du, dv, D, dx, dy, pc]
      field_simp
      ring
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, w1, w2, w3, q1, q2, o, du, dv, D, dx, dy, pc]
      field_simp
      ring
  rw [hz_eq]
  have hw23 : 0 < w2 + w3 := by simp only [w2, w3]; linarith [hdu_bnd.1, hdv_bnd.1]
  let m : ℝ × ℝ := (w2 / (w2 + w3)) • q2 + (w3 / (w2 + w3)) • o
  have hm_K : m ∈ K := by
    have hne : w2 + w3 ≠ 0 := ne_of_gt hw23
    exact hK hq2 ho (by positivity) (by positivity) (by field_simp)
  have hcomb : w1 • q1 + w2 • q2 + w3 • o = w1 • q1 + (w2 + w3) • m := by
    have hne : w2 + w3 ≠ 0 := ne_of_gt hw23
    simp only [m, smul_add, smul_smul]
    have h1 : (w2 + w3) * (w2 / (w2 + w3)) = w2 := by field_simp
    have h2 : (w2 + w3) * (w3 / (w2 + w3)) = w3 := by field_simp
    rw [h1, h2]
    abel
  rw [hcomb]
  exact hK hq1 hm_K hw1 (le_of_lt hw23) (by simp only [w1, w2, w3]; ring)

theorem C6_prime_not_closed_convex : ¬ IsClosedConvex C6_prime := by
  rintro ⟨d, V, hV, hR⟩
  have hVcl : ∀ i, IsClosed (V i) := fun i => (hV i).1
  have hVcv : ∀ i, Convex ℝ (V i) := fun i => (hV i).2
  have hcw : ∀ x, codewordAt V x ∈ C6_prime := fun x => (hR _).mpr ⟨x, rfl⟩
  rcases (hR _).mp C6p_0125_in with ⟨p1, hp1⟩
  rcases (hR _).mp C6p_45_in with ⟨p2, hp2⟩
  rcases (hR _).mp C6p_034_in with ⟨p3, hp3⟩
  have hp1_0 : p1 ∈ V 0 := by rw [← mem_codewordAt_iff, hp1]; simp
  have hp1_1 : p1 ∈ V 1 := by rw [← mem_codewordAt_iff, hp1]; simp
  have hp1_2 : p1 ∈ V 2 := by rw [← mem_codewordAt_iff, hp1]; simp
  have hp1_not3 : p1 ∉ V 3 := by rw [← mem_codewordAt_iff, hp1]; decide
  have hp1_not4 : p1 ∉ V 4 := by rw [← mem_codewordAt_iff, hp1]; decide
  have hp1_5 : p1 ∈ V 5 := by rw [← mem_codewordAt_iff, hp1]; simp
  have hp2_not1 : p2 ∉ V 1 := by rw [← mem_codewordAt_iff, hp2]; decide
  have hp2_not3 : p2 ∉ V 3 := by rw [← mem_codewordAt_iff, hp2]; decide
  have hp2_4 : p2 ∈ V 4 := by rw [← mem_codewordAt_iff, hp2]; simp
  have hp2_5 : p2 ∈ V 5 := by rw [← mem_codewordAt_iff, hp2]; simp
  have hp3_0 : p3 ∈ V 0 := by rw [← mem_codewordAt_iff, hp3]; simp
  have hp3_not2 : p3 ∉ V 2 := by rw [← mem_codewordAt_iff, hp3]; decide
  have hp3_3 : p3 ∈ V 3 := by rw [← mem_codewordAt_iff, hp3]; simp
  have hp3_4 : p3 ∈ V 4 := by rw [← mem_codewordAt_iff, hp3]; simp
  have hp3_not5 : p3 ∉ V 5 := by rw [← mem_codewordAt_iff, hp3]; decide
  let Φ : ℝ × ℝ → EuclideanSpace ℝ (Fin d) := fun uv => (1 - uv.1 - uv.2) • p2 + uv.1 • p1 + uv.2 • p3
  have hΦ_cont : Continuous Φ := by fun_prop
  have hΦ_aff : ∀ (s t : ℝ), s + t = 1 → ∀ x y : ℝ × ℝ, Φ (s • x + t • y) = s • Φ x + t • Φ y := by
    intro s t hst x y
    simp only [Φ, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    have hcoeff : 1 - (s * x.1 + t * y.1) - (s * x.2 + t * y.2) =
        s * (1 - x.1 - x.2) + t * (1 - y.1 - y.2) := by nlinarith
    rw [hcoeff]
    module
  let Vt : Fin 6 → Set (ℝ × ℝ) := fun i => Φ ⁻¹' (V i)
  have hVt_cl : ∀ i, IsClosed (Vt i) := fun i => (hVcl i).preimage hΦ_cont
  have hVt_cv : ∀ i, Convex ℝ (Vt i) := fun i x hx y hy s t hs ht hst => by
    show Φ (s • x + t • y) ∈ V i
    rw [hΦ_aff s t hst x y]
    exact hVcv i hx hy hs ht hst
  have hVt_5_sub : Vt 5 ⊆ Vt 1 ∪ Vt 4 := fun x hx => by
    have := C6p_5_sub _ (hcw (Φ x)) ((mem_codewordAt_iff V (Φ x) 5).mpr hx)
    simpa [Vt, mem_codewordAt_iff] using this
  have hVt_4_sub : Vt 4 ⊆ Vt 5 ∪ Vt 3 := fun x hx => by
    have := C6p_4_sub _ (hcw (Φ x)) ((mem_codewordAt_iff V (Φ x) 4).mpr hx)
    simpa [Vt, mem_codewordAt_iff] using this
  have hVt_0_sub : Vt 0 ⊆ Vt 2 ∪ Vt 3 := fun x hx => by
    have := C6p_0_sub _ (hcw (Φ x)) ((mem_codewordAt_iff V (Φ x) 0).mpr hx)
    simpa [Vt, mem_codewordAt_iff] using this
  let K : Set (ℝ × ℝ) := Vt 1 ∩ Vt 4
  have hK_cl : IsClosed K := (hVt_cl 1).inter (hVt_cl 4)
  have hK_cv : Convex ℝ K := (hVt_cv 1).inter (hVt_cv 4)
  have hK_all : ∀ x ∈ K, x ∈ Vt 1 ∧ x ∈ Vt 2 ∧ x ∈ Vt 3 ∧ x ∈ Vt 4 ∧ x ∈ Vt 5 := by
    intro x ⟨hx1, hx4⟩
    have h235 := C6p_14_all _ (hcw (Φ x)) ((mem_codewordAt_iff V (Φ x) 1).mpr hx1)
      ((mem_codewordAt_iff V (Φ x) 4).mpr hx4)
    exact ⟨hx1, (mem_codewordAt_iff V (Φ x) 2).mp h235.1,
           (mem_codewordAt_iff V (Φ x) 3).mp h235.2.1, hx4,
           (mem_codewordAt_iff V (Φ x) 5).mp h235.2.2⟩
  have h35_to_K : ∀ x, x ∈ Vt 3 → x ∈ Vt 5 → x ∈ K := by
    intro x hx3 hx5
    have h124 := C6p_35_all _ (hcw (Φ x)) ((mem_codewordAt_iff V (Φ x) 3).mpr hx3)
      ((mem_codewordAt_iff V (Φ x) 5).mpr hx5)
    exact ⟨(mem_codewordAt_iff V (Φ x) 1).mp h124.1, (mem_codewordAt_iff V (Φ x) 4).mp h124.2.2⟩
  have h123_to_K : ∀ x, x ∈ Vt 1 → x ∈ Vt 2 → x ∈ Vt 3 → x ∈ K := by
    intro x hx1 hx2 hx3
    have h45 := C6p_123_all _ (hcw (Φ x)) ((mem_codewordAt_iff V (Φ x) 1).mpr hx1)
      ((mem_codewordAt_iff V (Φ x) 2).mpr hx2) ((mem_codewordAt_iff V (Φ x) 3).mpr hx3)
    exact ⟨hx1, (mem_codewordAt_iff V (Φ x) 4).mp h45.1⟩
  have h234_to_K : ∀ x, x ∈ Vt 2 → x ∈ Vt 3 → x ∈ Vt 4 → x ∈ K := by
    intro x hx2 hx3 hx4
    have h15 := C6p_234_all _ (hcw (Φ x)) ((mem_codewordAt_iff V (Φ x) 2).mpr hx2)
      ((mem_codewordAt_iff V (Φ x) 3).mpr hx3) ((mem_codewordAt_iff V (Φ x) 4).mpr hx4)
    exact ⟨(mem_codewordAt_iff V (Φ x) 1).mp h15.1, hx4⟩
  have h0_disj_K : ∀ x, x ∈ Vt 0 → x ∉ K := fun x hx0 hxK =>
    C6p_no_014 _ (hcw (Φ x))
      ⟨(mem_codewordAt_iff V (Φ x) 0).mpr hx0,
       (mem_codewordAt_iff V (Φ x) 1).mpr hxK.1,
       (mem_codewordAt_iff V (Φ x) 4).mpr hxK.2⟩
  have hΦ_00 : Φ (0, 0) = p2 := by simp [Φ]
  have hΦ_10 : Φ (1, 0) = p1 := by simp [Φ]
  have hΦ_01 : Φ (0, 1) = p3 := by simp [Φ]
  have hseg_b : ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • ((0 : ℝ), (0 : ℝ)) + t • ((1 : ℝ), (0 : ℝ)) ∈ Vt 4 ∪ Vt 1 := by
    intro t ht
    have h5 : (1 - t) • ((0 : ℝ), (0 : ℝ)) + t • ((1 : ℝ), (0 : ℝ)) ∈ Vt 5 :=
      hVt_cv 5 (show Φ (0, 0) ∈ V 5 by rwa [hΦ_00]) (show Φ (1, 0) ∈ V 5 by rwa [hΦ_10])
        (by linarith [ht.2]) ht.1 (by ring)
    exact (hVt_5_sub h5).symm
  rcases exists_inter_on_segment_closed (hVt_cl 4) (hVt_cl 1)
      (show Φ (0, 0) ∈ V 4 by rwa [hΦ_00]) (show Φ (1, 0) ∈ V 1 by rwa [hΦ_10]) hseg_b with
    ⟨b, hb, hq2_4, hq2_1⟩
  have hq2_eq : (1 - b) • ((0 : ℝ), (0 : ℝ)) + b • ((1 : ℝ), (0 : ℝ)) = (b, 0) := by ext <;> simp
  rw [hq2_eq] at hq2_4 hq2_1
  have hq2_K : (b, (0 : ℝ)) ∈ K := ⟨hq2_1, hq2_4⟩
  have hb0 : 0 < b := by
    rcases eq_or_lt_of_le hb.1 with rfl | hpos
    · exact absurd (by simpa [Vt, hΦ_00] using hq2_1) hp2_not1
    · exact hpos
  have hb1 : b < 1 := by
    rcases eq_or_lt_of_le hb.2 with rfl | hlt
    · exact absurd (by simpa [Vt, hΦ_10] using hq2_4) hp1_not4
    · exact hlt
  have hseg_a : ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • ((0 : ℝ), (0 : ℝ)) + t • ((0 : ℝ), (1 : ℝ)) ∈ Vt 5 ∪ Vt 3 := by
    intro t ht
    have h4 : (1 - t) • ((0 : ℝ), (0 : ℝ)) + t • ((0 : ℝ), (1 : ℝ)) ∈ Vt 4 :=
      hVt_cv 4 (show Φ (0, 0) ∈ V 4 by rwa [hΦ_00]) (show Φ (0, 1) ∈ V 4 by rwa [hΦ_01])
        (by linarith [ht.2]) ht.1 (by ring)
    exact hVt_4_sub h4
  rcases exists_inter_on_segment_closed (hVt_cl 5) (hVt_cl 3)
      (show Φ (0, 0) ∈ V 5 by rwa [hΦ_00]) (show Φ (0, 1) ∈ V 3 by rwa [hΦ_01]) hseg_a with
    ⟨a, ha, hq1_5, hq1_3⟩
  have hq1_eq : (1 - a) • ((0 : ℝ), (0 : ℝ)) + a • ((0 : ℝ), (1 : ℝ)) = (0, a) := by ext <;> simp
  rw [hq1_eq] at hq1_5 hq1_3
  have hq1_K : ((0 : ℝ), a) ∈ K := h35_to_K (0, a) hq1_3 hq1_5
  have ha0 : 0 < a := by
    rcases eq_or_lt_of_le ha.1 with rfl | hpos
    · exact absurd (by simpa [Vt, hΦ_00] using hq1_3) hp2_not3
    · exact hpos
  have ha1 : a < 1 := by
    rcases eq_or_lt_of_le ha.2 with rfl | hlt
    · exact absurd (by simpa [Vt, hΦ_01] using hq1_5) hp3_not5
    · exact hlt
  have hseg_t0 : ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • ((1 : ℝ), (0 : ℝ)) + t • ((0 : ℝ), (1 : ℝ)) ∈ Vt 2 ∪ Vt 3 := by
    intro t ht
    have h0 : (1 - t) • ((1 : ℝ), (0 : ℝ)) + t • ((0 : ℝ), (1 : ℝ)) ∈ Vt 0 :=
      hVt_cv 0 (show Φ (1, 0) ∈ V 0 by rwa [hΦ_10]) (show Φ (0, 1) ∈ V 0 by rwa [hΦ_01])
        (by linarith [ht.2]) ht.1 (by ring)
    exact hVt_0_sub h0
  rcases exists_inter_on_segment_closed (hVt_cl 2) (hVt_cl 3)
      (show Φ (1, 0) ∈ V 2 by rwa [hΦ_10]) (show Φ (0, 1) ∈ V 3 by rwa [hΦ_01]) hseg_t0 with
    ⟨t0, ht0, hm_2, hm_3⟩
  let m0 : ℝ × ℝ := (1 - t0) • ((1 : ℝ), (0 : ℝ)) + t0 • ((0 : ℝ), (1 : ℝ))
  have hm_0 : m0 ∈ Vt 0 :=
    hVt_cv 0 (show Φ (1, 0) ∈ V 0 by rwa [hΦ_10]) (show Φ (0, 1) ∈ V 0 by rwa [hΦ_01])
      (by linarith [ht0.2]) ht0.1 (by ring)
  have ht0_pos : 0 < t0 := by
    rcases eq_or_lt_of_le ht0.1 with rfl | hpos
    · simp only [sub_zero, one_smul, zero_smul, add_zero] at hm_3
      exact absurd (by simpa [Vt, hΦ_10] using hm_3) hp1_not3
    · exact hpos
  have ht0_lt1 : t0 < 1 := by
    rcases eq_or_lt_of_le ht0.2 with rfl | hlt
    · simp only [sub_self, zero_smul, one_smul, zero_add] at hm_2
      exact absurd (by simpa [Vt, hΦ_01] using hm_2) hp3_not2
    · exact hlt
  have hab : 0 < 1 - a * b := by nlinarith
  let o : ℝ × ℝ := (b * (1 - a) / (1 - a * b), a * (1 - b) / (1 - a * b))
  have ho_1 : o ∈ Vt 1 := by
    have heq : o = ((1 - b) / (1 - a * b)) • ((0 : ℝ), a) + (b * (1 - a) / (1 - a * b)) • ((1 : ℝ), (0 : ℝ)) := by
      have hne : 1 - a * b ≠ 0 := ne_of_gt hab
      ext <;> simp [o]
      field_simp
    rw [heq]
    have h1 : 0 ≤ (1 - b) / (1 - a * b) := div_nonneg (by linarith) (le_of_lt hab)
    have h2 : 0 ≤ b * (1 - a) / (1 - a * b) := div_nonneg (mul_nonneg (le_of_lt hb0) (by linarith)) (le_of_lt hab)
    have hsum : (1 - b) / (1 - a * b) + b * (1 - a) / (1 - a * b) = 1 := by
      rw [← add_div, show (1 - b) + b * (1 - a) = 1 - a * b by ring]
      exact div_self (ne_of_gt hab)
    exact hVt_cv 1 hq1_K.1 (show Φ (1, 0) ∈ V 1 by rwa [hΦ_10]) h1 h2 hsum
  have ho_4 : o ∈ Vt 4 := by
    have heq : o = ((1 - a) / (1 - a * b)) • (b, (0 : ℝ)) + (a * (1 - b) / (1 - a * b)) • ((0 : ℝ), (1 : ℝ)) := by
      have hne : 1 - a * b ≠ 0 := ne_of_gt hab
      ext <;> simp [o]
      field_simp
    rw [heq]
    have h1 : 0 ≤ (1 - a) / (1 - a * b) := div_nonneg (by linarith) (le_of_lt hab)
    have h2 : 0 ≤ a * (1 - b) / (1 - a * b) := div_nonneg (mul_nonneg (le_of_lt ha0) (by linarith)) (le_of_lt hab)
    have hsum : (1 - a) / (1 - a * b) + a * (1 - b) / (1 - a * b) = 1 := by
      rw [← add_div, show (1 - a) + a * (1 - b) = 1 - a * b by ring]
      exact div_self (ne_of_gt hab)
    exact hVt_cv 4 hq2_K.2 (show Φ (0, 1) ∈ V 4 by rwa [hΦ_01]) h1 h2 hsum
  let pc : ℝ × ℝ := ((1 : ℝ) / 3) • ((0 : ℝ), a) + ((1 : ℝ) / 3) • (b, (0 : ℝ)) + ((1 : ℝ) / 3) • o
  have hpc_intK : pc ∈ interior K := barycenter_mem_interior_triangle hK_cv ha0 ha1 hb0 hb1 hq1_K hq2_K ⟨ho_1, ho_4⟩
  have hm0_notK : m0 ∉ K := h0_disj_K m0 hm_0
  rcases Metric.isOpen_iff.mp hK_cl.isOpen_compl m0 hm0_notK with ⟨ε, hε, hball_notK⟩
  let M : ℝ := ‖pc - m0‖ + 1
  let lam : ℝ := min (ε / (2 * M)) (1 / 2)
  have hlam0 : 0 < lam := lt_min (by positivity) (by norm_num)
  have hlam1 : lam < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  let W1 : Set (ℝ × ℝ) := interior (Vt 1 ∩ Vt 2)
  let W2 : Set (ℝ × ℝ) := interior (Vt 2 ∩ Vt 3)
  let W3 : Set (ℝ × ℝ) := interior (Vt 3 ∩ Vt 4)
  let W123 : Set (ℝ × ℝ) := interior K
  have hK_sub12 : K ⊆ Vt 1 ∩ Vt 2 := fun x hx => ⟨(hK_all x hx).1, (hK_all x hx).2.1⟩
  have hK_sub23 : K ⊆ Vt 2 ∩ Vt 3 := fun x hx => ⟨(hK_all x hx).2.1, (hK_all x hx).2.2.1⟩
  have hK_sub34 : K ⊆ Vt 3 ∩ Vt 4 := fun x hx => ⟨(hK_all x hx).2.2.1, (hK_all x hx).2.2.2.1⟩
  let p1' : ℝ × ℝ := (1 - lam) • ((1 : ℝ), (0 : ℝ)) + lam • pc
  let p3' : ℝ × ℝ := (1 - lam) • ((0 : ℝ), (1 : ℝ)) + lam • pc
  let p2' : ℝ × ℝ := (1 - lam) • m0 + lam • pc
  have hp2'_eq : (1 - t0) • p1' + t0 • p3' = p2' := by
    simp only [p1', p3', p2', m0]
    module
  have hp1'_W1 : p1' ∈ W1 :=
    convex_mem_interior_of_mem_of_mem_interior ((hVt_cv 1).inter (hVt_cv 2))
      ⟨show Φ (1, 0) ∈ V 1 by rwa [hΦ_10], show Φ (1, 0) ∈ V 2 by rwa [hΦ_10]⟩
      (interior_mono hK_sub12 hpc_intK) hlam0 hlam1
  have hp3'_W3 : p3' ∈ W3 :=
    convex_mem_interior_of_mem_of_mem_interior ((hVt_cv 3).inter (hVt_cv 4))
      ⟨show Φ (0, 1) ∈ V 3 by rwa [hΦ_01], show Φ (0, 1) ∈ V 4 by rwa [hΦ_01]⟩
      (interior_mono hK_sub34 hpc_intK) hlam0 hlam1
  have hp2'_W2 : p2' ∈ W2 :=
    convex_mem_interior_of_mem_of_mem_interior ((hVt_cv 2).inter (hVt_cv 3))
      ⟨hm_2, hm_3⟩ (interior_mono hK_sub23 hpc_intK) hlam0 hlam1
  have hp2'_notW123 : p2' ∉ W123 := by
    intro hmem
    have hp2'_K : p2' ∈ K := interior_subset hmem
    have hp2'_ball : p2' ∈ ball m0 ε := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hdiff : p2' - m0 = lam • (pc - m0) := by simp only [p2']; module
      rw [hdiff, norm_smul, Real.norm_of_nonneg (le_of_lt hlam0)]
      have h1 : lam ≤ ε / (2 * M) := min_le_left _ _
      have h2 : ‖pc - m0‖ < M := by simp [M]
      have h3 : lam * ‖pc - m0‖ ≤ (ε / (2 * M)) * ‖pc - m0‖ :=
        mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      have h4 : (ε / (2 * M)) * ‖pc - m0‖ < (ε / (2 * M)) * M :=
        mul_lt_mul_of_pos_left h2 (by positivity)
      have hM_ne : M ≠ 0 := by positivity
      have h5 : (ε / (2 * M)) * M = ε / 2 := by field_simp
      linarith
    exact hball_notK hp2'_ball hp2'_K
  exact open_convex_triple_line_impossible
    isOpen_interior isOpen_interior isOpen_interior isOpen_interior
    ((hVt_cv 1).inter (hVt_cv 2)).interior ((hVt_cv 2).inter (hVt_cv 3)).interior
    ((hVt_cv 3).inter (hVt_cv 4)).interior hK_cv.interior
    (interior_mono hK_sub12) (interior_mono hK_sub23) (interior_mono hK_sub34)
    (fun x hx1 hx2 => by
      have : x ∈ interior ((Vt 1 ∩ Vt 2) ∩ (Vt 2 ∩ Vt 3)) := by
        rw [interior_inter]; exact ⟨hx1, hx2⟩
      exact interior_mono (fun y (hy : y ∈ (Vt 1 ∩ Vt 2) ∩ (Vt 2 ∩ Vt 3)) => h123_to_K y hy.1.1 hy.1.2 hy.2.2) this)
    (fun x hx3 hx2 => by
      have : x ∈ interior ((Vt 3 ∩ Vt 4) ∩ (Vt 2 ∩ Vt 3)) := by
        rw [interior_inter]; exact ⟨hx3, hx2⟩
      exact interior_mono (fun y (hy : y ∈ (Vt 3 ∩ Vt 4) ∩ (Vt 2 ∩ Vt 3)) => h234_to_K y hy.2.1 hy.2.2 hy.1.2) this)
    ht0_pos ht0_lt1 hp1'_W1 hp3'_W3 (hp2'_eq ▸ hp2'_W2) (hp2'_eq ▸ hp2'_notW123) hpc_intK

/-! ## Main Theorem: 6-Neuron Double Breakthrough -/

theorem six_neuron_double_breakthrough :
    ∃ (C_sub C_sup : NeuralCode 6),
      C_sub ⊂ C_sup ∧
      deltaOf C_sub = deltaOf C_sup ∧
      IsCompactConvex C_sub ∧
      IsClosedConvex C_sub ∧
      LocallyGood C_sup ∧
      ¬ IsOpenConvex C_sup ∧
      ¬ IsClosedConvex C_sup :=
  ⟨C6_dup, C6_prime, C6_dup_ssubset_C6_prime, deltaOf_C6_prime_eq,
   C6_dup_isCompactConvex, C6_dup_isClosedConvex, C6_prime_locallyGood,
   C6_prime_not_open_convex, C6_prime_not_closed_convex⟩

#print axioms six_neuron_double_breakthrough

end NeuralCodeSixNeurons
