import Mathlib
import DigitSums.H1.TypeIProdMeasure

/-!
# The coin coupling in the proof of `lem:EC`

Final text `/tmp/final/P1.tex`, ll. 2620–2622 (proof of `lem:EC`): "Put `η = 2^{-1-B-2H}`. The sum
of these two laws times `η` is dominated pointwise by the input law. Draw independent
`Bernoulli(η)` coins `A_i, B_i` (with fresh initial `A_0`); mark tile `i` if `A_{i-1} B_i = 1`,
apply the switch on a mark, reset on an unmarked tile with `A_i = 1`, and otherwise draw from the
normalized residual law. Given `A_{i-1} = a`, the assigned submeasure is
`a η · switch + (1 - a η) η · reset`, so the product law is preserved and marks are independent
with probability `p = η²`."

We prove this in an abstract form. Tiles are `Fin m` in a single chain; tile `i` carries data in a
finite type `Ω i` with input law `μ i`, switch law `sw i` and reset law `rs i`. The coin before
tile `i` is `a i.castSucc`, the coin after it is `a i.succ` (so `a : Fin (m+1) → Bool`, with
`a 0` the fresh initial coin), and `b i` is the second coin of tile `i`.

Main result (proved, standard axioms):
* `chain_coupling`: if `η (sw + rs) ≤ μ` pointwise and the conditional averages of `G` satisfy
  `‖𝔼 G‖ ≤ Ψ S` whenever the marked set is `S`, the switch law is used on `S` and the tile below
  each marked tile outside `S` carries reset data, then `‖𝔼_μ G‖ ≤ 𝔼_S Ψ S` for the product mask
  `S` of retention `η²`.
-/

open Finset
open scoped BigOperators

noncomputable section

set_option linter.unusedSectionVars false

namespace DigitSums.H1.TypeI

/-- The weight of a `Bernoulli(η)` coin. -/
def coinW (η : ℝ) (a : Bool) : ℝ := if a then η else 1 - η

lemma coinW_nonneg {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) (a : Bool) : 0 ≤ coinW η a := by
  cases a <;> simp [coinW] <;> linarith

lemma sum_coinW (η : ℝ) : ∑ a : Bool, coinW η a = 1 := by simp [coinW]

lemma sum_prod_coinW {ι : Type*} [Fintype ι] [DecidableEq ι] (η : ℝ) :
    ∑ a : ι → Bool, ∏ k, coinW η (a k) = 1 := by
  rw [← Fintype.prod_sum (fun (_ : ι) (x : Bool) => coinW η x)]
  simp [Fintype.sum_bool, coinW]

/-- The kernel assigned to a tile given its incoming coin `a`, its outgoing coin `a'` and its
second coin `b`: switch on a mark (`a ∧ b`), reset if unmarked with `a' = 1`, and otherwise the
normalized residual law. -/
def chainKer {α : Type*} (η : ℝ) (μ sw rs : α → ℝ) (a a' b : Bool) (ω : α) : ℝ :=
  if a && b then sw ω else if a' then rs ω else
    (μ ω - (if a then η else 0) * sw ω - (1 - (if a then η else 0)) * η * rs ω) /
      ((1 - (if a then η else 0)) * (1 - η))

lemma chainKer_sum {α : Type*} {η : ℝ} (h0 : 0 < η) (h1 : η < 1) (μ sw rs : α → ℝ)
    (a : Bool) (ω : α) :
    ∑ a' : Bool, ∑ b : Bool, coinW η a' * coinW η b * chainKer η μ sw rs a a' b ω = μ ω := by
  have h1' : (1 - η) ≠ 0 := by linarith
  cases a
  · simp only [chainKer, coinW, Fintype.sum_bool, Bool.false_and, Bool.false_eq_true,
      ↓reduceIte]
    field_simp
    ring
  · simp only [chainKer, coinW, Fintype.sum_bool, Bool.true_and, ↓reduceIte, Bool.false_eq_true]
    field_simp
    ring

lemma chainKer_nonneg {α : Type*} {η : ℝ} (h0 : 0 < η) (h1 : η < 1) {μ sw rs : α → ℝ}
    (hsw : ∀ ω, 0 ≤ sw ω) (hrs : ∀ ω, 0 ≤ rs ω) (hdom : ∀ ω, η * (sw ω + rs ω) ≤ μ ω)
    (a a' b : Bool) (ω : α) : 0 ≤ chainKer η μ sw rs a a' b ω := by
  have hs := hsw ω
  have hr := hrs ω
  have hd := hdom ω
  have hηr : 0 ≤ η * rs ω := by positivity
  have hηs : 0 ≤ η * sw ω := by positivity
  have hηηr : 0 ≤ η * (η * rs ω) := by positivity
  have h1' : 0 < 1 - η := by linarith
  cases a <;> cases a' <;> cases b <;>
    simp only [chainKer, Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte] <;>
    first
    | exact hs
    | exact hr
    | (apply div_nonneg
       · nlinarith
       · positivity)

lemma chainKer_sum_one {α : Type*} [Fintype α] {η : ℝ} (h0 : 0 < η) (h1 : η < 1)
    {μ sw rs : α → ℝ} (hμ : ∑ ω, μ ω = 1) (hsw : ∑ ω, sw ω = 1) (hrs : ∑ ω, rs ω = 1)
    (a a' b : Bool) : ∑ ω, chainKer η μ sw rs a a' b ω = 1 := by
  unfold chainKer
  split_ifs with h2 h3 h4
  · exact hsw
  · exact hrs
  · rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, hμ, hsw, hrs]
    have : (1 - η) * (1 - η) ≠ 0 := by
      have : 1 - η ≠ 0 := by linarith
      positivity
    field_simp
  · rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, hμ, hsw, hrs]
    have : 1 - η ≠ 0 := by linarith
    field_simp

/-- The Markov-chain identity: summing the coins out of the product of the assigned kernels
recovers the product law. -/
lemma chain_sum (η : ℝ) : ∀ (m : ℕ) (K : Fin m → Bool → Bool → Bool → ℝ) (c : Fin m → ℝ),
    (∀ i a, ∑ a' : Bool, ∑ b : Bool, coinW η a' * coinW η b * K i a a' b = c i) →
    ∑ a : Fin (m + 1) → Bool, ∑ b : Fin m → Bool,
      (∏ k, coinW η (a k)) * (∏ i, coinW η (b i)) *
        ∏ i, K i (a i.castSucc) (a i.succ) (b i) = ∏ i, c i := by
  intro m
  induction m with
  | zero =>
    intro K c _
    simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one, Fintype.sum_unique]
    exact sum_prod_coinW η
  | succ m ih =>
    intro K c hK
    set A : (Fin (m + 1) → Bool) → (Fin m → Bool) → ℝ := fun a' b' =>
      (∏ k, coinW η (a' k)) * (∏ i, coinW η (b' i)) *
        ∏ i : Fin m, K i.castSucc (a' i.castSucc) (a' i.succ) (b' i)
    set Bt : Bool → Bool → (Fin (m + 1) → Bool) → ℝ := fun x y a' =>
      coinW η x * coinW η y * K (Fin.last m) (a' (Fin.last m)) x y
    have hA : ∀ f : (Fin (m + 2) → Bool) → ℝ,
        ∑ a, f a = ∑ x : Bool, ∑ a' : Fin (m + 1) → Bool, f (Fin.snoc a' x) := by
      intro f; rw [← (Fin.snocEquiv (fun _ => Bool)).sum_comp, Fintype.sum_prod_type]; rfl
    have hB : ∀ f : (Fin (m + 1) → Bool) → ℝ,
        ∑ b, f b = ∑ y : Bool, ∑ b' : Fin m → Bool, f (Fin.snoc b' y) := by
      intro f; rw [← (Fin.snocEquiv (fun _ => Bool)).sum_comp, Fintype.sum_prod_type]; rfl
    have e1 : ∀ (x : Bool) (a' : Fin (m + 1) → Bool) (y : Bool) (b' : Fin m → Bool),
        (∏ k, coinW η ((Fin.snoc a' x : Fin (m + 2) → Bool) k)) *
          (∏ i, coinW η ((Fin.snoc b' y : Fin (m + 1) → Bool) i)) *
          ∏ i, K i ((Fin.snoc a' x : Fin (m + 2) → Bool) i.castSucc)
            ((Fin.snoc a' x : Fin (m + 2) → Bool) i.succ)
            ((Fin.snoc b' y : Fin (m + 1) → Bool) i) = A a' b' * Bt x y a' := by
      intro x a' y b'
      have e2 : ∀ i : Fin m, (Fin.snoc a' x : Fin (m + 2) → Bool) i.castSucc.succ = a' i.succ := by
        intro i
        rw [Fin.succ_castSucc, Fin.snoc_castSucc]
      rw [Fin.prod_univ_castSucc (fun k => coinW η ((Fin.snoc a' x : Fin (m + 2) → Bool) k)),
        Fin.prod_univ_castSucc (fun i => coinW η ((Fin.snoc b' y : Fin (m + 1) → Bool) i)),
        Fin.prod_univ_castSucc (fun i => K i ((Fin.snoc a' x : Fin (m + 2) → Bool) i.castSucc)
          ((Fin.snoc a' x : Fin (m + 2) → Bool) i.succ) ((Fin.snoc b' y : Fin (m + 1) → Bool) i))]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.succ_last, e2, A, Bt]
      ring
    have hBt : ∀ a' : Fin (m + 1) → Bool, ∑ x : Bool, ∑ y : Bool, Bt x y a' = c (Fin.last m) :=
      fun a' => hK (Fin.last m) (a' (Fin.last m))
    calc _ = ∑ x : Bool, ∑ a' : Fin (m + 1) → Bool, ∑ y : Bool, ∑ b' : Fin m → Bool,
          A a' b' * Bt x y a' := by
          rw [hA]
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun a' _ => ?_
          rw [hB]
          exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun b' _ => e1 x a' y b'
      _ = ∑ a' : Fin (m + 1) → Bool, (∑ b' : Fin m → Bool, A a' b') *
          ∑ x : Bool, ∑ y : Bool, Bt x y a' := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a' _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.sum_mul]
      _ = ∏ i, c i := by
          simp_rw [hBt]
          rw [← Finset.sum_mul, ih (fun i => K i.castSucc) (fun i => c i.castSucc)
            (fun i a => hK i.castSucc a), Fin.prod_univ_castSucc]

/-- Pushforward of a product law under a coordinatewise predicate: the set of coordinates where
the predicate holds is a product mask. -/
lemma sum_prod_filter {ι : Type} {β : Type*} [Fintype ι] [DecidableEq ι] [Fintype β] (ν : β → ℝ)
    (hν : ∑ x, ν x = 1) (φ : β → Prop) [DecidablePred φ] (Ψ : Finset ι → ℝ) :
    ∑ z : ι → β, (∏ i, ν (z i)) * Ψ (univ.filter fun i => φ (z i)) =
      Ep (fun _ => ∑ x ∈ univ.filter φ, ν x) univ Ψ := by
  classical
  unfold Ep
  rw [← Finset.sum_fiberwise_of_maps_to (s := univ) (t := (univ : Finset ι).powerset)
    (g := fun z : ι → β => univ.filter fun i => φ (z i))
    (fun z _ => Finset.mem_powerset.2 (Finset.subset_univ _))
    (fun z => (∏ i, ν (z i)) * Ψ (univ.filter fun i => φ (z i)))]
  refine Finset.sum_congr rfl fun t _ => ?_
  have e1 : ∀ z ∈ univ.filter (fun z : ι → β => (univ.filter fun i => φ (z i)) = t),
      (∏ i, ν (z i)) * Ψ (univ.filter fun i => φ (z i)) = (∏ i, ν (z i)) * Ψ t := by
    intro z hz
    rw [(Finset.mem_filter.1 hz).2]
  rw [Finset.sum_congr rfl e1, ← Finset.sum_mul]
  congr 1
  have e2 : univ.filter (fun z : ι → β => (univ.filter fun i => φ (z i)) = t) =
      Fintype.piFinset (fun i => univ.filter fun x => (φ x ↔ i ∈ t)) := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro h i
      rw [← h]; simp
    · intro h; ext i; simp [h i]
  rw [e2, ← Finset.prod_univ_sum, ← Finset.prod_mul_prod_compl t]
  congr 1
  · refine Finset.prod_congr rfl fun i hi => ?_
    exact Finset.sum_congr (by ext x; simp [hi]) fun _ _ => rfl
  · rw [Finset.compl_eq_univ_sdiff]
    refine Finset.prod_congr rfl fun i hi => ?_
    have hi' : i ∉ t := (Finset.mem_sdiff.1 hi).2
    have : (univ.filter fun x => (φ x ↔ i ∈ t)) = univ.filter fun x => ¬ φ x := by
      ext x; simp [hi']
    rw [this]
    have h := Finset.sum_filter_add_sum_filter_not univ φ ν
    linarith

variable {m : ℕ} {Ω : Fin m → Type*} [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)]

/-- The marked set of a coin configuration. -/
def markSet (a : Fin (m + 1) → Bool) (b : Fin m → Bool) : Finset (Fin m) :=
  univ.filter fun i => (a i.castSucc && b i) = true

lemma sum_coins_markSet (η : ℝ) (Ψ : Finset (Fin m) → ℝ) :
    ∑ a : Fin (m + 1) → Bool, ∑ b : Fin m → Bool,
      ((∏ k, coinW η (a k)) * (∏ i, coinW η (b i))) * Ψ (markSet a b) =
      Ep (fun _ => η ^ 2) univ Ψ := by
  classical
  rw [← (Fin.snocEquiv (fun _ => Bool)).sum_comp, Fintype.sum_prod_type]
  simp only [Fin.snocEquiv_apply]
  have e1 : ∀ (x : Bool) (a' : Fin m → Bool) (b : Fin m → Bool),
      ((∏ k, coinW η ((Fin.snoc a' x : Fin (m + 1) → Bool) k)) * (∏ i, coinW η (b i))) *
        Ψ (markSet (Fin.snoc a' x) b) =
      coinW η x * ((∏ k, coinW η (a' k)) * (∏ i, coinW η (b i)) *
        Ψ (univ.filter fun i => (a' i && b i) = true)) := by
    intro x a' b
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, markSet]
    ring
  simp_rw [e1, ← Finset.mul_sum]
  rw [← Finset.sum_mul, sum_coinW, one_mul]
  -- pair the coins
  have e2 : ∑ a' : Fin m → Bool, ∑ b : Fin m → Bool,
      (∏ k, coinW η (a' k)) * (∏ i, coinW η (b i)) *
        Ψ (univ.filter fun i => (a' i && b i) = true) =
      ∑ z : Fin m → Bool × Bool, (∏ i, (coinW η (z i).1 * coinW η (z i).2)) *
        Ψ (univ.filter fun i => ((z i).1 && (z i).2) = true) := by
    rw [← Fintype.sum_prod_type']
    refine (Fintype.sum_equiv
      (Equiv.arrowProdEquivProdArrow (Fin m) (fun _ => Bool) (fun _ => Bool)).symm _ _ ?_)
    intro p
    simp only [Finset.prod_mul_distrib]
    rfl
  have hν : ∑ z : Bool × Bool, coinW η z.1 * coinW η z.2 = 1 := by
    rw [Fintype.sum_prod_type]; simp [coinW]; ring
  rw [e2, sum_prod_filter (fun z : Bool × Bool => coinW η z.1 * coinW η z.2) hν
    (fun z => (z.1 && z.2) = true) Ψ]
  unfold Ep
  refine Finset.sum_congr rfl fun t _ => ?_
  have e3 : ∑ x ∈ (univ : Finset (Bool × Bool)).filter (fun z => (z.1 && z.2) = true),
      coinW η x.1 * coinW η x.2 = η ^ 2 := by
    rw [show (univ : Finset (Bool × Bool)).filter (fun z => (z.1 && z.2) = true) =
      {(true, true)} by decide]
    simp [coinW]; ring
  simp only [e3]

/-- **The coin coupling** (P1.tex ll. 2620–2622). Let `μ i` be the input law of tile `i`, and
`sw i, rs i` the switch and reset laws with `η (sw + rs) ≤ μ`. Suppose that for every set `S`
and every family of probability laws `ν` that equals the switch law on `S` and the reset law on
each unmarked tile directly below a marked tile, the average of `G` is at most `Ψ S` in modulus.
Then `‖𝔼_μ G‖ ≤ 𝔼_S Ψ(S)` for the product mask `S` of retention `η²`.
Rigor: proved in Lean (standard axioms). -/
theorem chain_coupling {η : ℝ} (h0 : 0 < η) (h1 : η < 1) (μ sw rs : ∀ i, Ω i → ℝ)
    (hμ1 : ∀ i, ∑ ω, μ i ω = 1)
    (hsw0 : ∀ i ω, 0 ≤ sw i ω) (hsw1 : ∀ i, ∑ ω, sw i ω = 1)
    (hrs0 : ∀ i ω, 0 ≤ rs i ω) (hrs1 : ∀ i, ∑ ω, rs i ω = 1)
    (hdom : ∀ i ω, η * (sw i ω + rs i ω) ≤ μ i ω)
    (G : (∀ i, Ω i) → ℂ) (Ψ : Finset (Fin m) → ℝ)
    (hG : ∀ (S : Finset (Fin m)) (ν : ∀ i, Ω i → ℝ), (∀ i ω, 0 ≤ ν i ω) →
      (∀ i, ∑ ω, ν i ω = 1) → (∀ i ∈ S, ν i = sw i) →
      (∀ i : Fin m, ∀ h : i.val + 1 < m, i ∉ S → (⟨i.val + 1, h⟩ : Fin m) ∈ S → ν i = rs i) →
      ‖∑ d : ∀ i, Ω i, (∏ i, ν i (d i) : ℝ) * G d‖ ≤ Ψ S) :
    ‖∑ d : ∀ i, Ω i, (∏ i, μ i (d i) : ℝ) * G d‖ ≤ Ep (fun _ => η ^ 2) univ Ψ := by
  classical
  set W : (Fin (m + 1) → Bool) → (Fin m → Bool) → ℝ :=
    fun a b => (∏ k, coinW η (a k)) * (∏ i, coinW η (b i))
  set ν : (Fin (m + 1) → Bool) → (Fin m → Bool) → ∀ i, Ω i → ℝ :=
    fun a b i => chainKer η (μ i) (sw i) (rs i) (a i.castSucc) (a i.succ) (b i)
  have hW0 : ∀ a b, 0 ≤ W a b := fun a b =>
    mul_nonneg (Finset.prod_nonneg fun k _ => coinW_nonneg h0.le h1.le _)
      (Finset.prod_nonneg fun k _ => coinW_nonneg h0.le h1.le _)
  have hdec : ∀ d : ∀ i, Ω i, (∏ i, μ i (d i)) =
      ∑ a : Fin (m + 1) → Bool, ∑ b : Fin m → Bool, W a b * ∏ i, ν a b i (d i) := by
    intro d
    rw [← chain_sum η m (fun i a a' b => chainKer η (μ i) (sw i) (rs i) a a' b (d i))
      (fun i => μ i (d i)) (fun i a => chainKer_sum h0 h1 _ _ _ a (d i))]
  have hsum : ∑ d : ∀ i, Ω i, (∏ i, μ i (d i) : ℝ) * G d =
      ∑ a : Fin (m + 1) → Bool, ∑ b : Fin m → Bool,
        (W a b : ℂ) * ∑ d : ∀ i, Ω i, (∏ i, ν a b i (d i) : ℝ) * G d := by
    simp_rw [hdec]
    push_cast
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    refine Finset.sum_congr rfl fun d _ => ?_
    ring
  rw [hsum, ← sum_coins_markSet η Ψ]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hW0 a b)]
  refine mul_le_mul_of_nonneg_left ?_ (hW0 a b)
  apply hG (markSet a b) (ν a b)
  · intro i ω
    exact chainKer_nonneg h0 h1 (hsw0 i) (hrs0 i) (hdom i) _ _ _ ω
  · intro i
    exact chainKer_sum_one h0 h1 (hμ1 i) (hsw1 i) (hrs1 i) _ _ _
  · intro i hi
    have hi' : (a i.castSucc && b i) = true := (Finset.mem_filter.1 hi).2
    funext ω
    simp only [ν, chainKer, hi', ↓reduceIte]
  · intro i h hi hi1
    have hi' : ¬ (a i.castSucc && b i) = true := fun h' =>
      hi (Finset.mem_filter.2 ⟨Finset.mem_univ _, h'⟩)
    have hi1' : (a (⟨i.val + 1, h⟩ : Fin m).castSucc && b ⟨i.val + 1, h⟩) = true :=
      (Finset.mem_filter.1 hi1).2
    have ha : a i.succ = true := by
      have e : (⟨i.val + 1, h⟩ : Fin m).castSucc = i.succ := by ext; simp
      rw [e] at hi1'
      simp only [Bool.and_eq_true] at hi1'
      exact hi1'.1
    funext ω
    simp only [ν, chainKer, hi', ha, ↓reduceIte, Bool.false_eq_true]

/-! ## Site-level form

The data of tile `τ` are the data of its sites. Here `ι` indexes sites, `Γ i` is the data type of
site `i`, `unitOf i` its tile, the input law is uniform, and the switch and reset laws of a tile
are products of per-site laws. -/

section Sites

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Γ : ι → Type*} [∀ i, Fintype (Γ i)]
  [∀ i, DecidableEq (Γ i)] (unitOf : ι → Fin m)

/-- Tile data. -/
abbrev TileData (τ : Fin m) : Type _ := ∀ i : {i // unitOf i = τ}, Γ i.1

/-- Site data to tile data. -/
def toTiles (e : ∀ i, Γ i) : ∀ τ, TileData (Γ := Γ) unitOf τ := fun _ i => e i.1

/-- Tile data to site data. -/
def fromTiles (D : ∀ τ, TileData (Γ := Γ) unitOf τ) : ∀ i, Γ i := fun i => D (unitOf i) ⟨i, rfl⟩

/-- Site data and tile data. -/
def tilesEquiv : (∀ i, Γ i) ≃ ∀ τ, TileData (Γ := Γ) unitOf τ where
  toFun := toTiles unitOf
  invFun := fromTiles unitOf
  left_inv e := rfl
  right_inv D := by
    funext τ i
    obtain ⟨i, rfl⟩ := i
    rfl

lemma prod_fromTiles {R : Type*} [CommMonoid R] (D : ∀ τ, TileData (Γ := Γ) unitOf τ)
    (F : ∀ τ, ∀ i : {i // unitOf i = τ}, Γ i.1 → R) :
    ∏ i, F (unitOf i) ⟨i, rfl⟩ (fromTiles unitOf D i) = ∏ τ, ∏ i, F τ i (D τ i) := by
  rw [← Fintype.prod_fiberwise unitOf (fun i => F (unitOf i) ⟨i, rfl⟩ (fromTiles unitOf D i))]
  refine Finset.prod_congr rfl fun τ _ => Finset.prod_congr rfl fun i _ => ?_
  obtain ⟨i, rfl⟩ := i
  rfl

lemma prod_ite_eq_fun {α : Type*} [Fintype α] {β : α → Type*} [∀ a, DecidableEq (β a)]
    (x y : ∀ a, β a) :
    (∏ a, (if x a = y a then (1 : ℝ) else 0)) = if x = y then 1 else 0 := by
  by_cases h : x = y
  · subst h; simp
  · rw [ite_eq_right_iff.2 (fun h' => absurd h' h)]
    obtain ⟨a, ha⟩ : ∃ a, x a ≠ y a := by
      by_contra h'; push Not at h'; exact h (funext h')
    exact Finset.prod_eq_zero (Finset.mem_univ a) (by simp [ha])

/-- **The coin coupling, site form** (P1.tex ll. 2620–2622). Uniform data on sites, tiles
`unitOf`, per-site switch and reset laws `swS, rsS` whose tile products are dominated by
`η⁻¹ ×` the uniform tile law. If the average of `G` under the switch law on the tiles of `S`, with
all other data fixed to `d`, is at most `Ψ S` whenever the reset law charges `d` on every unmarked
tile directly below a marked tile, then `‖𝔼 G‖ ≤ 𝔼_S Ψ(S)` for the product mask of retention
`η²`. Rigor: proved in Lean (standard axioms). -/
theorem chain_coupling_sites {η : ℝ} (h0 : 0 < η) (h1 : η < 1) (swS rsS : ∀ i, Γ i → ℝ)
    (hsw0 : ∀ i γ, 0 ≤ swS i γ) (hsw1 : ∀ i, ∑ γ, swS i γ = 1)
    (hrs0 : ∀ i γ, 0 ≤ rsS i γ) (hrs1 : ∀ i, ∑ γ, rsS i γ = 1)
    (hdom : ∀ τ (ω : TileData (Γ := Γ) unitOf τ),
      η * ((∏ i, swS i.1 (ω i)) + ∏ i, rsS i.1 (ω i)) ≤ ∏ i : {i // unitOf i = τ},
        (1 / (Fintype.card (Γ i.1) : ℝ)))
    (G : (∀ i, Γ i) → ℂ) (Ψ : Finset (Fin m) → ℝ)
    (hG : ∀ (S : Finset (Fin m)) (d : ∀ i, Γ i),
      (∀ i, ∀ h : (unitOf i).val + 1 < m, unitOf i ∉ S → (⟨(unitOf i).val + 1, h⟩ : Fin m) ∈ S →
        rsS i (d i) ≠ 0) →
      ‖∑ e : ∀ i, Γ i, (∏ i, (if unitOf i ∈ S then swS i (e i) else
        if e i = d i then 1 else 0) : ℝ) * G e‖ ≤ Ψ S) :
    ‖∑ e : ∀ i, Γ i, (∏ i, (1 / (Fintype.card (Γ i) : ℝ))) * G e‖ ≤
      Ep (fun _ => η ^ 2) univ Ψ := by
  classical
  set E := tilesEquiv (Γ := Γ) unitOf
  set μ : ∀ τ, TileData (Γ := Γ) unitOf τ → ℝ :=
    fun τ _ => ∏ i : {i // unitOf i = τ}, (1 / (Fintype.card (Γ i.1) : ℝ))
  set sw : ∀ τ, TileData (Γ := Γ) unitOf τ → ℝ := fun τ ω => ∏ i, swS i.1 (ω i)
  set rs : ∀ τ, TileData (Γ := Γ) unitOf τ → ℝ := fun τ ω => ∏ i, rsS i.1 (ω i)
  have hprod1 : ∀ (τ : Fin m) (f : ∀ i : {i // unitOf i = τ}, Γ i.1 → ℝ),
      (∀ i, ∑ γ, f i γ = 1) → ∑ ω : TileData (Γ := Γ) unitOf τ, ∏ i, f i (ω i) = 1 := by
    intro τ f hf
    rw [← Fintype.prod_sum]
    exact Finset.prod_eq_one fun i _ => hf i
  have hμ1 : ∀ τ, ∑ ω, μ τ ω = 1 := by
    intro τ
    refine hprod1 τ (fun i _ => 1 / (Fintype.card (Γ i.1) : ℝ)) fun i => ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have : (0 : ℝ) < Fintype.card (Γ i.1) := by
      have : Nonempty (Γ i.1) := by
        obtain ⟨γ, -⟩ := Finset.nonempty_of_sum_ne_zero (s := univ) (f := swS i.1)
          (by rw [hsw1]; exact one_ne_zero)
        exact ⟨γ⟩
      exact_mod_cast Fintype.card_pos
    field_simp
  have hL : ∑ e : ∀ i, Γ i, (∏ i, (1 / (Fintype.card (Γ i) : ℝ))) * G e =
      ∑ D : ∀ τ, TileData (Γ := Γ) unitOf τ, (∏ τ, μ τ (D τ) : ℝ) * G (E.symm D) := by
    rw [← E.sum_comp]
    refine Finset.sum_congr rfl fun e _ => ?_
    congr 2
    rw [← Fintype.prod_fiberwise unitOf (fun i => 1 / (Fintype.card (Γ i) : ℝ))]
  rw [hL]
  refine chain_coupling h0 h1 μ sw rs hμ1 (fun τ ω => Finset.prod_nonneg fun i _ => hsw0 _ _)
    (fun τ => hprod1 τ _ fun i => hsw1 _) (fun τ ω => Finset.prod_nonneg fun i _ => hrs0 _ _)
    (fun τ => hprod1 τ _ fun i => hrs1 _) hdom (fun D => G (E.symm D)) Ψ ?_
  intro S ν hν0 hν1 hνS hνR
  -- pointwise reduction
  set P : (∀ τ, TileData (Γ := Γ) unitOf τ) → (∀ τ, TileData (Γ := Γ) unitOf τ) → ℝ :=
    fun D D' => ∏ τ, (if τ ∈ S then sw τ (D' τ) else if D' τ = D τ then 1 else 0)
  have hw : ∀ D', ∑ D, (∏ τ, ν τ (D τ)) * P D D' = ∏ τ, ν τ (D' τ) := by
    intro D'
    simp only [P]
    rw [show (∑ D : ∀ τ, TileData (Γ := Γ) unitOf τ, (∏ τ, ν τ (D τ)) *
        ∏ τ, (if τ ∈ S then sw τ (D' τ) else if D' τ = D τ then 1 else 0)) =
        ∑ D : ∀ τ, TileData (Γ := Γ) unitOf τ, ∏ τ, (ν τ (D τ) *
          (if τ ∈ S then sw τ (D' τ) else if D' τ = D τ then 1 else 0)) by
      refine Finset.sum_congr rfl fun D _ => ?_
      rw [Finset.prod_mul_distrib]]
    rw [← Fintype.prod_sum (fun τ (ω : TileData (Γ := Γ) unitOf τ) => ν τ ω *
      (if τ ∈ S then sw τ (D' τ) else if D' τ = ω then 1 else 0))]
    refine Finset.prod_congr rfl fun τ _ => ?_
    by_cases hτ : τ ∈ S
    · simp only [hτ, ↓reduceIte]
      rw [← Finset.sum_mul, hν1 τ, one_mul, hνS τ hτ]
    · simp only [hτ, ↓reduceIte, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq]
      simp
  set X : (∀ τ, TileData (Γ := Γ) unitOf τ) → ℂ :=
    fun D => ∑ D', (P D D' : ℂ) * G (E.symm D')
  have hX : ∑ D, (∏ τ, ν τ (D τ) : ℝ) * G (E.symm D) = ∑ D, (∏ τ, ν τ (D τ) : ℝ) * X D := by
    simp only [X, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun D' _ => ?_
    rw [← hw D']
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun D _ => ?_
    ring
  have hXsite : ∀ D, X D = ∑ e : ∀ i, Γ i, (∏ i, (if unitOf i ∈ S then swS i (e i) else
      if e i = E.symm D i then 1 else 0) : ℝ) * G e := by
    intro D
    simp only [X]
    rw [← E.sum_comp]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Equiv.symm_apply_apply]
    congr 2
    simp only [P]
    have h1 := prod_fromTiles unitOf (E e) (fun τ i γ =>
      (if τ ∈ S then swS i.1 γ else if γ = D τ i then (1 : ℝ) else 0))
    have h2 : fromTiles unitOf (E e) = e := rfl
    rw [h2] at h1
    have h3 : ∀ i, E.symm D i = D (unitOf i) ⟨i, rfl⟩ := fun i => rfl
    simp only [h3]
    rw [h1]
    refine Finset.prod_congr rfl fun τ _ => ?_
    by_cases hτ : τ ∈ S
    · simp [hτ, sw]
    · simp only [hτ, ↓reduceIte]
      rw [prod_ite_eq_fun]
  rw [hX]
  refine (norm_sum_le _ _).trans ?_
  have hΨ : ∀ D, ‖((∏ τ, ν τ (D τ) : ℝ) : ℂ) * X D‖ ≤ (∏ τ, ν τ (D τ)) * Ψ S := by
    intro D
    have hw0 : 0 ≤ ∏ τ, ν τ (D τ) := Finset.prod_nonneg fun τ _ => hν0 τ _
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hw0]
    by_cases hz : ∏ τ, ν τ (D τ) = 0
    · rw [hz]; simp
    refine mul_le_mul_of_nonneg_left ?_ hw0
    rw [hXsite D]
    apply hG
    intro i h hi hi1
    have hντ := hνR (unitOf i) h hi hi1
    have hne : ν (unitOf i) (D (unitOf i)) ≠ 0 := fun h0' =>
      hz (Finset.prod_eq_zero (Finset.mem_univ _) h0')
    rw [hντ] at hne
    intro h0'
    apply hne
    exact Finset.prod_eq_zero (Finset.mem_univ (⟨i, rfl⟩ : {i' // unitOf i' = unitOf i})) h0'
  calc _ ≤ ∑ D, (∏ τ, ν τ (D τ)) * Ψ S := Finset.sum_le_sum fun D _ => hΨ D
    _ = Ψ S := by
      rw [← Finset.sum_mul, ← Fintype.prod_sum, Finset.prod_eq_one (fun τ _ => hν1 τ), one_mul]

end Sites

end DigitSums.H1.TypeI
