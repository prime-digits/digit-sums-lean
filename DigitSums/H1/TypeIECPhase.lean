import Mathlib
import DigitSums.H1.TypeIBoxCube
import DigitSums.H1.TypeIRestriction

/-!
# Phase algebra for the marked cube in the proof of `lem:EC`

Final text `/tmp/final/P1.tex`, ll. 2623–2625 (proof of `lem:EC`): "modulo degree below `j`
translations drop out and twice any degree-`≤ j` phase vanishes. For each word, intermediate counts
`0 < k < H` have even multiplicity `binom(H, k)`, while `k = 0` and `k = H` respectively zero and
retain the special bits".

Main results (proved, standard axioms):
* `DegLT.sq_of_two`: on a group of exponent two, the square of a phase of degree `≤ j` (`j ≥ 1`)
  has degree `< j` ("twice any degree-`≤ j` phase vanishes");
* `mul_mder_eq`: a translate is the phase times a lower-degree factor;
* `cube_group`: grouping the alternating cube product over `ω ∈ {0,1}^{u × H}` by the counts
  `k_b(ω)` of second endpoints per word: up to a phase of degree `< j`, only the `2^u` vertices
  with every `k_b ∈ {0, H}` survive, with the alternating sign of the `u`-fold difference.
-/

open Finset
open scoped BigOperators ComplexConjugate

noncomputable section

set_option linter.unusedSectionVars false

namespace DigitSums.H1.TypeI

section Square

variable {Y : Type} [AddCommGroup Y]

/-- **Twice a degree-`≤ j` phase vanishes modulo lower degree.** On a group of exponent two
(`h + h = 0`), if `p` has degree `< k + 1` with `k ≥ 1` then `p²` has degree `< k`.
Rigor: proved in Lean (standard axioms). -/
lemma DegLT.sq_of_two (h2 : ∀ h : Y, h + h = 0) {k : ℕ} (hk : 1 ≤ k) {p : Y → ℂ}
    (hp : DegLT (k + 1) p) : DegLT k (p * p) := by
  refine ⟨fun x => by simp [hp.1 x], fun hs x => ?_⟩
  rw [mderIter_mul]
  set g := mderIter k hs p
  -- `g` is invariant under translation
  have hinv : ∀ h x, g (x + h) = g x := by
    intro h x
    have h1 := (hp.mder h).2 hs x
    rw [mderIter_mder] at h1
    have hg : ‖g x‖ = 1 := norm_mderIter k hs hp.1 x
    simp only [TypeI.mder] at h1
    have : g (x + h) * conj (g x) * g x = g x := by rw [h1, one_mul]
    rwa [mul_assoc, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hg,
      one_pow, Complex.ofReal_one, mul_one] at this
  -- `g` is a first difference
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  set f := mderIter k' (Fin.tail hs) p
  have hgf : g = TypeI.mder (hs 0) f := by
    simp only [g, mderIter, f]
    rw [mderIter_mder]
  have hf : ∀ x, ‖f x‖ = 1 := norm_mderIter k' _ hp.1
  have key : g x * g (x + hs 0) = 1 := by
    rw [hgf]
    simp only [TypeI.mder]
    rw [show x + hs 0 + hs 0 = x by rw [add_assoc, h2, add_zero]]
    have e1 : f (x + hs 0) * conj (f x) * (f x * conj (f (x + hs 0))) =
        (f x * conj (f x)) * (f (x + hs 0) * conj (f (x + hs 0))) := by ring
    rw [e1, Complex.mul_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_norm_sq, hf, hf]
    simp
  rw [hinv] at key
  simpa using key

/-- `p (x + c) = p x · ∂_c p (x)` for unimodular `p`. -/
lemma mul_mder_eq {p : Y → ℂ} (hp : ∀ x, ‖p x‖ = 1) (c x : Y) :
    p (x + c) = p x * mder c p x := by
  simp only [mder]
  rw [mul_comm (p (x + c)), ← mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, hp]
  simp

lemma DegLT.pow {k : ℕ} {p : Y → ℂ} (hp : DegLT k p) (m : ℕ) : DegLT k (fun x => p x ^ m) := by
  induction m with
  | zero => simpa using degLT_one (G := Y) k
  | succ m ih =>
    have : (fun x => p x ^ (m + 1)) = (fun x => p x ^ m) * p := by
      funext x; simp [pow_succ]
    rw [this]; exact ih.mul hp

lemma DegLT.cjPow {k : ℕ} {p : Y → ℂ} (hp : DegLT k p) (s : ℕ) :
    DegLT k (fun x => cjPow s (p x)) := by
  unfold TypeI.cjPow
  by_cases hs : Even s
  · simpa [hs] using hp
  · simpa [hs] using hp.conj

end Square

/-! ## Grouping the cube by the counts per word -/

section Group

variable {u H : ℕ}

/-- The number of second endpoints taken in word `b` at the vertex `ω`. -/
def kvec (ω : (Σ _b : Fin u, Fin H) → Bool) (b : Fin u) : ℕ :=
  (univ.filter fun ℓ : Fin H => ω ⟨b, ℓ⟩ = true).card

lemma kvec_le (ω : (Σ _b : Fin u, Fin H) → Bool) (b : Fin u) : kvec ω b ≤ H := by
  unfold kvec
  exact (Finset.card_filter_le _ _).trans (by simp)

lemma bwt_eq_sum_kvec (ω : (Σ _b : Fin u, Fin H) → Bool) : bwt ω = ∑ b, kvec ω b := by
  unfold bwt kvec
  rw [← Finset.card_sigma]
  apply Finset.card_bij (fun d _ => d)
  · intro d hd
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
    simp [Finset.mem_sigma, hd]
  · intro a _ b _ h; exact h
  · intro d hd
    obtain ⟨b, ℓ⟩ := d
    simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hd
    exact ⟨⟨b, ℓ⟩, by simp [hd], rfl⟩

/-- The number of `v : Fin H → Bool` with `k` entries `true` is `binom(H, k)`. -/
lemma card_bool_fun_count (H k : ℕ) :
    (univ.filter fun v : Fin H → Bool => (univ.filter fun ℓ => v ℓ = true).card = k).card =
      H.choose k := by
  calc _ = (Finset.powersetCard k (univ : Finset (Fin H))).card := by
        refine Finset.card_bij (fun v _ => univ.filter fun ℓ => v ℓ = true) ?_ ?_ ?_
        · intro v hv
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
          simp [Finset.mem_powersetCard, hv]
        · intro v _ w _ h
          funext ℓ
          have := congrArg (fun s : Finset (Fin H) => ℓ ∈ s) h
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, eq_iff_iff] at this
          cases hv : v ℓ <;> cases hw : w ℓ <;> simp_all
        · intro s hs
          rw [Finset.mem_powersetCard] at hs
          refine ⟨fun ℓ => decide (ℓ ∈ s), ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
            rw [Finset.filter_mem_eq_inter, Finset.univ_inter, hs.2]
          · ext ℓ; simp
    _ = H.choose k := by rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- The number of vertices with counts `κ` is `∏_b binom(H, κ_b)`. -/
lemma card_kvec_fiber (κ : Fin u → ℕ) :
    (univ.filter fun ω : (Σ _b : Fin u, Fin H) → Bool => kvec ω = κ).card =
      ∏ b, H.choose (κ b) := by
  classical
  set e := Equiv.piCurry (fun (_ : Fin u) (_ : Fin H) => Bool)
  have h1 : (univ.filter fun ω : (Σ _b : Fin u, Fin H) → Bool => kvec ω = κ).card =
      (univ.filter fun v : Fin u → Fin H → Bool =>
        ∀ b, (univ.filter fun ℓ => v b ℓ = true).card = κ b).card := by
    refine Finset.card_bij (fun ω _ => e ω) ?_ ?_ ?_
    · intro ω hω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
      intro b; rw [← hω]; rfl
    · intro a _ b _ h; exact e.injective h
    · intro v hv
      refine ⟨e.symm v, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      funext b; rw [← hv b]; unfold kvec; congr 1
  rw [h1]
  have h2 : (univ.filter fun v : Fin u → Fin H → Bool =>
      ∀ b, (univ.filter fun ℓ => v b ℓ = true).card = κ b) =
      Fintype.piFinset fun b => univ.filter fun w : Fin H → Bool =>
        (univ.filter fun ℓ => w ℓ = true).card = κ b := by
    ext v; simp
  rw [h2, Fintype.card_piFinset]
  exact Finset.prod_congr rfl fun b _ => card_bool_fun_count H (κ b)

lemma even_card_kvec_fiber {g : ℕ} (hH : H = 2 ^ g) (κ : Fin u → ℕ) (b : Fin u)
    (hb1 : κ b ≠ 0) (hb2 : κ b ≠ H) :
    Even (univ.filter fun ω : (Σ _b : Fin u, Fin H) → Bool => kvec ω = κ).card := by
  rw [card_kvec_fiber, even_iff_two_dvd]
  refine dvd_trans ?_ (Finset.dvd_prod_of_mem (fun b => H.choose (κ b)) (Finset.mem_univ b))
  rw [hH]
  exact Nat.prime_two.dvd_choose_pow hb1 (hH ▸ hb2)

lemma card_kvec_fiber_binary (κ : Fin u → ℕ) (hκ : ∀ b, κ b = 0 ∨ κ b = H) :
    (univ.filter fun ω : (Σ _b : Fin u, Fin H) → Bool => kvec ω = κ).card = 1 := by
  rw [card_kvec_fiber]
  refine Finset.prod_eq_one fun b _ => ?_
  rcases hκ b with h | h <;> rw [h] <;> simp

/-- The binary count vector of a set of words. -/
def binVec (H : ℕ) (E : Finset (Fin u)) : Fin u → ℕ := fun b => if b ∈ E then H else 0

lemma unimod_eq_cjPow_mul (z : ℂ) (hz : ‖z‖ = 1) (s : ℕ) :
    z = cjPow s z * (if Even s then 1 else z * z) := by
  unfold TypeI.cjPow
  by_cases hs : Even s
  · simp [hs]
  · simp only [hs, ↓reduceIte]
    rw [show conj z * (z * z) = (z * conj z) * z by ring, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, hz]
    simp

/-- **Grouping the cube by counts** (P1.tex ll. 2624–2625). Let `H = 2^g` with `g ≥ 1`, and let
`Φ κ` (for count vectors `κ`) be unimodular phases on an abelian group `Y` whose squares have degree
`< j`. Then the alternating product `∏_ω C^{|ω|} Φ(k(ω))` over `ω ∈ {0,1}^{u × H}` equals the
alternating product over the `2^u` binary count vectors `κ = H 1_E`, times a phase of degree
`< j`. Rigor: proved in Lean (standard axioms). -/
theorem cube_group {Y : Type} [AddCommGroup Y] {g : ℕ} (hg : 1 ≤ g) (hH : H = 2 ^ g) {j : ℕ}
    (Φ : (Fin u → ℕ) → Y → ℂ) (hΦ1 : ∀ κ y, ‖Φ κ y‖ = 1)
    (hΦ2 : ∀ κ, DegLT j (fun y => Φ κ y * Φ κ y)) :
    ∃ Λ : Y → ℂ, DegLT j Λ ∧ ∀ y,
      ∏ ω : (Σ _b : Fin u, Fin H) → Bool, cjPow (bwt ω) (Φ (kvec ω) y) =
        (∏ E : Finset (Fin u), cjPow E.card (Φ (binVec H E) y)) * Λ y := by
  classical
  have hHeven : Even H := by
    rw [hH]; exact (Nat.even_pow' (by omega)).2 even_two
  set t : Finset (Fin u → ℕ) := Fintype.piFinset fun _ => Finset.range (H + 1)
  set N : (Fin u → ℕ) → ℕ := fun κ =>
    (univ.filter fun ω : (Σ _b : Fin u, Fin H) → Bool => kvec ω = κ).card
  set binary : (Fin u → ℕ) → Prop := fun κ => ∀ b, κ b = 0 ∨ κ b = H
  -- the correction factor of each count vector
  set lam : (Fin u → ℕ) → Y → ℂ := fun κ y =>
    if binary κ then (if Even (∑ b, κ b / H) then 1 else Φ κ y * Φ κ y)
    else cjPow (∑ b, κ b) (Φ κ y * Φ κ y) ^ (N κ / 2)
  have hlam : ∀ κ, DegLT j (lam κ) := by
    intro κ
    by_cases hb : binary κ
    · by_cases he : Even (∑ b, κ b / H)
      · have : lam κ = fun _ => 1 := by funext y; simp [lam, hb, he]
        rw [this]; exact degLT_one j
      · have : lam κ = fun y => Φ κ y * Φ κ y := by funext y; simp [lam, hb, he]
        rw [this]; exact hΦ2 κ
    · have : lam κ = fun y => cjPow (∑ b, κ b) (Φ κ y * Φ κ y) ^ (N κ / 2) := by
        funext y; simp [lam, hb]
      rw [this]
      exact ((hΦ2 κ).cjPow _).pow _
  refine ⟨fun y => ∏ κ ∈ t, lam κ y, degLT_prod t lam fun κ _ => hlam κ, fun y => ?_⟩
  -- fiberwise product
  have hmaps : ∀ ω ∈ (univ : Finset ((Σ _b : Fin u, Fin H) → Bool)), kvec ω ∈ t := by
    intro ω _
    simp only [t, Fintype.mem_piFinset, Finset.mem_range]
    exact fun b => Nat.lt_succ_of_le (kvec_le ω b)
  rw [← Finset.prod_fiberwise_of_maps_to hmaps]
  have hfib : ∀ κ ∈ t, ∏ ω ∈ univ.filter (fun ω : (Σ _b : Fin u, Fin H) → Bool => kvec ω = κ),
      cjPow (bwt ω) (Φ (kvec ω) y) = cjPow (∑ b, κ b) (Φ κ y) ^ N κ := by
    intro κ _
    rw [Finset.prod_congr rfl (g := fun _ => cjPow (∑ b, κ b) (Φ κ y))]
    · rw [Finset.prod_const]
    · intro ω hω
      have hk : kvec ω = κ := (Finset.mem_filter.1 hω).2
      rw [bwt_eq_sum_kvec, hk]
  rw [Finset.prod_congr rfl hfib]
  -- split binary and non-binary count vectors
  rw [← Finset.prod_filter_mul_prod_filter_not t binary]
  have hbin : t.filter binary = (univ : Finset (Finset (Fin u))).image (binVec H) := by
    ext κ
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, t,
      Fintype.mem_piFinset, Finset.mem_range]
    constructor
    · rintro ⟨-, hb⟩
      refine ⟨univ.filter fun b => κ b = H, ?_⟩
      funext b
      simp only [binVec, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hb b with h | h
      · rw [h]; split_ifs with h' <;> omega
      · simp [h]
    · rintro ⟨E, rfl⟩
      refine ⟨fun b => ?_, fun b => ?_⟩
      · simp only [binVec]; split_ifs <;> omega
      · simp only [binVec]; split_ifs <;> simp
  have hinj : Set.InjOn (binVec (u := u) H) (univ : Finset (Finset (Fin u))) := by
    intro E _ E' _ h
    ext b
    have := congrFun h b
    simp only [binVec] at this
    have hH0 : H ≠ 0 := by rw [hH]; positivity
    by_cases h1 : b ∈ E <;> by_cases h2 : b ∈ E' <;> simp_all
  have hsumE : ∀ E : Finset (Fin u), ∑ b, binVec H E b = H * E.card := by
    intro E
    simp only [binVec]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul, mul_comm]
  have hdivE : ∀ E : Finset (Fin u), ∑ b, binVec H E b / H = E.card := by
    intro E
    have hH0 : 0 < H := by rw [hH]; positivity
    have : ∑ b, binVec H E b / H = ∑ b, (if b ∈ E then 1 else 0) := by
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [binVec]; split_ifs <;> simp [Nat.div_self hH0]
    rw [this, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, Nat.cast_id]
  rw [hbin, Finset.prod_image hinj]
  -- the binary part
  have hb_part : ∀ E : Finset (Fin u),
      cjPow (∑ b, binVec H E b) (Φ (binVec H E) y) ^ N (binVec H E) =
        cjPow E.card (Φ (binVec H E) y) * lam (binVec H E) y := by
    intro E
    have hbinE : binary (binVec H E) := fun b => by
      simp only [binVec]; split_ifs <;> simp
    have hN : N (binVec H E) = 1 := card_kvec_fiber_binary _ hbinE
    rw [hN, pow_one, hsumE]
    have hev : Even (H * E.card) := hHeven.mul_right _
    simp only [TypeI.cjPow, hev, ↓reduceIte, lam, hbinE, hdivE]
    exact unimod_eq_cjPow_mul _ (hΦ1 _ _) E.card
  rw [Finset.prod_congr rfl fun E _ => hb_part E, Finset.prod_mul_distrib]
  -- the non-binary part
  have hnb : ∀ κ ∈ t.filter (fun κ => ¬ binary κ),
      cjPow (∑ b, κ b) (Φ κ y) ^ N κ = lam κ y := by
    intro κ hκ
    have hnb' : ¬ binary κ := (Finset.mem_filter.1 hκ).2
    obtain ⟨b, hb⟩ : ∃ b, ¬ (κ b = 0 ∨ κ b = H) := by
      by_contra h; push Not at h; exact hnb' fun b => h b
    push Not at hb
    have hev : Even (N κ) := even_card_kvec_fiber hH κ b hb.1 hb.2
    obtain ⟨m, hm⟩ := hev
    simp only [lam, hnb', ↓reduceIte]
    rw [hm, ← two_mul, Nat.mul_div_cancel_left _ (by norm_num), pow_mul, cjPow_mul, sq]
  rw [Finset.prod_congr rfl hnb]
  -- regroup the correction factors
  beta_reduce
  rw [← Finset.prod_filter_mul_prod_filter_not t binary, hbin, Finset.prod_image hinj]
  ring

end Group

end DigitSums.H1.TypeI
