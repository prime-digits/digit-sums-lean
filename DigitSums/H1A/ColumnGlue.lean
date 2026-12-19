import Mathlib
import DigitSums.H1A.ColumnTwoSlope

/-!
# Column glue (`ColumnGlue`): from an arithmetic progression to the operand machinery

Paper 1 v4.3 `prop:sampler`, proof, ll. 413–415 (steps G1–G4 of the column bound).

* G1 `blockWord_eq_of_mod`: block words see only the residue mod `2^n` (`hi ≤ n`).
* G2 `blockWord_add_sum`: block word of `c + ∑ z_i` with the carry quotient.
* G3 `SepExp`: finite expansions into products of one-operand phases, closed under products;
  interval indicators of operand sums are separable with mass `2 + log Q`.
* `phased_piece_bound`: the column bound with arbitrary one-operand phases attached.
-/

namespace ColumnCS

open Finset DigitSums.H1A.Spec DigitSums.H1A.InternalSpecs D40dSampler
open scoped BigOperators ComplexConjugate

noncomputable section

/-! ## G1: block words modulo `2^n` -/

lemma blockWord_eq_of_mod {b : ℕ} (lo hi : Fin b → ℕ) (j : Fin b) {n m m' : ℕ}
    (hn : hi j ≤ n) (h : m % 2 ^ n = m' % 2 ^ n) :
    blockWord lo hi j m = blockWord lo hi j m' := by
  unfold blockWord
  by_cases hlh : lo j ≤ hi j
  · have e : ∀ x, x / 2 ^ lo j % 2 ^ (hi j - lo j) = x % 2 ^ hi j / 2 ^ lo j := by
      intro x
      rw [show 2 ^ hi j = 2 ^ lo j * 2 ^ (hi j - lo j) by rw [← pow_add]; congr 1; omega,
        Nat.mod_mul_right_div_self]
    rw [e, e]
    have hd : 2 ^ hi j ∣ 2 ^ n := pow_dvd_pow 2 hn
    rw [← Nat.mod_mod_of_dvd m hd, h, Nat.mod_mod_of_dvd m' hd]
  · have : hi j - lo j = 0 := by omega
    have hs : Subsingleton (ZMod (2 ^ (hi j - lo j))) := by
      rw [this, pow_zero]; infer_instance
    exact Subsingleton.elim _ _

/-! ## G2: block word of a sum with an offset -/

lemma blockWord_add_sum {b : ℕ} (lo hi : Fin b → ℕ) (j : Fin b) {ι : Type*} (s : Finset ι)
    (c : ℕ) (z : ι → ℕ) :
    blockWord lo hi j (c + ∑ i ∈ s, z i) =
      blockWord lo hi j c + ∑ i ∈ s, blockWord lo hi j (z i) +
        (((c % 2 ^ lo j + ∑ i ∈ s, z i % 2 ^ lo j) / 2 ^ lo j : ℕ) :
          ZMod (2 ^ (hi j - lo j))) := by
  classical
  have h := blockWord_sum lo hi j (insertNone s) (fun o => o.elim c z)
  simp only [sum_insertNone, Option.elim] at h
  rw [h]

/-! ## G3: separable expansions -/

/-- `Φ` agrees on `D` with a finite combination, of coefficient mass `≤ m`, of products of
one-operand phases bounded by one. -/
def SepExp {K : ℕ} (D : Finset (Fin K → ℕ)) (Φ : (Fin K → ℕ) → ℂ) (m : ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (coef : ι → ℂ) (φ : ι → Fin K → ℕ → ℂ),
    (∑ x, ‖coef x‖ ≤ m) ∧ (∀ x i t, ‖φ x i t‖ ≤ 1) ∧
      ∀ ω ∈ D, Φ ω = ∑ x, coef x * ∏ i, φ x i (ω i)

lemma SepExp.nonneg {K : ℕ} {D : Finset (Fin K → ℕ)} {Φ : (Fin K → ℕ) → ℂ} {m : ℝ}
    (h : SepExp D Φ m) : 0 ≤ m := by
  obtain ⟨ι, _, coef, φ, hm, -, -⟩ := h
  exact le_trans (sum_nonneg fun _ _ => norm_nonneg _) hm

lemma SepExp.mono {K : ℕ} {D : Finset (Fin K → ℕ)} {Φ : (Fin K → ℕ) → ℂ} {m m' : ℝ}
    (h : SepExp D Φ m) (hm : m ≤ m') : SepExp D Φ m' := by
  obtain ⟨ι, hι, coef, φ, h1, h2, h3⟩ := h
  exact ⟨ι, hι, coef, φ, h1.trans hm, h2, h3⟩

lemma SepExp.one {K : ℕ} (D : Finset (Fin K → ℕ)) : SepExp D (fun _ => 1) 1 := by
  refine ⟨Unit, inferInstance, fun _ => 1, fun _ _ _ => 1, by simp, by simp, ?_⟩
  intro ω _; simp

lemma SepExp.mul {K : ℕ} {D : Finset (Fin K → ℕ)} {Φ₁ Φ₂ : (Fin K → ℕ) → ℂ} {m₁ m₂ : ℝ}
    (h₁ : SepExp D Φ₁ m₁) (h₂ : SepExp D Φ₂ m₂) :
    SepExp D (fun ω => Φ₁ ω * Φ₂ ω) (m₁ * m₂) := by
  obtain ⟨ι₁, hι₁, c₁, φ₁, hm₁, hb₁, he₁⟩ := h₁
  obtain ⟨ι₂, hι₂, c₂, φ₂, hm₂, hb₂, he₂⟩ := h₂
  refine ⟨ι₁ × ι₂, inferInstance, fun x => c₁ x.1 * c₂ x.2,
    fun x i t => φ₁ x.1 i t * φ₂ x.2 i t, ?_, ?_, ?_⟩
  · rw [Fintype.sum_prod_type]
    simp_rw [norm_mul, ← mul_sum, ← sum_mul]
    exact mul_le_mul hm₁ hm₂ (sum_nonneg fun _ _ => norm_nonneg _)
      (le_trans (sum_nonneg fun _ _ => norm_nonneg _) hm₁)
  · intro x i t
    rw [norm_mul]
    exact le_trans (mul_le_mul (hb₁ _ _ _) (hb₂ _ _ _) (norm_nonneg _) zero_le_one) (by norm_num)
  · intro ω hω
    show Φ₁ ω * Φ₂ ω = _
    rw [he₁ ω hω, he₂ ω hω, Fintype.sum_mul_sum, Fintype.sum_prod_type]
    refine sum_congr rfl fun x₁ _ => sum_congr rfl fun x₂ _ => ?_
    rw [prod_mul_distrib]; ring

lemma SepExp.prod {K : ℕ} {D : Finset (Fin K → ℕ)} {α : Type*} (s : Finset α)
    (Φ : α → (Fin K → ℕ) → ℂ) (m : α → ℝ) (h : ∀ a ∈ s, SepExp D (Φ a) (m a)) :
    SepExp D (fun ω => ∏ a ∈ s, Φ a ω) (∏ a ∈ s, m a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using SepExp.one D
  | insert a s ha ih =>
    have h1 := h a (mem_insert_self a s)
    have h2 := ih (fun a' ha' => h a' (mem_insert_of_mem ha'))
    have := SepExp.mul h1 h2
    simp only [prod_insert ha]
    exact this

/-- An interval indicator of an operand sum is separable with mass `2 + log Q`. -/
lemma SepExp.indicator {K : ℕ} (D : Finset (Fin K → ℕ)) {Q : ℕ} (hQ : 0 < Q) {a b' : ℕ}
    (hab : a ≤ b') (c : ℕ) (y : Fin K → ℕ → ℕ)
    (hx : ∀ ω ∈ D, c + ∑ i, y i (ω i) < Q) :
    SepExp D (fun ω => ColumnCS.ind a b' (c + ∑ i, y i (ω i))) (2 + Real.log Q) := by
  refine ⟨Fin Q, inferInstance, fun h => dftNat Q (ColumnCS.ind a b') h * eC ((c : ℝ) * h / Q),
    fun h i t => eC ((y i t : ℝ) * h / Q), ?_, ?_, ?_⟩
  · simp_rw [norm_mul, eC_norm, mul_one]
    rw [Fin.sum_univ_eq_sum_range (fun h => ‖dftNat Q (ColumnCS.ind a b') h‖)]
    exact interval_dft_mass hQ hab
  · intro x i t; rw [eC_norm]
  · intro ω hω
    show ColumnCS.ind a b' (c + ∑ i, y i (ω i)) = _
    rw [interval_indicator_separates hQ univ c (fun i => y i (ω i)) (hx ω hω)]
    rw [← Fin.sum_univ_eq_sum_range (fun h => dftNat Q (ColumnCS.ind a b') h * eC ((c : ℝ) * h / Q) *
      ∏ i, eC (((y i (ω i) : ℕ) : ℝ) * h / Q))]

/-- Using a separable expansion against an arbitrary function. -/
lemma SepExp.bound {K : ℕ} {D : Finset (Fin K → ℕ)} {Φ F : (Fin K → ℕ) → ℂ} {m B : ℝ}
    (h : SepExp D Φ m) (hB0 : 0 ≤ B)
    (hB : ∀ φ : Fin K → ℕ → ℂ, (∀ i t, ‖φ i t‖ ≤ 1) →
      ‖∑ ω ∈ D, (∏ i, φ i (ω i)) * F ω‖ ≤ B) :
    ‖∑ ω ∈ D, Φ ω * F ω‖ ≤ m * B := by
  obtain ⟨ι, hι, coef, φ, hm, hb, he⟩ := h
  have e : ∑ ω ∈ D, Φ ω * F ω = ∑ x, coef x * ∑ ω ∈ D, (∏ i, φ x i (ω i)) * F ω := by
    rw [sum_congr rfl fun ω hω => by rw [he ω hω, sum_mul], sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum]; refine sum_congr rfl fun ω _ => ?_; ring
  rw [e]
  refine le_trans (norm_sum_le _ _) ?_
  calc ∑ x, ‖coef x * ∑ ω ∈ D, (∏ i, φ x i (ω i)) * F ω‖ ≤ ∑ x, ‖coef x‖ * B := by
        refine sum_le_sum fun x _ => ?_
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hB (φ x) (hb x)) (norm_nonneg _)
    _ = (∑ x, ‖coef x‖) * B := by rw [sum_mul]
    _ ≤ m * B := mul_le_mul_of_nonneg_right hm hB0

/-! ## The column bound with phases attached -/

lemma phased_piece_bound {t : ℕ} (mw : Fin t → ℕ) (K smax : ℕ) (hK : 2 ≤ K)
    (asg : Fin K → Fin t) (hcount : ∀ r, 2 ≤ sCount asg r ∧ sCount asg r ≤ smax)
    (Lp : ℕ) (hLp : 0 < Lp) (Z : Fin K → ℕ → ℕ)
    (X : (i : Fin K) → ℕ → ZMod (2 ^ mw (asg i))) (y : (Fin K → ℕ) → Cyc mw)
    (hy : ∀ ω ω' : Fin K → ℕ, (∀ i, Z i (ω i) = Z i (ω' i)) → y ω = y ω')
    (G : Cyc mw → ℂ) (hG : ∀ Y, ‖G Y‖ ≤ 1) (u : ℝ)
    (hu : ∀ s : Fin t → ℕ, (∀ r, 2 ≤ s r ∧ s r ≤ smax) → cartesianBoxNorm mw s G ≤ u)
    (H : Fin K → (Fin K → ℕ) → ℂ) (hH : NuisanceOK Z H) (δ : ℝ)
    (hδ : ∀ i, condTV (range Lp) (Z i) (X i) ≤ δ)
    (φ : Fin K → ℕ → ℂ) (hφ : ∀ i x, ‖φ i x‖ ≤ 1) :
    ‖∑ ω ∈ Fintype.piFinset (fun _ : Fin K => range Lp),
        (∏ i, φ i (ω i)) * (specF mw asg X y G ω * ∏ q, H q ω)‖ ≤
      (Lp : ℝ) ^ K * (u + (2 * (K * δ)) ^ ((1 : ℝ) / (2 : ℝ) ^ K)) := by
  obtain ⟨s, rfl⟩ : ∃ s, K = s + 2 := ⟨K - 2, by omega⟩
  obtain ⟨hOK, hprod⟩ := nuisanceOK_attach_phases Z H hH φ hφ
  have hS : ∀ i : Fin (s + 2), (range Lp).Nonempty := fun _ => nonempty_range_iff.2 hLp.ne'
  have hb := column_piece_bound mw (s + 1) smax asg hcount (fun _ => range Lp) hS Z X y hy G hG u hu
    _ hOK δ hδ
  have hcard : ((Fintype.piFinset (fun _ : Fin (s + 2) => range Lp)).card : ℝ) = (Lp : ℝ) ^ (s + 2) := by
    rw [Fintype.card_piFinset]; simp
  unfold opAvgNorm at hb
  rw [hcard] at hb
  have hLpos : (0 : ℝ) < (Lp : ℝ) ^ (s + 2) := by positivity
  rw [div_le_iff₀ hLpos] at hb
  have e : ∑ ω ∈ Fintype.piFinset (fun _ : Fin (s + 2) => range Lp),
        (∏ i, φ i (ω i)) * (specF mw asg X y G ω * ∏ q, H q ω) =
      ∑ ω ∈ Fintype.piFinset (fun _ : Fin (s + 2) => range Lp),
        specF mw asg X y G ω *
          ∏ q, (H q ω * φ (finRotate (s + 2) q) (ω (finRotate (s + 2) q))) := by
    refine sum_congr rfl fun ω _ => ?_
    rw [hprod ω]; ring
  rw [e]
  push_cast at hb ⊢
  rw [show ((s : ℝ) + 1 + 1) = (s : ℝ) + 2 by ring, mul_comm] at hb
  exact hb

/-! ## G4: wraps, carries and the column progression bound -/

/-- Offset that remains after removing `w` wraps of length `Lp` (modulo `2^n`). -/
def wrapBase (n x c Lp w : ℕ) : ℕ := x + (2 ^ n - (c * w * Lp) % 2 ^ n)

lemma wrap_mod (n x c Lp S : ℕ) :
    (x + c * (S % Lp)) % 2 ^ n = (wrapBase n x c Lp (S / Lp) + c * S) % 2 ^ n := by
  unfold wrapBase
  have h1 := Nat.div_add_mod (c * (S / Lp) * Lp) (2 ^ n)
  have h2 := Nat.mod_lt (c * (S / Lp) * Lp) (show 0 < 2 ^ n by positivity)
  have e1 : c * S = c * (S / Lp) * Lp + c * (S % Lp) := by
    conv_lhs => rw [← Nat.div_add_mod S Lp]
    ring
  generalize c * (S / Lp) * Lp = P at h1 h2 e1
  generalize c * (S % Lp) = R at e1 ⊢
  generalize c * S = CS at e1 ⊢
  generalize P % 2 ^ n = r at h1 h2 ⊢
  generalize 2 ^ n = N at h1 h2 ⊢
  have e2 : N * (P / N + 1) = N * (P / N) + N := by ring
  generalize N * (P / N) = Nq at h1 e2
  have : x + (N - r) + CS = (x + R) + N * (P / N + 1) := by omega
  rw [this, Nat.add_mul_mod_self_left]

/-- The carry argument into a block starting at `p`. -/
def carryArg (n x c Lp p w : ℕ) {K : ℕ} (ω : Fin K → ℕ) : ℕ :=
  wrapBase n x c Lp w % 2 ^ p + ∑ i, (c * ω i) % 2 ^ p

lemma carryArg_lt (n x c Lp p w : ℕ) {K : ℕ} (ω : Fin K → ℕ) :
    carryArg n x c Lp p w ω < (K + 1) * 2 ^ p := by
  unfold carryArg
  have h1 := Nat.mod_lt (wrapBase n x c Lp w) (show 0 < 2 ^ p by positivity)
  have h2 : ∑ i, (c * ω i) % 2 ^ p ≤ ∑ _i : Fin K, 2 ^ p :=
    sum_le_sum fun i _ => (Nat.mod_lt _ (by positivity)).le
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h2
  nlinarith

section Prog

variable {b : ℕ} (lo hi : Fin b → ℕ)

/-- Block word with the wrap removed and a fixed carry `κ`. -/
def fixedWord (n x c Lp : ℕ) (j : Fin b) (w κ : ℕ) {K : ℕ} (ω : Fin K → ℕ) :
    ZMod (2 ^ (hi j - lo j)) :=
  blockWord lo hi j (wrapBase n x c Lp w) + ∑ i, blockWord lo hi j (c * ω i) + (κ : ZMod _)

lemma word_wrap (n : ℕ) (j : Fin b) (hj : hi j ≤ n) (x c Lp : ℕ) {K : ℕ} (ω : Fin K → ℕ) :
    blockWord lo hi j (x + c * ((∑ i, ω i) % Lp)) =
      fixedWord lo hi n x c Lp j ((∑ i, ω i) / Lp)
        (carryArg n x c Lp (lo j) ((∑ i, ω i) / Lp) ω / 2 ^ lo j) ω := by
  rw [blockWord_eq_of_mod lo hi j hj (wrap_mod n x c Lp _), mul_sum, blockWord_add_sum]
  rfl

/-- A table evaluated on fixed-carry words. -/
def tabFixed (T : BlockTable lo hi) (n x c Lp w : ℕ) (κ : Fin b → ℕ) {K : ℕ}
    (ω : Fin K → ℕ) : ℂ :=
  T.val (fun r => fixedWord lo hi n x c Lp (T.idx r) w (κ (T.idx r)) ω)

lemma ind_mul_eq {k P A : ℕ} (hP : 0 < P) :
    ColumnCS.ind (k * P) ((k + 1) * P) A = if k = A / P then 1 else 0 := by
  unfold ColumnCS.ind
  have h1 := (Nat.le_div_iff_mul_le (x := k) (y := A) hP)
  have h2 := (Nat.div_lt_iff_lt_mul (x := A) (y := k + 1) hP)
  by_cases h : k = A / P
  · rw [if_pos h, if_pos]; constructor
    · exact h1.1 h.le
    · exact h2.1 (by omega)
  · rw [if_neg h, if_neg]; rintro ⟨ha, hb⟩
    have := h1.2 ha; have := h2.2 hb; omega

/-- The joint indicator of the wrap `w` and the carry vector `κ`. -/
def wcInd (n : ℕ) (c x : Bool → ℕ) (Lp w : ℕ) {K : ℕ} (κ : Bool → Fin b → ℕ)
    (ω : Fin K → ℕ) : ℂ :=
  ColumnCS.ind (w * Lp) ((w + 1) * Lp) (∑ i, ω i) *
    ∏ σ : Bool, ∏ j, ColumnCS.ind (κ σ j * 2 ^ lo j) ((κ σ j + 1) * 2 ^ lo j)
      (carryArg n (x σ) (c σ) Lp (lo j) w ω)

/-- **Wrap/carry expansion.** -/
lemma wc_expansion (n : ℕ) (c x : Bool → ℕ) (Lp : ℕ) (hLp : 0 < Lp) {K : ℕ}
    (Fw : ℕ → (Bool → Fin b → ℕ) → (Fin K → ℕ) → ℂ) (F : ℕ → ℂ)
    (hF : ∀ ω : Fin K → ℕ, F ((∑ i, ω i) % Lp) =
      Fw ((∑ i, ω i) / Lp)
        (fun σ j => carryArg n (x σ) (c σ) Lp (lo j) ((∑ i, ω i) / Lp) ω / 2 ^ lo j) ω)
    (ω : Fin K → ℕ) (hω : ∑ i, ω i < K * Lp) :
    F ((∑ i, ω i) % Lp) = ∑ w ∈ range K, ∑ κ : Bool → Fin b → Fin (K + 1),
      wcInd lo n c x Lp w (fun σ j => (κ σ j : ℕ)) ω * Fw w (fun σ j => (κ σ j : ℕ)) ω := by
  classical
  set S := ∑ i, ω i with hS
  set w₀ := S / Lp with hw₀
  have hw₀K : w₀ < K := by rw [hw₀, Nat.div_lt_iff_lt_mul hLp]; exact hω
  set car : Bool → Fin b → ℕ := fun σ j => carryArg n (x σ) (c σ) Lp (lo j) w₀ ω / 2 ^ lo j
  have hcar : ∀ σ j, car σ j < K + 1 := by
    intro σ j
    show carryArg n (x σ) (c σ) Lp (lo j) w₀ ω / 2 ^ lo j < K + 1
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    exact carryArg_lt n (x σ) (c σ) Lp (lo j) w₀ ω
  set κ₀ : Bool → Fin b → Fin (K + 1) := fun σ j => ⟨car σ j, hcar σ j⟩
  rw [sum_eq_single w₀]
  · have hind : ∀ κ : Bool → Fin b → Fin (K + 1),
        wcInd lo n c x Lp w₀ (fun σ j => (κ σ j : ℕ)) ω = if κ = κ₀ then 1 else 0 := by
      intro κ
      unfold wcInd
      rw [ind_mul_eq hLp, if_pos rfl, one_mul]
      split_ifs with h
      · refine prod_eq_one fun σ _ => prod_eq_one fun j _ => ?_
        rw [ind_mul_eq (by positivity), if_pos]
        rw [h]
      · obtain ⟨σ, j, hne⟩ : ∃ σ j, κ σ j ≠ κ₀ σ j := by
          by_contra hc; push Not at hc; exact h (funext fun σ => funext fun j => hc σ j)
        refine prod_eq_zero (mem_univ σ) (prod_eq_zero (mem_univ j) ?_)
        rw [ind_mul_eq (by positivity), if_neg]
        intro h'; exact hne (Fin.ext h')
    simp_rw [hind, ite_mul, one_mul, zero_mul]
    rw [Fintype.sum_ite_eq']
    rw [hF ω]
  · intro w _ hw
    unfold wcInd
    rw [ind_mul_eq hLp, if_neg (Ne.symm hw ∘ Eq.symm)]
    simp
  · intro h; exact absurd (mem_range.2 hw₀K) h

end Prog

section Prog2

variable {b : ℕ} (lo hi : Fin b → ℕ)

lemma SepExp.congr {K : ℕ} {D : Finset (Fin K → ℕ)} {Φ Φ' : (Fin K → ℕ) → ℂ} {m : ℝ}
    (h : SepExp D Φ m) (he : ∀ ω ∈ D, Φ ω = Φ' ω) : SepExp D Φ' m := by
  obtain ⟨ι, hι, coef, φ, h1, h2, h3⟩ := h
  exact ⟨ι, hι, coef, φ, h1, h2, fun ω hω => (he ω hω).symm.trans (h3 ω hω)⟩

lemma sum_pi_mod (L K : ℕ) (hK : 1 ≤ K) (f : ℕ → ℂ) :
    ∑ t ∈ Fintype.piFinset (fun _ : Fin K => range L), f ((∑ i, t i) % L) =
      (L : ℂ) ^ (K - 1) * ∑ t ∈ range L, f t := by
  obtain ⟨s, rfl⟩ : ∃ s, K = s + 1 := ⟨K - 1, by omega⟩
  rw [sum_piFinset_range_mod L f s, nsmul_eq_mul]
  simp

/-- Operand assignment: the `k` nuisances first, then two dummy operands per coordinate. -/
def opAsg {t k : ℕ} (asgN : Fin k → Fin t) (i : Fin (k + t * 2)) : Fin t :=
  Sum.elim asgN (fun p => (finProdFinEquiv.symm p).1) (finSumFinEquiv.symm i)

lemma sCount_opAsg {t k : ℕ} (asgN : Fin k → Fin t) (r : Fin t) :
    sCount (opAsg asgN) r = sCount asgN r + 2 := by
  classical
  rw [sCount_eq_sum, sCount_eq_sum, Fin.sum_univ_add]
  simp only [opAsg, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd,
    Sum.elim_inl, Sum.elim_inr]
  congr 1
  rw [← Fintype.sum_equiv finProdFinEquiv (fun q : Fin t × Fin 2 => if q.1 = r then 1 else 0) _
    (by intro q; simp)]
  rw [Fintype.sum_prod_type, sum_eq_single r]
  · simp
  · intro x _ hx; simp [hx]
  · simp

lemma sCount_le {t k : ℕ} (asgN : Fin k → Fin t) (r : Fin t) : sCount asgN r ≤ k := by
  unfold sCount
  exact (card_filter_le _ _).trans (by simp)

/-- Mass of the wrap/carry expansion. -/
def progMass (b n Lp K : ℕ) : ℝ :=
  ((K * (K + 1) ^ (2 * b) : ℕ) : ℝ) *
    ((2 + Real.log ((K : ℝ) * Lp)) * (2 + Real.log (((K : ℝ) + 1) * 2 ^ n)) ^ (2 * b))

lemma two_add_log_nonneg {x : ℝ} (hx : 1 ≤ x) : 0 ≤ 2 + Real.log x := by
  have := Real.log_nonneg hx; linarith

lemma wcInd_sep (n : ℕ) (hlo : ∀ j, lo j ≤ n) (c x : Bool → ℕ) (Lp : ℕ) (hLp : 0 < Lp) {K : ℕ}
    (hK : 1 ≤ K) (w : ℕ) (κ : Bool → Fin b → ℕ) :
    SepExp (Fintype.piFinset (fun _ : Fin K => range Lp)) (wcInd lo n c x Lp w κ)
      ((2 + Real.log ((K : ℝ) * Lp)) * (2 + Real.log (((K : ℝ) + 1) * 2 ^ n)) ^ (2 * b)) := by
  have hKL : 0 < K * Lp := Nat.mul_pos (by omega) hLp
  have h1 := SepExp.indicator (Fintype.piFinset (fun _ : Fin K => range Lp)) hKL
    (a := w * Lp) (b' := (w + 1) * Lp) (by nlinarith) 0 (fun _ t => t) (by
      intro ω hω
      have hb : ∀ i, ω i < Lp := fun i => mem_range.1 (Fintype.mem_piFinset.1 hω i)
      have : ∑ i, ω i < ∑ _i : Fin K, Lp :=
        sum_lt_sum_of_nonempty ⟨⟨0, by omega⟩, mem_univ _⟩ fun i _ => hb i
      simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at this
      simpa using this)
  have h2 : ∀ σ ∈ (univ : Finset Bool), ∀ j ∈ (univ : Finset (Fin b)),
      SepExp (Fintype.piFinset (fun _ : Fin K => range Lp))
        (fun ω => ColumnCS.ind (κ σ j * 2 ^ lo j) ((κ σ j + 1) * 2 ^ lo j)
          (carryArg n (x σ) (c σ) Lp (lo j) w ω))
        (2 + Real.log (((K + 1) * 2 ^ lo j : ℕ) : ℝ)) := by
    intro σ _ j _
    exact SepExp.indicator _ (by positivity) (Nat.mul_le_mul_right _ (Nat.le_succ _)) _
      (fun _ t => (c σ * t) % 2 ^ lo j)
      (fun ω _ => carryArg_lt n (x σ) (c σ) Lp (lo j) w ω)
  have h3 := SepExp.prod (univ : Finset Bool) _ _ fun σ hσ =>
    SepExp.prod (univ : Finset (Fin b)) _ _ (h2 σ hσ)
  have h4 := SepExp.mul h1 h3
  refine SepExp.mono (SepExp.congr h4 ?_) ?_
  · intro ω _; unfold wcInd; simp
  · have hfac : ∀ j : Fin b, 0 ≤ 2 + Real.log (((K + 1) * 2 ^ lo j : ℕ) : ℝ) ∧
        2 + Real.log (((K + 1) * 2 ^ lo j : ℕ) : ℝ) ≤ 2 + Real.log (((K : ℝ) + 1) * 2 ^ n) := by
      intro j
      have h1 : (1 : ℝ) ≤ (((K + 1) * 2 ^ lo j : ℕ) : ℝ) := by
        exact_mod_cast Nat.one_le_iff_ne_zero.2 (by positivity)
      refine ⟨two_add_log_nonneg h1, ?_⟩
      have hle : (((K + 1) * 2 ^ lo j : ℕ) : ℝ) ≤ ((K : ℝ) + 1) * 2 ^ n := by
        push_cast
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (hlo j)) (by positivity)
      have := Real.log_le_log (by linarith) hle
      linarith
    have hprod : ∏ σ : Bool, ∏ j : Fin b, (2 + Real.log (((K + 1) * 2 ^ lo j : ℕ) : ℝ)) ≤
        (2 + Real.log (((K : ℝ) + 1) * 2 ^ n)) ^ (2 * b) := by
      calc _ ≤ ∏ _σ : Bool, ∏ _j : Fin b, (2 + Real.log (((K : ℝ) + 1) * 2 ^ n)) :=
            prod_le_prod₀ (fun σ _ => prod_nonneg fun j _ => (hfac j).1)
              (fun σ _ => prod_le_prod₀ (fun j _ => (hfac j).1) (fun j _ => (hfac j).2))
        _ = _ := by
            simp only [prod_const, card_univ, Fintype.card_bool, Fintype.card_fin]
            rw [← pow_mul, mul_comm b 2]
    have hKL' : (1 : ℝ) ≤ ((K * Lp : ℕ) : ℝ) := by exact_mod_cast hKL
    have := mul_le_mul_of_nonneg_left hprod (two_add_log_nonneg hKL')
    rw [show (K : ℝ) * Lp = ((K * Lp : ℕ) : ℝ) by push_cast; ring]
    exact this

/-- **Column progression bound (G4).**  On a progression piece `v = v₀ + 2^l t'`, `t' < Lp`,
a product of a distinguished table `G` on the first word (`x true + c true · t'`) and nuisances
`T q` on the words `x (σ q) + c (σ q) · t'` is bounded by
`Lp · mass · (u + (2Kδ)^{2^{-K}})`, where `K = k + 2t` operands (nuisances plus two dummies per
coordinate of `G`), provided every operand's conditioning label `Z i` determines the words it
must determine and every assigned coordinate has mean conditional variation `≤ δ`. -/
theorem column_progression_bound (n : ℕ) (hlo : ∀ j, lo j ≤ n) (hhi : ∀ j, hi j ≤ n)
    (c x : Bool → ℕ) (Lp : ℕ) (hLp : 0 < Lp)
    (G : BlockTable lo hi) (hGt : 1 ≤ G.t) (hG : ∀ Y, ‖G.val Y‖ ≤ 1)
    (k : ℕ) (T : Fin k → BlockTable lo hi) (hT : ∀ q Y, ‖(T q).val Y‖ ≤ 1)
    (σ : Fin k → Bool) (asgN : Fin k → Fin G.t)
    (smax : ℕ) (hsmax : k + 2 ≤ smax) (u : ℝ)
    (hu : ∀ s : Fin G.t → ℕ, (∀ r, 2 ≤ s r ∧ s r ≤ smax) →
      cartesianBoxNorm (fun r => hi (G.idx r) - lo (G.idx r)) s G.val ≤ u)
    (Z : Fin (k + G.t * 2) → ℕ → ℕ)
    (hZG : ∀ i r, opAsg asgN i ≠ r → ∀ t t', Z i t = Z i t' →
      blockWord lo hi (G.idx r) (c true * t) = blockWord lo hi (G.idx r) (c true * t'))
    (hZT : ∀ q r t t', Z (Fin.castAdd (G.t * 2) q) t = Z (Fin.castAdd (G.t * 2) q) t' →
      blockWord lo hi ((T q).idx r) (c (σ q) * t) = blockWord lo hi ((T q).idx r) (c (σ q) * t'))
    (δ : ℝ)
    (hδ : ∀ i, condTV (range Lp) (Z i)
      (fun t => blockWord lo hi (G.idx (opAsg asgN i)) (c true * t)) ≤ δ) :
    ‖∑ t ∈ range Lp, evalBlockTable G (x true + c true * t) *
        ∏ q, evalBlockTable (T q) (x (σ q) + c (σ q) * t)‖ ≤
      Lp * progMass b n Lp (k + G.t * 2) *
        (u + (2 * (((k + G.t * 2 : ℕ) : ℝ) * δ)) ^ ((1 : ℝ) / (2 : ℝ) ^ (k + G.t * 2))) := by
  classical
  have hK2 : 2 ≤ (k + G.t * 2) := by omega
  set D := Fintype.piFinset (fun _ : Fin (k + G.t * 2) => range Lp) with hD
  set mw : Fin G.t → ℕ := fun r => hi (G.idx r) - lo (G.idx r) with hmw
  set F : ℕ → ℂ := fun t => evalBlockTable G (x true + c true * t) *
    ∏ q, evalBlockTable (T q) (x (σ q) + c (σ q) * t) with hFdef
  set Fw : ℕ → (Bool → Fin b → ℕ) → (Fin (k + G.t * 2) → ℕ) → ℂ := fun w κ ω =>
    tabFixed lo hi G n (x true) (c true) Lp w (κ true) ω *
      ∏ q, tabFixed lo hi (T q) n (x (σ q)) (c (σ q)) Lp w (κ (σ q)) ω with hFw
  have hF : ∀ ω : Fin (k + G.t * 2) → ℕ, F ((∑ i, ω i) % Lp) =
      Fw ((∑ i, ω i) / Lp)
        (fun σ j => carryArg n (x σ) (c σ) Lp (lo j) ((∑ i, ω i) / Lp) ω / 2 ^ lo j) ω := by
    intro ω
    simp only [hFdef, hFw, evalBlockTable, tabFixed]
    congr 1
    · congr 1; funext r; exact word_wrap lo hi n (G.idx r) (hhi _) _ _ _ ω
    · refine prod_congr rfl fun q _ => ?_
      congr 1; funext r; exact word_wrap lo hi n ((T q).idx r) (hhi _) _ _ _ ω
  -- the per-(w, κ) bound
  set B : ℝ := (Lp : ℝ) ^ (k + G.t * 2) * (u + (2 * (((k + G.t * 2 : ℕ) : ℝ) * δ)) ^ ((1 : ℝ) / (2 : ℝ) ^ (k + G.t * 2))) with hB
  have hper : ∀ w (κ : Bool → Fin b → ℕ) (φ : Fin (k + G.t * 2) → ℕ → ℂ), (∀ i t, ‖φ i t‖ ≤ 1) →
      ‖∑ ω ∈ D, (∏ i, φ i (ω i)) * Fw w κ ω‖ ≤ B := by
    intro w κ φ hφ
    set X : (i : Fin (k + G.t * 2)) → ℕ → ZMod (2 ^ mw (opAsg asgN i)) :=
      fun i t => blockWord lo hi (G.idx (opAsg asgN i)) (c true * t) with hX
    set y : (Fin (k + G.t * 2) → ℕ) → Cyc mw := fun ω r =>
      blockWord lo hi (G.idx r) (wrapBase n (x true) (c true) Lp w) +
        ((κ true (G.idx r) : ℕ) : ZMod (2 ^ mw r)) +
        ∑ i, (if opAsg asgN i = r then 0 else blockWord lo hi (G.idx r) (c true * ω i)) with hy
    set H : Fin (k + G.t * 2) → (Fin (k + G.t * 2) → ℕ) → ℂ := fun i ω =>
      Sum.elim (fun q => tabFixed lo hi (T q) n (x (σ q)) (c (σ q)) Lp w (κ (σ q)) ω)
        (fun _ => 1) (finSumFinEquiv.symm i) with hH
    have hunit : ∀ (a r : Fin G.t) (z : ℕ),
        unitAt mw a (blockWord lo hi (G.idx a) z) r =
          if a = r then blockWord lo hi (G.idx r) z else 0 := by
      intro a r z
      by_cases h : a = r
      · subst h; simp [unitAt]
      · rw [if_neg h]; unfold unitAt; exact Pi.single_eq_of_ne (Ne.symm h) _
    have hspec : ∀ ω, Fw w κ ω = specF mw (opAsg asgN) X y G.val ω * ∏ i, H i ω := by
      intro ω
      simp only [hFw, specF, hH]
      rw [Fin.prod_univ_add]
      simp only [finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd,
        Sum.elim_inl, Sum.elim_inr, prod_const_one, mul_one]
      congr 1
      unfold tabFixed
      congr 1
      funext r
      simp only [hy, hX, Pi.add_apply, Finset.sum_apply, hunit, fixedWord]
      have hsplit : ∑ i, blockWord lo hi (G.idx r) (c true * ω i) =
          ∑ i, (if opAsg asgN i = r then 0 else blockWord lo hi (G.idx r) (c true * ω i)) +
          ∑ i, (if opAsg asgN i = r then blockWord lo hi (G.idx r) (c true * ω i) else 0) := by
        rw [← sum_add_distrib]; refine sum_congr rfl fun i _ => ?_; split_ifs <;> simp
      rw [hsplit]; ring
    have hOK : NuisanceOK Z H := by
      refine ⟨fun i ω => ?_, fun i ω ω' hω hz => ?_⟩
      · simp only [hH]
        rcases finSumFinEquiv.symm i with q | p
        · exact hT q _
        · simp
      · simp only [hH]
        rcases hs : finSumFinEquiv.symm i with q | p
        · have hi : i = Fin.castAdd (G.t * 2) q := by
            rw [← finSumFinEquiv_apply_left, ← hs, Equiv.apply_symm_apply]
          simp only [Sum.elim_inl]
          unfold tabFixed fixedWord
          congr 1; funext r; congr 2
          refine sum_congr rfl fun i' _ => ?_
          by_cases h : i' = i
          · rw [h]; rw [hi] at hz ⊢; exact hZT q r _ _ hz
          · rw [hω i' h]
        · rfl
    have hyZ : ∀ ω ω' : Fin (k + G.t * 2) → ℕ, (∀ i, Z i (ω i) = Z i (ω' i)) → y ω = y ω' := by
      intro ω ω' hz
      funext r
      simp only [hy]
      congr 1
      refine sum_congr rfl fun i _ => ?_
      split_ifs with h
      · rfl
      · exact hZG i r h _ _ (hz i)
    have hcount : ∀ r, 2 ≤ sCount (opAsg asgN) r ∧ sCount (opAsg asgN) r ≤ smax := by
      intro r; rw [sCount_opAsg]; have := sCount_le asgN r; omega
    have := phased_piece_bound mw (k + G.t * 2) smax hK2 (opAsg asgN) hcount Lp hLp Z X y hyZ G.val hG u hu
      H hOK δ hδ φ hφ
    simp_rw [hspec]
    exact this
  have hB0 : 0 ≤ B := le_trans (norm_nonneg _) (hper 0 (fun _ _ => 0) (fun _ _ => 1) (by simp))
  -- expansion
  have hsum : ∑ ω ∈ D, F ((∑ i, ω i) % Lp) =
      ∑ w ∈ range (k + G.t * 2), ∑ κ : Bool → Fin b → Fin ((k + G.t * 2) + 1), ∑ ω ∈ D,
        wcInd lo n c x Lp w (fun σ j => (κ σ j : ℕ)) ω * Fw w (fun σ j => (κ σ j : ℕ)) ω := by
    rw [sum_congr rfl fun ω hω => wc_expansion lo n c x Lp hLp Fw F hF ω (by
      have hb : ∀ i, ω i < Lp := fun i => mem_range.1 (Fintype.mem_piFinset.1 hω i)
      have : ∑ i, ω i < ∑ _i : Fin (k + G.t * 2), Lp :=
        sum_lt_sum_of_nonempty ⟨⟨0, by omega⟩, mem_univ _⟩ fun i _ => hb i
      simpa using this)]
    rw [sum_comm]
    refine sum_congr rfl fun w _ => ?_
    rw [sum_comm]
  have hmass := fun w κ => wcInd_sep lo n hlo c x Lp hLp (K := (k + G.t * 2)) (by omega) w κ
  set m0 : ℝ := (2 + Real.log (((k + G.t * 2 : ℕ) : ℝ) * Lp)) * (2 + Real.log ((((k + G.t * 2 : ℕ) : ℝ) + 1) * 2 ^ n)) ^ (2 * b)
  have hterm : ∀ w (κ : Bool → Fin b → Fin ((k + G.t * 2) + 1)),
      ‖∑ ω ∈ D, wcInd lo n c x Lp w (fun σ j => (κ σ j : ℕ)) ω *
        Fw w (fun σ j => (κ σ j : ℕ)) ω‖ ≤ m0 * B :=
    fun w κ => SepExp.bound (hmass w (fun σ j => (κ σ j : ℕ))) hB0
      (fun φ hφ => hper w (fun σ j => (κ σ j : ℕ)) φ hφ)
  have hbound : ‖∑ ω ∈ D, F ((∑ i, ω i) % Lp)‖ ≤ ((k + G.t * 2) * ((k + G.t * 2) + 1) ^ (2 * b) : ℕ) * (m0 * B) := by
    rw [hsum]
    refine (norm_sum_le _ _).trans ?_
    have hstep : ∀ w ∈ range (k + G.t * 2), ‖∑ κ : Bool → Fin b → Fin ((k + G.t * 2) + 1), ∑ ω ∈ D,
          wcInd lo n c x Lp w (fun σ j => (κ σ j : ℕ)) ω * Fw w (fun σ j => (κ σ j : ℕ)) ω‖ ≤
        ∑ _κ : Bool → Fin b → Fin ((k + G.t * 2) + 1), m0 * B :=
      fun w _ => (norm_sum_le _ _).trans (sum_le_sum fun κ _ => hterm w κ)
    refine (sum_le_sum hstep).trans (le_of_eq ?_)
    simp only [sum_const, card_range, card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  rw [hD, sum_pi_mod Lp (k + G.t * 2) (by omega) F, norm_mul, norm_pow, Complex.norm_natCast] at hbound
  have hLpos : (0 : ℝ) < (Lp : ℝ) ^ ((k + G.t * 2) - 1) := by positivity
  have hpow : (Lp : ℝ) ^ (k + G.t * 2) = (Lp : ℝ) ^ ((k + G.t * 2) - 1) * Lp := by
    rw [← pow_succ]; congr 1; omega
  have : ‖∑ t ∈ range Lp, F t‖ ≤
      Lp * progMass b n Lp (k + G.t * 2) * (u + (2 * (((k + G.t * 2 : ℕ) : ℝ) * δ)) ^ ((1 : ℝ) / (2 : ℝ) ^ (k + G.t * 2))) := by
    rw [← mul_le_mul_iff_of_pos_left hLpos]
    refine hbound.trans (le_of_eq ?_)
    simp only [hB, progMass, m0, hpow]
    push_cast; ring
  simpa [hFdef] using this

end Prog2

end
