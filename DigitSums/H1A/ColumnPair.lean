import Mathlib
import DigitSums.H1A.ColumnSlope

/-!
# Exceptional slopes (`ColumnPair`, step G7b)

Paper 1 v4.3 `prop:sampler`, proof, ll. 421–422: "varying a row with nonzero frequency bounds the
bad fraction … Summing over `O_D(2^{R₀W})` modes leaves an exceptional row fraction `O(2^{-cn})`
… independent of all labels and tables."  The union is over the `≤ 4^b` configurations.

* `pair_count_cfg`, `bad_pairs_card`: bad slope pairs `(a,a') ∈ [A,2A)²`.
* `row_count_cfg`, `bad_rows_card`: bad single slopes (all tables on one word), including the
  small-`A` case where no row is bad.
-/

namespace ColumnCS

open Finset DigitSums.H1A.Spec DigitSums.H1A.InternalSpecs D40dSampler
open scoped BigOperators ComplexConjugate

noncomputable section

/-- Prefactor exponents: `∏ 2H ≤ 2^{E W + F}`. -/
def ColGeom.E (P : ColGeom) : ℕ := 3 * P.No + 14
def ColGeom.F (P : ColGeom) : ℕ := 4 * P.No + 16

/-- The two slopes as a function of the word. -/
def pairSlope (a a' : ℕ) : Bool → ℕ := fun σ => if σ then a else a'

lemma abs_le_distInt {y : ℝ} (h : |y| ≤ 1 / 2) : |y| ≤ distInt y := by
  unfold distInt
  by_cases hr : round y = 0
  · rw [hr]; simp
  · have h1 : (1 : ℝ) ≤ |(round y : ℝ)| := by
      have : (1 : ℤ) ≤ |round y| := Int.one_le_abs hr
      exact_mod_cast this
    have h2 : |(round y : ℝ)| ≤ |y - round y| + |y| := by
      calc |(round y : ℝ)| = |(y - round y) - y| := by ring_nf; rw [abs_neg]
        _ ≤ |y - round y| + |y| := abs_sub _ _
    linarith

/-- Separation of the components of a chosen system, in the form used by the frequency bounds. -/
lemma cfg_sep (P : ColGeom) {Obs : Bool → Finset (Fin P.b)} (C : CompSys P.n P.l P.Γ P.lo P.hi Obs)
    (hW : 2 * (P.No + 4) ≤ 2 ^ C.W) (hCm : C.m ≤ P.No + 4) (hΓ : 6 ≤ P.Γ) (hW2 : 2 ≤ C.W) :
    (∀ i j, C.σc i = C.σc j → C.q i = C.q j → i = j) ∧
    (∀ i j, C.σc i = C.σc j → C.q i < C.q j →
      2 * C.m * 2 ^ (2 * (C.q j - C.p j) + 3 * C.W + 3) * 2 ^ C.q i ≤ 2 ^ C.q j) := by
  have hwi : ∀ i', C.q i' - C.p i' ≤ C.W := fun i' =>
    le_trans (single_le_sum (f := fun i'' => C.q i'' - C.p i'') (fun _ _ => Nat.zero_le _)
      (mem_univ i')) C.hwid
  refine ⟨fun i j hσ hq => ?_, fun i j hσ hq => ?_⟩
  · by_contra hij
    rcases C.hsep i j hij hσ with h | h
    · have := C.hpq j; omega
    · have := C.hpq i; omega
  · have hij : i ≠ j := fun h => by rw [h] at hq; omega
    have hgap : C.q i + P.Γ * C.W < C.p j := by
      rcases C.hsep i j hij hσ with h | h
      · exact h
      · have := C.hpq i; omega
    have hm2 : 2 * C.m ≤ 2 ^ C.W := le_trans (by omega) hW
    calc 2 * C.m * 2 ^ (2 * (C.q j - C.p j) + 3 * C.W + 3) * 2 ^ C.q i
        ≤ 2 ^ C.W * 2 ^ (2 * (C.q j - C.p j) + 3 * C.W + 3) * 2 ^ C.q i := by gcongr
      _ = 2 ^ (C.W + (2 * (C.q j - C.p j) + 3 * C.W + 3) + C.q i) := by
          rw [← pow_add, ← pow_add]
      _ ≤ 2 ^ C.q j := by
          apply Nat.pow_le_pow_right (by norm_num)
          have := hwi j; have := C.hpq j
          have : 6 * C.W ≤ P.Γ * C.W := Nat.mul_le_mul_right _ hΓ
          omega

open Classical in
/-- **Bad slope pairs for one configuration.** -/
theorem pair_count_cfg (P : ColGeom) (Obs : Bool → Finset (Fin P.b))
    (hObs : (Obs true).card + (Obs false).card ≤ P.No)
    (hΓ : P.E + P.X + 10 ≤ P.Γ) (hW₀ : 4 ≤ P.W₀) (hW₀b : 2 * (P.No + 4) ≤ 2 ^ P.W₀)
    (hl : P.l ≤ P.W₀) (hn : P.Γ * P.Wmax < P.n) {A : ℕ} (hA1 : 1 ≤ A)
    (hA : 2 ^ ((P.E + 1) * (chosenSys P Obs).W + P.F) ≤ A)
    {Lpmin : ℕ} (hLpmin : 2 ^ ((P.E + P.X + 1) * P.Wmax + P.F + 1) ≤ Lpmin)
    (h4 : 2 ^ (P.n + P.F) ≤ Lpmin * A * 2 ^ P.l * 2 ^ ((P.Γ - P.E - P.X - 2) * P.W₀)) :
    ((((Ico A (2 * A) ×ˢ Ico A (2 * A)).filter (fun aa : ℕ × ℕ =>
        ¬ (chosenSys P Obs).good (pairSlope aa.1 aa.2) (goodLevel P Obs Lpmin))).card : ℕ) : ℝ) ≤
      6 * A ^ 2 * ((P.No + 4) * 2 ^ (P.F + 3) + 3) / 2 ^ P.W₀ := by
  classical
  obtain ⟨hW1, hW2, hCm⟩ := chosenSys_W P Obs hObs
  unfold goodLevel
  obtain ⟨C, hC⟩ : ∃ C, chosenSys P Obs = C := ⟨_, rfl⟩
  rw [hC] at hW1 hW2 hCm hA ⊢
  set W := C.W with hWdef
  have hlowW : ∀ j, P.Γ * W < C.p j := C.hlow
  have hhighW : ∀ j, C.q j + P.Γ * W < P.n := C.hhigh
  have hwidW : ∑ i, (C.q i - C.p i) ≤ W := C.hwid
  have hΓ6 : 6 ≤ P.Γ := by unfold ColGeom.E at hΓ; omega
  obtain ⟨hq, hsep⟩ := cfg_sep P C (le_trans hW₀b (Nat.pow_le_pow_right (by norm_num) hW1)) hCm
    hΓ6 (by omega)
  set H : Fin C.m → ℕ := fun j => 2 ^ (2 * (C.q j - C.p j) + 3 * W + 3) with hH
  set qmax := P.n - P.Γ * W - 1
  have hqmax : ∀ j, C.q j ≤ qmax := fun j => by have := hhighW j; omega
  have hLpos : (0 : ℝ) < Lpmin := by
    have : 0 < Lpmin := lt_of_lt_of_le (by positivity) hLpmin; exact_mod_cast this
  set ε₀ : ℝ := (2 : ℝ) ^ (P.X * W) / Lpmin with hε₀
  have hXW : P.X * W + 1 ≤ (P.E + P.X + 1) * P.Wmax + P.F + 1 := by
    have : P.X * W ≤ P.X * P.Wmax := Nat.mul_le_mul_left _ hW2
    nlinarith
  have hε1 : ε₀ ≤ 1 / 2 := by
    rw [hε₀, div_le_div_iff₀ hLpos (by norm_num)]
    have : (2 : ℝ) ^ (P.X * W + 1) ≤ Lpmin := by
      have := le_trans (Nat.pow_le_pow_right (by norm_num) hXW) hLpmin; exact_mod_cast this
    rw [pow_succ] at this; linarith
  have hbox := exceptional_pairs_box C.σc C.q H hq hsep qmax hqmax hA1 (2 ^ P.l) (2 ^ W)
    (by positivity) (by positivity) (by positivity) hε1
  have hsub : (Ico A (2 * A) ×ˢ Ico A (2 * A)).filter (fun aa : ℕ × ℕ =>
        ¬ C.good (pairSlope aa.1 aa.2) ε₀) ⊆
      (Ico A (2 * A) ×ˢ Ico A (2 * A)).filter (fun aa : ℕ × ℕ => ∃ d ∈ freqBox H,
        distInt (((2 ^ W : ℕ) : ℝ) * ∑ j, (d j : ℝ) *
          ((if C.σc j then aa.1 else aa.2) * 2 ^ P.l : ℕ) / 2 ^ C.q j) ≤ ε₀) := by
    intro aa haa
    obtain ⟨hmem, hbad⟩ := mem_filter.1 haa
    refine mem_filter.2 ⟨hmem, ?_⟩
    unfold CompSys.good at hbad
    push Not at hbad
    obtain ⟨d, hd, hdH, hlt⟩ := hbad
    exact ⟨d, mem_freqBox.2 ⟨hd, hdH⟩, hlt.le⟩
  refine (Nat.cast_le.2 (card_le_card hsub)).trans (hbox.trans ?_)
  -- the arithmetic
  have hW2pos : (0 : ℝ) < 2 ^ W := by positivity
  have hAR : (1 : ℝ) ≤ A := by exact_mod_cast hA1
  have hprod : ∏ j, (2 * (H j : ℝ)) ≤ 2 ^ (P.E * W + P.F) := by
    have e : ∏ j, (2 * (H j : ℝ)) = 2 ^ (∑ j, (2 * (C.q j - C.p j) + 3 * W + 4)) := by
      rw [← prod_pow_eq_pow_sum]; refine prod_congr rfl fun j _ => ?_
      simp only [hH]; push_cast; rw [← pow_succ']
    rw [e]
    apply pow_le_pow_right₀ (by norm_num)
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum]
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    have := hwidW
    have h3 : C.m * (3 * W) ≤ (P.No + 4) * (3 * W) := Nat.mul_le_mul_right _ hCm
    have h4' : C.m * 4 ≤ (P.No + 4) * 4 := Nat.mul_le_mul_right _ hCm
    unfold ColGeom.E ColGeom.F
    have e1 : (P.No + 4) * (3 * W) = 3 * (P.No * W) + 12 * W := by ring
    have e2 : (3 * P.No + 14) * W = 3 * (P.No * W) + 14 * W := by ring
    rw [e2]; rw [e1] at h3; omega
  set K := P.E * W + P.F
  -- term a
  have hta : (2 : ℝ) ^ K * ((((2 ^ W : ℕ) : ℝ)) * ((2 ^ P.l : ℕ) : ℝ) * ∑ j, (H j : ℝ) / 2 ^ C.q j) ≤
      (P.No + 4) * 2 ^ (P.F + 3) / 2 ^ W := by
    have hj : ∀ j, (H j : ℝ) / 2 ^ C.q j ≤ 2 ^ (5 * W + 3) / 2 ^ (P.Γ * W) := by
      intro j
      have hwj : C.q j - C.p j ≤ W := le_trans (single_le_sum
        (f := fun i'' => C.q i'' - C.p i'') (fun _ _ => Nat.zero_le _) (mem_univ j)) hwidW
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      simp only [hH]; push_cast
      rw [← pow_add, ← pow_add]
      apply pow_le_pow_right₀ (by norm_num)
      have := hlowW j; have := C.hpq j; omega
    have hs : ∑ j, (H j : ℝ) / 2 ^ C.q j ≤ (P.No + 4) * (2 ^ (5 * W + 3) / 2 ^ (P.Γ * W)) := by
      calc ∑ j, (H j : ℝ) / 2 ^ C.q j ≤ ∑ _j : Fin C.m, (2 : ℝ) ^ (5 * W + 3) / 2 ^ (P.Γ * W) :=
            sum_le_sum fun j _ => hj j
        _ = C.m * (2 ^ (5 * W + 3) / 2 ^ (P.Γ * W)) := by simp
        _ ≤ _ := by gcongr; exact_mod_cast hCm
    push_cast
    calc (2 : ℝ) ^ K * (2 ^ W * 2 ^ P.l * ∑ j, (H j : ℝ) / 2 ^ C.q j)
        ≤ 2 ^ K * (2 ^ W * 2 ^ W * ((P.No + 4) * (2 ^ (5 * W + 3) / 2 ^ (P.Γ * W)))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply mul_le_mul _ hs (sum_nonneg fun _ _ => by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (hl.trans hW1))
            (by positivity)
      _ = (P.No + 4) * (2 ^ (K + 7 * W + 3) / 2 ^ (P.Γ * W)) := by
          rw [show K + 7 * W + 3 = K + W + W + (5 * W + 3) by ring, pow_add, pow_add, pow_add]
          ring
      _ ≤ (P.No + 4) * 2 ^ (P.F + 3) / 2 ^ W := by
          rw [mul_div_assoc]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [div_le_div_iff₀ (by positivity) hW2pos, ← pow_add, ← pow_add]
          apply pow_le_pow_right₀ (by norm_num)
          simp only [K]
          have : (P.E + 8) * W ≤ P.Γ * W := Nat.mul_le_mul_right _ (by omega)
          nlinarith
  -- term b
  have htb : (2 : ℝ) ^ K * (1 / A) ≤ 1 / 2 ^ W := by
    rw [mul_one_div, div_le_div_iff₀ (by linarith) hW2pos, one_mul, ← pow_add]
    have : 2 ^ (K + W) ≤ A := by
      refine le_trans (Nat.pow_le_pow_right (by norm_num) ?_) hA
      simp only [K]; nlinarith
    exact_mod_cast this
  -- term c
  have htc : (2 : ℝ) ^ K * ε₀ ≤ 1 / 2 ^ W := by
    rw [hε₀, mul_div_assoc', div_le_div_iff₀ hLpos hW2pos, one_mul, ← pow_add, ← pow_add]
    have : 2 ^ (K + P.X * W + W) ≤ Lpmin := by
      refine le_trans (Nat.pow_le_pow_right (by norm_num) ?_) hLpmin
      simp only [K]
      have : (P.E + P.X + 1) * W ≤ (P.E + P.X + 1) * P.Wmax := Nat.mul_le_mul_left _ hW2
      nlinarith
    exact_mod_cast this
  -- term d
  have htd : (2 : ℝ) ^ K * (ε₀ / (A * (((2 ^ W : ℕ) : ℝ) * ((2 ^ P.l : ℕ) : ℝ) / 2 ^ (qmax + 1))))
      ≤ 1 / 2 ^ W := by
    have hq1 : qmax + 1 + P.Γ * W ≤ P.n := by
      have : P.Γ * W ≤ P.Γ * P.Wmax := Nat.mul_le_mul_left _ hW2
      omega
    push_cast
    rw [hε₀]
    have hAR0 : (0 : ℝ) < A := by linarith
    have e : (2 : ℝ) ^ K * ((2 : ℝ) ^ (P.X * W) / Lpmin / (A * (2 ^ W * 2 ^ P.l / 2 ^ (qmax + 1)))) =
        2 ^ (K + P.X * W + (qmax + 1)) / (Lpmin * A * 2 ^ P.l) / 2 ^ W := by
      have h2 : (2 : ℝ) ^ (K + P.X * W + (qmax + 1)) = 2 ^ K * 2 ^ (P.X * W) * 2 ^ (qmax + 1) := by
        rw [pow_add, pow_add]
      rw [h2]; field_simp
    rw [e, div_le_div_iff_of_pos_right hW2pos, div_le_one (by positivity)]
    have key : 2 ^ (K + P.X * W + (qmax + 1)) ≤ Lpmin * A * 2 ^ P.l := by
      have h4' : 2 ^ (P.n + P.F) * 2 ^ ((P.E + P.X) * W) ≤
          Lpmin * A * 2 ^ P.l * 2 ^ ((P.Γ - P.E - P.X - 2) * P.W₀) * 2 ^ ((P.E + P.X) * W) :=
        Nat.mul_le_mul_right _ h4
      rw [← pow_add, mul_assoc _ (2 ^ ((P.Γ - P.E - P.X - 2) * P.W₀)), ← pow_add] at h4'
      have hle : (P.Γ - P.E - P.X - 2) * P.W₀ + (P.E + P.X) * W ≤ P.Γ * W := by
        have h1 : (P.Γ - P.E - P.X - 2) * P.W₀ ≤ (P.Γ - P.E - P.X - 2) * W :=
          Nat.mul_le_mul_left _ hW1
        have h2 : (P.Γ - P.E - P.X - 2) * W + (P.E + P.X) * W ≤ P.Γ * W := by
          rw [← add_mul]; exact Nat.mul_le_mul_right _ (by omega)
        omega
      have h5 : 2 ^ (P.n + P.F + (P.E + P.X) * W) ≤ Lpmin * A * 2 ^ P.l * 2 ^ (P.Γ * W) :=
        h4'.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hle))
      have h6 : 2 ^ (K + P.X * W + (qmax + 1)) * 2 ^ (P.Γ * W) ≤
          2 ^ (P.n + P.F + (P.E + P.X) * W) := by
        rw [← pow_add]; apply Nat.pow_le_pow_right (by norm_num)
        simp only [K]; rw [add_mul]; omega
      have := h6.trans h5
      exact Nat.le_of_mul_le_mul_right this (by positivity)
    exact_mod_cast key
  -- assembly
  have hK0 : (0 : ℝ) ≤ 2 ^ K := by positivity
  have hbr : 0 ≤ (((2 ^ W : ℕ) : ℝ)) * ((2 ^ P.l : ℕ) : ℝ) * ∑ j, (H j : ℝ) / 2 ^ C.q j + 1 / A +
      ε₀ + ε₀ / (A * (((2 ^ W : ℕ) : ℝ) * ((2 ^ P.l : ℕ) : ℝ) / 2 ^ (qmax + 1))) := by positivity
  calc (∏ j, (2 * (H j : ℝ))) * (A * (6 * A * ((((2 ^ W : ℕ) : ℝ)) * ((2 ^ P.l : ℕ) : ℝ) *
        ∑ j, (H j : ℝ) / 2 ^ C.q j + 1 / A + ε₀ +
        ε₀ / (A * (((2 ^ W : ℕ) : ℝ) * ((2 ^ P.l : ℕ) : ℝ) / 2 ^ (qmax + 1))))))
      ≤ 2 ^ K * (A * (6 * A * ((((2 ^ W : ℕ) : ℝ)) * ((2 ^ P.l : ℕ) : ℝ) *
        ∑ j, (H j : ℝ) / 2 ^ C.q j + 1 / A + ε₀ +
        ε₀ / (A * (((2 ^ W : ℕ) : ℝ) * ((2 ^ P.l : ℕ) : ℝ) / 2 ^ (qmax + 1)))))) := by
        gcongr
    _ = 6 * A ^ 2 * (2 ^ K * ((((2 ^ W : ℕ) : ℝ)) * ((2 ^ P.l : ℕ) : ℝ) *
        ∑ j, (H j : ℝ) / 2 ^ C.q j) + 2 ^ K * (1 / A) + 2 ^ K * ε₀ +
        2 ^ K * (ε₀ / (A * (((2 ^ W : ℕ) : ℝ) * ((2 ^ P.l : ℕ) : ℝ) / 2 ^ (qmax + 1))))) := by
        ring
    _ ≤ 6 * A ^ 2 * ((P.No + 4) * 2 ^ (P.F + 3) / 2 ^ W + 1 / 2 ^ W + 1 / 2 ^ W + 1 / 2 ^ W) := by
        gcongr
    _ = 6 * A ^ 2 * ((P.No + 4) * 2 ^ (P.F + 3) + 3) / 2 ^ W := by ring
    _ ≤ 6 * A ^ 2 * ((P.No + 4) * 2 ^ (P.F + 3) + 3) / 2 ^ P.W₀ := by
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        exact pow_le_pow_right₀ (by norm_num) hW1

/-- The configurations are a finite type with `4^b` elements. -/
lemma card_obs (b : ℕ) : Fintype.card (Bool → Finset (Fin b)) = 4 ^ b := by
  rw [Fintype.card_fun, Fintype.card_finset, Fintype.card_fin, Fintype.card_bool, ← pow_mul,
    show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm]

open Classical in
/-- **Bad slope pairs (union over configurations).** -/
theorem bad_pairs_card (P : ColGeom)
    (hΓ : P.E + P.X + 10 ≤ P.Γ) (hW₀ : 4 ≤ P.W₀) (hW₀b : 2 * (P.No + 4) ≤ 2 ^ P.W₀)
    (hl : P.l ≤ P.W₀) (hn : P.Γ * P.Wmax < P.n) {A : ℕ} (hA1 : 1 ≤ A)
    (hA : 2 ^ ((P.E + 1) * P.Wmax + P.F) ≤ A)
    {Lpmin : ℕ} (hLpmin : 2 ^ ((P.E + P.X + 1) * P.Wmax + P.F + 1) ≤ Lpmin)
    (h4 : 2 ^ (P.n + P.F) ≤ Lpmin * A * 2 ^ P.l * 2 ^ ((P.Γ - P.E - P.X - 2) * P.W₀)) :
    ((((Ico A (2 * A) ×ˢ Ico A (2 * A)).filter (fun aa : ℕ × ℕ =>
        ∃ Obs : Bool → Finset (Fin P.b), (Obs true).card + (Obs false).card ≤ P.No ∧
          ¬ (chosenSys P Obs).good (pairSlope aa.1 aa.2) (goodLevel P Obs Lpmin))).card : ℕ) : ℝ) ≤
      4 ^ P.b * (6 * A ^ 2 * ((P.No + 4) * 2 ^ (P.F + 3) + 3) / 2 ^ P.W₀) := by
  set S := (Ico A (2 * A) ×ˢ Ico A (2 * A))
  have hsub : S.filter (fun aa : ℕ × ℕ =>
        ∃ Obs : Bool → Finset (Fin P.b), (Obs true).card + (Obs false).card ≤ P.No ∧
          ¬ (chosenSys P Obs).good (pairSlope aa.1 aa.2) (goodLevel P Obs Lpmin)) ⊆
      (univ : Finset (Bool → Finset (Fin P.b))).biUnion (fun Obs =>
        if (Obs true).card + (Obs false).card ≤ P.No then
          S.filter (fun aa : ℕ × ℕ =>
            ¬ (chosenSys P Obs).good (pairSlope aa.1 aa.2) (goodLevel P Obs Lpmin))
        else ∅) := by
    intro aa haa
    obtain ⟨hmem, Obs, hObs, hbad⟩ := mem_filter.1 haa
    exact mem_biUnion.2 ⟨Obs, mem_univ _, by rw [if_pos hObs]; exact mem_filter.2 ⟨hmem, hbad⟩⟩
  refine (Nat.cast_le.2 ((card_le_card hsub).trans card_biUnion_le)).trans ?_
  push_cast
  calc ∑ Obs : Bool → Finset (Fin P.b), (((if (Obs true).card + (Obs false).card ≤ P.No then
          S.filter (fun aa : ℕ × ℕ =>
            ¬ (chosenSys P Obs).good (pairSlope aa.1 aa.2) (goodLevel P Obs Lpmin))
        else ∅).card : ℕ) : ℝ)
      ≤ ∑ _Obs : Bool → Finset (Fin P.b), 6 * (A : ℝ) ^ 2 * ((P.No + 4) * 2 ^ (P.F + 3) + 3) /
          2 ^ P.W₀ := by
        refine sum_le_sum fun Obs _ => ?_
        split_ifs with h
        · exact pair_count_cfg P Obs h hΓ hW₀ hW₀b hl hn hA1
            (le_trans (Nat.pow_le_pow_right (by norm_num) (by
              have := (chosenSys_W P Obs h).2.1
              have : (P.E + 1) * (chosenSys P Obs).W ≤ (P.E + 1) * P.Wmax :=
                Nat.mul_le_mul_left _ this
              omega)) hA) hLpmin h4
        · simp; positivity
    _ = 4 ^ P.b * (6 * A ^ 2 * ((P.No + 4) * 2 ^ (P.F + 3) + 3) / 2 ^ P.W₀) := by
        rw [sum_const, card_univ, card_obs, nsmul_eq_mul]; push_cast; ring


lemma good_pair_iff_row (P : ColGeom) {Obs : Bool → Finset (Fin P.b)}
    (C : CompSys P.n P.l P.Γ P.lo P.hi Obs) (hσ : ∀ i, C.σc i = true) (a a' : ℕ) (ε : ℝ) :
    C.good (pairSlope a a') ε ↔ C.good (fun _ => a) ε := by
  unfold CompSys.good pairSlope
  simp only [hσ, ite_true]

lemma sigma_true_of_empty (P : ColGeom) {Obs : Bool → Finset (Fin P.b)} (hO : Obs false = ∅)
    (C : CompSys P.n P.l P.Γ P.lo P.hi Obs) (i : Fin C.m) : C.σc i = true := by
  obtain ⟨j, hj, -⟩ := C.hobs i
  cases h : C.σc i
  · rw [h, hO] at hj; simp at hj
  · rfl

open Classical in
/-- **Bad rows for one configuration without second-word blocks.** -/
theorem row_count_cfg (P : ColGeom) (Obs : Bool → Finset (Fin P.b))
    (hObs : (Obs true).card + (Obs false).card ≤ P.No) (hO : Obs false = ∅)
    (hΓ : P.E + P.X + 10 ≤ P.Γ) (hW₀ : 4 ≤ P.W₀) (hW₀b : 2 * (P.No + 4) ≤ 2 ^ P.W₀)
    (hl : P.l ≤ P.W₀) (hn : P.Γ * P.Wmax < P.n) {A : ℕ} (hA1 : 1 ≤ A)
    {Lpmin : ℕ} (hLpmin : 2 ^ ((P.E + P.X + 1) * P.Wmax + P.F + 1) ≤ Lpmin)
    (h4 : 2 ^ (P.n + P.F) ≤ Lpmin * A * 2 ^ P.l * 2 ^ ((P.Γ - P.E - P.X - 2) * P.W₀)) :
    ((((Ico A (2 * A)).filter (fun a : ℕ =>
        ¬ (chosenSys P Obs).good (fun _ => a) (goodLevel P Obs Lpmin))).card : ℕ) : ℝ) ≤
      6 * A * ((P.No + 4) * 2 ^ (P.F + 3) + 3) / 2 ^ P.W₀ := by
  have hσ := sigma_true_of_empty P hO (chosenSys P Obs)
  have hAR : (0 : ℝ) < A := by exact_mod_cast hA1
  by_cases hA : 2 ^ ((P.E + 1) * (chosenSys P Obs).W + P.F) ≤ A
  · have hp := pair_count_cfg P Obs hObs hΓ hW₀ hW₀b hl hn hA1 hA hLpmin h4
    unfold goodLevel at hp ⊢
    generalize (2 : ℝ) ^ (P.X * (chosenSys P Obs).W) / Lpmin = ε at hp ⊢
    obtain ⟨C, hC⟩ : ∃ C, chosenSys P Obs = C := ⟨_, rfl⟩
    rw [hC] at hp hσ ⊢
    have he : (Ico A (2 * A) ×ˢ Ico A (2 * A)).filter (fun aa : ℕ × ℕ =>
        ¬ C.good (pairSlope aa.1 aa.2) ε) =
        ((Ico A (2 * A)).filter (fun a : ℕ => ¬ C.good (fun _ => a) ε)) ×ˢ Ico A (2 * A) := by
      ext ⟨a, a'⟩
      simp only [mem_filter, mem_product]
      rw [good_pair_iff_row P C hσ]
      exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨h1, h3⟩, h2⟩, fun ⟨⟨h1, h3⟩, h2⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
    rw [he, card_product] at hp
    have hIc : (Ico A (2 * A)).card = A := by rw [Nat.card_Ico]; omega
    rw [hIc] at hp
    push_cast at hp
    rw [le_div_iff₀ (by positivity)] at hp
    rw [le_div_iff₀ (by positivity)]
    have : (((Ico A (2 * A)).filter (fun a : ℕ => ¬ C.good (fun _ => a) ε)).card : ℝ) *
        2 ^ P.W₀ * A ≤ 6 * A * ((P.No + 4) * 2 ^ (P.F + 3) + 3) * A := by nlinarith
    exact le_of_mul_le_mul_right this hAR
  · -- small `A`: no bad rows
    push Not at hA
    have hempty : (Ico A (2 * A)).filter (fun a : ℕ =>
        ¬ (chosenSys P Obs).good (fun _ => a) (goodLevel P Obs Lpmin)) = ∅ := by
      rw [filter_eq_empty_iff]
      intro a ha
      rw [not_not]
      obtain ⟨haA, haA2⟩ := mem_Ico.1 ha
      obtain ⟨hW1, hW2, hCm⟩ := chosenSys_W P Obs hObs
      unfold goodLevel
      obtain ⟨C, hC⟩ : ∃ C, chosenSys P Obs = C := ⟨_, rfl⟩
      rw [hC] at hW1 hW2 hCm hA hσ ⊢
      set W := C.W with hWdef
      have hlowW : ∀ j, P.Γ * W < C.p j := C.hlow
      have hhighW : ∀ j, C.q j + P.Γ * W < P.n := C.hhigh
      have hwidW : ∑ i, (C.q i - C.p i) ≤ W := C.hwid
      have hΓ6 : 6 ≤ P.Γ := by unfold ColGeom.E at hΓ; omega
      obtain ⟨hq, hsep⟩ := cfg_sep P C (le_trans hW₀b (Nat.pow_le_pow_right (by norm_num) hW1))
        hCm hΓ6 (by omega)
      intro d hd hdH
      set qmax := P.n - P.Γ * W - 1
      have hq1 : qmax + 1 + P.Γ * W ≤ P.n := by
        have : P.Γ * W ≤ P.Γ * P.Wmax := Nat.mul_le_mul_left _ hW2
        omega
      have hlow := freq_lower_supp C.q (fun j => 2 ^ (2 * (C.q j - C.p j) + 3 * W + 3)) d
        (fun i j _ _ h => hq i j ((hσ i).trans (hσ j).symm) h)
        (fun i j _ _ h => hsep i j ((hσ i).trans (hσ j).symm) h) qmax
        (fun j => by have := hhighW j; omega) hd (fun j => by exact_mod_cast hdH j)
      have hup := freq_upper C.q (fun j => 2 ^ (2 * (C.q j - C.p j) + 3 * W + 3)) d
        (fun j => by exact_mod_cast hdH j)
      set γ := ∑ j, (d j : ℝ) / 2 ^ C.q j with hγ
      have hΘ : ((2 ^ W : ℕ) : ℝ) * ∑ i, (d i : ℝ) * ((a * 2 ^ P.l : ℕ) : ℝ) / 2 ^ C.q i =
          2 ^ W * 2 ^ P.l * a * γ := by
        rw [hγ, mul_sum, mul_sum]; push_cast
        refine sum_congr rfl fun i _ => ?_; ring
      rw [hΘ]
      have hW2pos : (0 : ℝ) < 2 ^ W := by positivity
      have haR : (A : ℝ) ≤ a := by exact_mod_cast haA
      have haR2 : (a : ℝ) ≤ 2 * A := by exact_mod_cast haA2.le
      -- upper bound on the frequency sum
      have hsumH : ∑ j, ((2 ^ (2 * (C.q j - C.p j) + 3 * W + 3) : ℕ) : ℝ) / 2 ^ C.q j ≤
          (P.No + 4) * (2 ^ (5 * W + 3) / 2 ^ (P.Γ * W)) := by
        have hj : ∀ j, ((2 ^ (2 * (C.q j - C.p j) + 3 * W + 3) : ℕ) : ℝ) / 2 ^ C.q j ≤
            2 ^ (5 * W + 3) / 2 ^ (P.Γ * W) := by
          intro j
          have hwj : C.q j - C.p j ≤ W := le_trans (single_le_sum
            (f := fun i'' => C.q i'' - C.p i'') (fun _ _ => Nat.zero_le _) (mem_univ j)) hwidW
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          push_cast
          rw [← pow_add, ← pow_add]
          apply pow_le_pow_right₀ (by norm_num)
          have := hlowW j; have := C.hpq j; omega
        calc _ ≤ ∑ _j : Fin C.m, (2 : ℝ) ^ (5 * W + 3) / 2 ^ (P.Γ * W) :=
              sum_le_sum fun j _ => hj j
          _ = C.m * (2 ^ (5 * W + 3) / 2 ^ (P.Γ * W)) := by simp
          _ ≤ _ := by gcongr; exact_mod_cast hCm
      have hNo4 : ((P.No : ℝ) + 4) ≤ 2 ^ P.F := by
        have : P.No + 4 < 2 ^ P.F := lt_of_lt_of_le (Nat.lt_two_pow_self)
          (Nat.pow_le_pow_right (by norm_num) (by unfold ColGeom.F; omega))
        exact_mod_cast this.le
      have hAlt : (A : ℝ) < 2 ^ ((P.E + 1) * W + P.F) := by exact_mod_cast hA
      have ha0 : (0 : ℝ) < 2 ^ W * 2 ^ P.l * a :=
        mul_pos (by positivity) (lt_of_lt_of_le (Nat.cast_pos.mpr (by omega)) haR)
      have habs : |2 ^ W * 2 ^ P.l * (a : ℝ) * γ| ≤ 1 / 2 := by
        rw [abs_mul, abs_of_pos ha0]
        have h1 : (2 : ℝ) ^ W * 2 ^ P.l ≤ 2 ^ W * 2 ^ W :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (hl.trans hW1)) (by positivity)
        have h2 : (a : ℝ) ≤ 2 * 2 ^ ((P.E + 1) * W + P.F) := by linarith
        have h3 : |γ| ≤ 2 ^ P.F * (2 ^ (5 * W + 3) / 2 ^ (P.Γ * W)) :=
          hup.trans (hsumH.trans (mul_le_mul_of_nonneg_right hNo4 (by positivity)))
        calc 2 ^ W * 2 ^ P.l * (a : ℝ) * |γ|
            ≤ 2 ^ W * 2 ^ W * (2 * 2 ^ ((P.E + 1) * W + P.F)) *
                (2 ^ P.F * (2 ^ (5 * W + 3) / 2 ^ (P.Γ * W))) :=
              mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) h3 (abs_nonneg _)
                (by positivity)
          _ = 2 ^ (W + W + 1 + ((P.E + 1) * W + P.F) + P.F + (5 * W + 3)) / 2 ^ (P.Γ * W) := by
              generalize (P.E + 1) * W + P.F = X1
              generalize 5 * W + 3 = X2
              generalize P.Γ * W = G0
              rw [pow_add, pow_add, pow_add, pow_add, pow_add, pow_one]; ring
          _ ≤ 1 / 2 := by
              have hexp : W + W + 1 + ((P.E + 1) * W + P.F) + P.F + (5 * W + 3) + 1 ≤ P.Γ * W := by
                have h0 : (P.E + P.X + 10) * W ≤ P.Γ * W := Nat.mul_le_mul_right _ hΓ
                have e1 : (P.E + P.X + 10) * W = P.E * W + P.X * W + 10 * W := by ring
                have e2 : (P.E + 1) * W = P.E * W + W := by ring
                have e4 : P.X * 4 ≤ P.X * W := Nat.mul_le_mul_left _ (by omega)
                have e5 : P.X = 3 * P.No + 20 := rfl
                have e6 : P.F = 4 * P.No + 16 := rfl
                omega
              generalize W + W + 1 + ((P.E + 1) * W + P.F) + P.F + (5 * W + 3) = Y at hexp ⊢
              generalize P.Γ * W = G0 at hexp ⊢
              rw [div_le_div_iff₀ (by positivity) (by norm_num), one_mul, ← pow_succ]
              exact pow_le_pow_right₀ (by norm_num) hexp
      refine le_trans ?_ (abs_le_distInt habs)
      -- lower bound
      rw [abs_mul, abs_of_pos ha0]
      have hLpos : (0 : ℝ) < Lpmin := by
        have : 0 < Lpmin := lt_of_lt_of_le (by positivity) hLpmin; exact_mod_cast this
      calc (2 : ℝ) ^ (P.X * W) / Lpmin ≤ 2 ^ W * 2 ^ P.l * A * (1 / 2 ^ (qmax + 1)) := by
            rw [div_le_iff₀ hLpos]
            have key : 2 ^ (P.X * W + (qmax + 1)) ≤ Lpmin * A * 2 ^ P.l := by
              have h4' : 2 ^ (P.n + P.F) * 2 ^ ((P.E + P.X) * W) ≤
                  Lpmin * A * 2 ^ P.l * 2 ^ ((P.Γ - P.E - P.X - 2) * P.W₀) *
                    2 ^ ((P.E + P.X) * W) := Nat.mul_le_mul_right _ h4
              rw [← pow_add, mul_assoc _ (2 ^ ((P.Γ - P.E - P.X - 2) * P.W₀)), ← pow_add] at h4'
              have hle : (P.Γ - P.E - P.X - 2) * P.W₀ + (P.E + P.X) * W ≤ P.Γ * W := by
                have h1 : (P.Γ - P.E - P.X - 2) * P.W₀ ≤ (P.Γ - P.E - P.X - 2) * W :=
                  Nat.mul_le_mul_left _ hW1
                have h2 : (P.Γ - P.E - P.X - 2) * W + (P.E + P.X) * W ≤ P.Γ * W := by
                  rw [← add_mul]; exact Nat.mul_le_mul_right _ (by omega)
                omega
              have h5 := h4'.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hle))
              have h6 : 2 ^ (P.X * W + (qmax + 1)) * 2 ^ (P.Γ * W) ≤
                  2 ^ (P.n + P.F + (P.E + P.X) * W) := by
                rw [← pow_add]; apply Nat.pow_le_pow_right (by norm_num)
                rw [add_mul]; omega
              exact Nat.le_of_mul_le_mul_right (h6.trans h5) (by positivity)
            have key' : (2 : ℝ) ^ (P.X * W) * 2 ^ (qmax + 1) ≤ Lpmin * A * 2 ^ P.l := by
              rw [← pow_add]; exact_mod_cast key
            have hq0 : (0 : ℝ) < 2 ^ (qmax + 1) := by positivity
            rw [show (2 : ℝ) ^ W * 2 ^ P.l * (A : ℝ) * (1 / 2 ^ (qmax + 1)) * Lpmin =
              (Lpmin * A * 2 ^ P.l) * 2 ^ W / 2 ^ (qmax + 1) by ring, le_div_iff₀ hq0]
            calc (2 : ℝ) ^ (P.X * W) * 2 ^ (qmax + 1) ≤ Lpmin * A * 2 ^ P.l := key'
              _ ≤ Lpmin * A * 2 ^ P.l * 2 ^ W :=
                le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))
        _ ≤ 2 ^ W * 2 ^ P.l * a * |γ| :=
            mul_le_mul (mul_le_mul_of_nonneg_left haR (by positivity)) hlow (by positivity)
              (by positivity)
    rw [hempty, card_empty, Nat.cast_zero]; positivity

open Classical in
/-- **Bad rows (union over configurations without second-word blocks).** -/
theorem bad_rows_card (P : ColGeom)
    (hΓ : P.E + P.X + 10 ≤ P.Γ) (hW₀ : 4 ≤ P.W₀) (hW₀b : 2 * (P.No + 4) ≤ 2 ^ P.W₀)
    (hl : P.l ≤ P.W₀) (hn : P.Γ * P.Wmax < P.n) {A : ℕ} (hA1 : 1 ≤ A)
    {Lpmin : ℕ} (hLpmin : 2 ^ ((P.E + P.X + 1) * P.Wmax + P.F + 1) ≤ Lpmin)
    (h4 : 2 ^ (P.n + P.F) ≤ Lpmin * A * 2 ^ P.l * 2 ^ ((P.Γ - P.E - P.X - 2) * P.W₀)) :
    ((((Ico A (2 * A)).filter (fun a : ℕ =>
        ∃ Obs : Bool → Finset (Fin P.b), (Obs true).card + (Obs false).card ≤ P.No ∧
          Obs false = ∅ ∧
          ¬ (chosenSys P Obs).good (fun _ => a) (goodLevel P Obs Lpmin))).card : ℕ) : ℝ) ≤
      4 ^ P.b * (6 * A * ((P.No + 4) * 2 ^ (P.F + 3) + 3) / 2 ^ P.W₀) := by
  set S := Ico A (2 * A)
  have hsub : S.filter (fun a : ℕ =>
        ∃ Obs : Bool → Finset (Fin P.b), (Obs true).card + (Obs false).card ≤ P.No ∧
          Obs false = ∅ ∧ ¬ (chosenSys P Obs).good (fun _ => a) (goodLevel P Obs Lpmin)) ⊆
      (univ : Finset (Bool → Finset (Fin P.b))).biUnion (fun Obs =>
        if (Obs true).card + (Obs false).card ≤ P.No ∧ Obs false = ∅ then
          S.filter (fun a : ℕ => ¬ (chosenSys P Obs).good (fun _ => a) (goodLevel P Obs Lpmin))
        else ∅) := by
    intro a ha
    obtain ⟨hmem, Obs, hObs, hO, hbad⟩ := mem_filter.1 ha
    exact mem_biUnion.2 ⟨Obs, mem_univ _, by rw [if_pos ⟨hObs, hO⟩]; exact mem_filter.2 ⟨hmem, hbad⟩⟩
  refine (Nat.cast_le.2 ((card_le_card hsub).trans card_biUnion_le)).trans ?_
  push_cast
  calc ∑ Obs : Bool → Finset (Fin P.b), (((if (Obs true).card + (Obs false).card ≤ P.No ∧
          Obs false = ∅ then
          S.filter (fun a : ℕ => ¬ (chosenSys P Obs).good (fun _ => a) (goodLevel P Obs Lpmin))
        else ∅).card : ℕ) : ℝ)
      ≤ ∑ _Obs : Bool → Finset (Fin P.b), 6 * (A : ℝ) * ((P.No + 4) * 2 ^ (P.F + 3) + 3) /
          2 ^ P.W₀ := by
        refine sum_le_sum fun Obs _ => ?_
        split_ifs with h
        · exact row_count_cfg P Obs h.1 h.2 hΓ hW₀ hW₀b hl hn hA1 hLpmin h4
        · simp; positivity
    _ = 4 ^ P.b * (6 * A * ((P.No + 4) * 2 ^ (P.F + 3) + 3) / 2 ^ P.W₀) := by
        rw [sum_const, card_univ, card_obs, nsmul_eq_mul]; push_cast; ring

end

end ColumnCS
