import Mathlib
import DigitSums.H1A.ColumnFinal

/-!
# Rows of the Vaughan sums (`ColumnFinalRows`, step G9a)

The fixed data of one instance of `prop:sampler` (block geometry, decomposition of `E`, and the
parameter inequalities used by the counting lemmas) are bundled in `ColSetting`.  For a dyadic row
block `[2^i, 2^{i+1})` the short-piece threshold is `Lp i = 2^{λ_i}`.
-/

namespace ColumnCS

open Finset DigitSums.H1A.Spec DigitSums.H1A.InternalSpecs D40dSampler
open scoped BigOperators ComplexConjugate

noncomputable section

/-- The fixed data of one instance. -/
structure ColSetting where
  P : ColGeom
  D : ℕ
  S : ℕ
  κ : ℝ
  u : ℝ
  M : ℝ
  M0 : ℝ
  E : ℕ → ℂ
  hdisj : ∀ j j', j ≠ j' → P.lo j < P.hi j → P.lo j' < P.hi j' →
    P.hi j ≤ P.lo j' ∨ P.hi j' ≤ P.lo j
  hΓ : P.E + P.X + 10 ≤ P.Γ
  hW₀4 : 4 ≤ P.W₀
  hW₀b : 2 * (P.No + 4) ≤ 2 ^ P.W₀
  hlW : P.l ≤ P.W₀
  hn : P.Γ * P.Wmax < P.n
  hl1 : 1 ≤ P.l
  hln : P.l ≤ P.n
  hD : 1 ≤ D
  hNo : 2 * D ≤ P.No
  hM : 0 ≤ M
  hM0 : 0 ≤ M0
  hu0 : 0 ≤ u
  hdec : DistDecomp P D S κ u M E
  hE : ∀ m ∈ range (2 ^ P.n), m % 2 = 1 → ‖E m‖ ≤ M0
  hpos : ∀ j, P.lo j < P.hi j → κ * (P.n : ℝ) ≤ P.lo j → (P.hi j : ℝ) ≤ (1 - κ) * P.n →
    P.l + P.Wmax < P.lo j ∧ P.hi j + P.Wmax < P.n
  hδ : 2 * (((S + 2 * D : ℕ) : ℝ) * opDelta P) ≤ 1

namespace ColSetting

variable (Q : ColSetting)

lemma hΓ6 : 6 ≤ Q.P.Γ := by have := Q.hΓ; omega

/-- Base exponent of the short-piece threshold. -/
def Lam0 : ℕ := (Q.P.E + Q.P.X + 1) * Q.P.Wmax + Q.P.F + 1

/-- Exponent of the short-piece threshold of the row block `[2^i, 2^{i+1})`. -/
def lam (i : ℕ) : ℕ :=
  max (Q.P.n + Q.P.F + 1 - (Q.P.Γ - Q.P.E - Q.P.X - 2) * Q.P.W₀ - i - Q.P.l) Q.Lam0

/-- Short-piece threshold of the row block `[2^i, 2^{i+1})`. -/
def Lp (i : ℕ) : ℕ := 2 ^ Q.lam i

/-- The per-unit-length bound of long pieces. -/
def Bp : ℝ := colMass Q.P.b Q.P.n (Q.S + 2 * Q.D) *
  (Q.u + (2 * (((Q.S + 2 * Q.D : ℕ) : ℝ) * opDelta Q.P)) ^ ((1 : ℝ) / (2 : ℝ) ^ (Q.S + 2 * Q.D)))

lemma Bp_nonneg : 0 ≤ Q.Bp := by
  unfold Bp
  have : 0 < opDelta Q.P := by unfold opDelta; positivity
  exact mul_nonneg (colMass_nonneg (by have := Q.hD; omega)) (add_nonneg Q.hu0 (by positivity))

/-- Good rows of block `i`. -/
def goodRow (i a : ℕ) : Prop :=
  ∀ Obs : Bool → Finset (Fin Q.P.b), (Obs true).card + (Obs false).card ≤ Q.P.No →
    Obs false = ∅ → (chosenSys Q.P Obs).good (fun _ => a) (goodLevel Q.P Obs (Q.Lp i))

/-- Good row pairs of block `i`. -/
def goodPair (i a a' : ℕ) : Prop :=
  ∀ Obs : Bool → Finset (Fin Q.P.b), (Obs true).card + (Obs false).card ≤ Q.P.No →
    (chosenSys Q.P Obs).good (pairSlope a a') (goodLevel Q.P Obs (Q.Lp i))

/-- The constant of the exceptional counts. -/
def C1 : ℝ := ((Q.P.No : ℝ) + 4) * 2 ^ (Q.P.F + 3) + 3

lemma Lp_ge (i : ℕ) : 2 ^ (4 * Q.P.Wmax + 1) ≤ Q.Lp i := by
  unfold Lp lam Lam0
  apply Nat.pow_le_pow_right (by norm_num)
  have : 4 * Q.P.Wmax ≤ (Q.P.E + Q.P.X + 1) * Q.P.Wmax :=
    Nat.mul_le_mul_right _ (by unfold ColGeom.E; omega)
  omega

lemma Lp_ge' (i : ℕ) : 2 ^ ((Q.P.E + Q.P.X + 1) * Q.P.Wmax + Q.P.F + 1) ≤ Q.Lp i := by
  unfold Lp lam Lam0
  exact Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)

lemma h4 (i : ℕ) : 2 ^ (Q.P.n + Q.P.F) ≤
    Q.Lp i * 2 ^ i * 2 ^ Q.P.l * 2 ^ ((Q.P.Γ - Q.P.E - Q.P.X - 2) * Q.P.W₀) := by
  unfold Lp lam
  rw [← pow_add, ← pow_add, ← pow_add]
  apply Nat.pow_le_pow_right (by norm_num)
  have := le_max_left (Q.P.n + Q.P.F + 1 - (Q.P.Γ - Q.P.E - Q.P.X - 2) * Q.P.W₀ - i - Q.P.l)
    Q.Lam0
  omega

/-- The short-piece loss of a row block. -/
lemma loss (i : ℕ) (hi : i + 3 * Q.P.l + Q.Lam0 + Q.P.W₀ ≤ Q.P.n) :
    ((2 ^ i * 2 ^ (3 * Q.P.l) * Q.Lp i : ℕ) : ℝ) ≤ 2 ^ (Q.P.F + 1) * 2 ^ Q.P.n / 2 ^ Q.P.W₀ := by
  rw [le_div_iff₀ (by positivity)]
  have hk : 3 * Q.P.W₀ ≤ (Q.P.Γ - Q.P.E - Q.P.X - 2) * Q.P.W₀ :=
    Nat.mul_le_mul_right _ (by have := Q.hΓ; omega)
  have hlW := Q.hlW
  have key : i + 3 * Q.P.l + Q.lam i + Q.P.W₀ ≤ Q.P.F + 1 + Q.P.n := by
    unfold lam
    rcases le_total (Q.P.n + Q.P.F + 1 - (Q.P.Γ - Q.P.E - Q.P.X - 2) * Q.P.W₀ - i - Q.P.l)
      Q.Lam0 with h | h
    · rw [max_eq_right h]; omega
    · rw [max_eq_left h]; omega
  have : (2 : ℝ) ^ (i + 3 * Q.P.l + Q.lam i + Q.P.W₀) ≤ 2 ^ (Q.P.F + 1 + Q.P.n) :=
    pow_le_pow_right₀ (by norm_num) key
  unfold Lp
  push_cast
  rw [pow_add, pow_add, pow_add, pow_add] at this
  linarith

open Classical in
/-- Number of bad rows of a block. -/
lemma bad_rows (i : ℕ) :
    ((((Ico (2 ^ i) (2 * 2 ^ i)).filter (fun a => ¬ Q.goodRow i a)).card : ℕ) : ℝ) ≤
      4 ^ Q.P.b * (6 * 2 ^ i * Q.C1 / 2 ^ Q.P.W₀) := by
  classical
  have h := bad_rows_card Q.P Q.hΓ Q.hW₀4 Q.hW₀b Q.hlW Q.hn (A := 2 ^ i) (Nat.one_le_two_pow)
    (Q.Lp_ge' i) (Q.h4 i)
  have e : (Ico (2 ^ i) (2 * 2 ^ i)).filter (fun a => ¬ Q.goodRow i a) =
      (Ico (2 ^ i) (2 * 2 ^ i)).filter (fun a : ℕ =>
        ∃ Obs : Bool → Finset (Fin Q.P.b), (Obs true).card + (Obs false).card ≤ Q.P.No ∧
          Obs false = ∅ ∧ ¬ (chosenSys Q.P Obs).good (fun _ => a) (goodLevel Q.P Obs (Q.Lp i))) := by
    refine filter_congr fun a _ => ?_
    unfold goodRow; push Not; rfl
  rw [e]; unfold C1; push_cast at h ⊢; exact h

open Classical in
/-- Number of bad row pairs of a block. -/
lemma bad_pairs (i : ℕ) (hA : 2 ^ ((Q.P.E + 1) * Q.P.Wmax + Q.P.F) ≤ 2 ^ i) :
    ((((Ico (2 ^ i) (2 * 2 ^ i) ×ˢ Ico (2 ^ i) (2 * 2 ^ i)).filter
        (fun p : ℕ × ℕ => ¬ Q.goodPair i p.1 p.2)).card : ℕ) : ℝ) ≤
      4 ^ Q.P.b * (6 * (2 ^ i) ^ 2 * Q.C1 / 2 ^ Q.P.W₀) := by
  classical
  have h := bad_pairs_card Q.P Q.hΓ Q.hW₀4 Q.hW₀b Q.hlW Q.hn (A := 2 ^ i) Nat.one_le_two_pow hA
    (Q.Lp_ge' i) (Q.h4 i)
  have e : (Ico (2 ^ i) (2 * 2 ^ i) ×ˢ Ico (2 ^ i) (2 * 2 ^ i)).filter
        (fun p : ℕ × ℕ => ¬ Q.goodPair i p.1 p.2) =
      (Ico (2 ^ i) (2 * 2 ^ i) ×ˢ Ico (2 ^ i) (2 * 2 ^ i)).filter (fun aa : ℕ × ℕ =>
        ∃ Obs : Bool → Finset (Fin Q.P.b), (Obs true).card + (Obs false).card ≤ Q.P.No ∧
          ¬ (chosenSys Q.P Obs).good (pairSlope aa.1 aa.2) (goodLevel Q.P Obs (Q.Lp i))) := by
    refine filter_congr fun a _ => ?_
    unfold goodPair; push Not; rfl
  rw [e]; unfold C1; push_cast at h ⊢; exact h

end ColSetting

/-! ## One row -/

/-- The column of row `a`. -/
def col (n L U a : ℕ) : Finset ℕ := (Icc 1 (2 ^ n)).filter (fun b => a * b ∈ oddSet n L U)

lemma cdiv_real_le (x a : ℕ) (ha : 0 < a) : ((cdiv x a : ℕ) : ℝ) ≤ (x : ℝ) / a + 1 := by
  unfold cdiv
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have h1 : ((x + a - 1) / a : ℕ) * a ≤ x + a - 1 := Nat.div_mul_le_self _ _
  have h2 : (((x + a - 1) / a : ℕ) : ℝ) * a ≤ x + a := by
    have : ((x + a - 1) / a : ℕ) * a ≤ x + a := by omega
    exact_mod_cast this
  rw [div_add_one haR.ne', le_div_iff₀ haR]; exact h2

lemma col_filter (n L U a c : ℕ) (ha : a % 2 = 1) :
    (col n L U a).filter (fun b => c < b) =
      (Ico (max (max 1 (cdiv L a)) (c + 1)) (cdiv (min U (2 ^ n)) a)).filter
        (fun b => b % 2 = 1) := by
  unfold col; rw [typeI_column_set n L U a ha]
  ext b; simp only [mem_filter, mem_Ico, max_le_iff]; omega

lemma col_sub (n L U a : ℕ) (ha : 0 < a) : col n L U a ⊆ Ico 1 (cdiv (2 ^ n) a) := by
  intro b hb
  simp only [col, oddSet, mem_filter, mem_Icc, mem_range] at hb
  rw [mem_Ico, lt_cdiv_iff ha]; exact ⟨hb.1.1, hb.2.1⟩

lemma col_card (n L U a : ℕ) (ha : 0 < a) :
    (((col n L U a).card : ℕ) : ℝ) ≤ (2 : ℝ) ^ n / a + 1 := by
  have h := card_le_card (col_sub n L U a ha)
  rw [Nat.card_Ico] at h
  have := cdiv_real_le (2 ^ n) a ha
  push_cast at this
  have h' : (((col n L U a).card : ℕ) : ℝ) ≤ ((cdiv (2 ^ n) a : ℕ) : ℝ) := by
    exact_mod_cast h.trans (Nat.sub_le _ _)
  linarith

lemma col_mem (n L U a : ℕ) {b : ℕ} (hb : b ∈ col n L U a) :
    1 ≤ b ∧ b ≤ 2 ^ n ∧ a * b < 2 ^ n ∧ (a * b) % 2 = 1 := by
  simp only [col, oddSet, mem_filter, mem_Icc, mem_range] at hb
  exact ⟨hb.1.1, hb.1.2, hb.2.1, hb.2.2.2.2⟩

namespace ColSetting

variable (Q : ColSetting)

/-- A good row: the prefix-restricted column sums. -/
lemma row_prefix (i a : ℕ) (ha : a % 2 = 1) (hal : a * 2 ^ Q.P.l ≤ 2 ^ Q.P.n)
    (hgood : Q.goodRow i a) (L U c : ℕ) :
    ‖∑ b ∈ (col Q.P.n L U a).filter (fun b => c < b), Q.E (a * b)‖ ≤
      ((2 : ℝ) ^ Q.P.n / a + 1) * (Q.M * Q.Bp) + 2 ^ (3 * Q.P.l) * (Q.Lp i : ℝ) * Q.M0 := by
  have ha0 : 0 < a := by omega
  rw [col_filter _ _ _ _ _ ha]
  set lo := max (max 1 (cdiv L a)) (c + 1)
  set hi := cdiv (min U (2 ^ Q.P.n)) a
  have hJ : ∀ v ∈ Ico lo hi, a * v < 2 ^ Q.P.n := by
    intro v hv
    have := (lt_cdiv_iff ha0).1 (mem_Ico.1 hv).2
    exact lt_of_lt_of_le this (min_le_right _ _)
  have h := row_bound Q.P Q.hdisj Q.hΓ6 Q.hW₀4 Q.hl1 Q.hln Q.D Q.S Q.hD Q.hNo Q.κ Q.u Q.M Q.M0
    Q.hM Q.hM0 Q.hu0 Q.E Q.hdec Q.hE Q.hpos a ha hal lo hi hJ (Q.Lp i) (Q.Lp_ge i) hgood Q.hδ
  refine h.trans (add_le_add ?_ le_rfl)
  have hBp := Q.Bp_nonneg
  have hlen : ((hi - lo : ℕ) : ℝ) ≤ (2 : ℝ) ^ Q.P.n / a + 1 := by
    have h1 : ((hi - lo : ℕ) : ℝ) ≤ ((cdiv (2 ^ Q.P.n) a : ℕ) : ℝ) := by
      have : hi ≤ cdiv (2 ^ Q.P.n) a := by
        show cdiv (min U (2 ^ Q.P.n)) a ≤ cdiv (2 ^ Q.P.n) a
        unfold cdiv
        exact Nat.div_le_div_right (by have := min_le_right U (2 ^ Q.P.n); omega)
      exact_mod_cast (Nat.sub_le _ _).trans this
    have := cdiv_real_le (2 ^ Q.P.n) a ha0
    push_cast at this; linarith
  unfold Bp at hBp
  exact mul_le_mul_of_nonneg_right hlen (mul_nonneg Q.hM hBp)

/-- A good row, weight `1`. -/
lemma row_one (i a : ℕ) (ha : a % 2 = 1) (hal : a * 2 ^ Q.P.l ≤ 2 ^ Q.P.n)
    (hgood : Q.goodRow i a) (L U : ℕ) :
    ‖∑ b ∈ col Q.P.n L U a, (((ArithmeticFunction.zeta : ArithmeticFunction ℝ) b : ℝ) : ℂ) *
        Q.E (a * b)‖ ≤
      Q.P.n * (((2 : ℝ) ^ Q.P.n / a + 1) * (Q.M * Q.Bp) +
        2 ^ (3 * Q.P.l) * (Q.Lp i : ℝ) * Q.M0) := by
  have e : ∑ b ∈ col Q.P.n L U a, (((ArithmeticFunction.zeta : ArithmeticFunction ℝ) b : ℝ) : ℂ) *
        Q.E (a * b) = ∑ b ∈ (col Q.P.n L U a).filter (fun b => 0 < b), Q.E (a * b) := by
    have hf : (col Q.P.n L U a).filter (fun b => 0 < b) = col Q.P.n L U a :=
      filter_true_of_mem fun b hb => by have := (col_mem _ _ _ _ hb).1; omega
    rw [hf]
    refine sum_congr rfl fun b hb => ?_
    have hb1 := (col_mem _ _ _ _ hb).1
    rw [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply, if_neg (by omega)]
    simp
  rw [e]
  have h := Q.row_prefix i a ha hal hgood L U 0
  have h0 : 0 ≤ ((2 : ℝ) ^ Q.P.n / a + 1) * (Q.M * Q.Bp) + 2 ^ (3 * Q.P.l) * (Q.Lp i : ℝ) * Q.M0 :=
    le_trans (norm_nonneg _) h
  have hn1 : (1 : ℝ) ≤ Q.P.n := by have := Q.hl1; have := Q.hln; exact_mod_cast (by omega : 1 ≤ Q.P.n)
  nlinarith

/-- A good row, weight `log`. -/
lemma row_log (i a : ℕ) (ha : a % 2 = 1) (hal : a * 2 ^ Q.P.l ≤ 2 ^ Q.P.n)
    (hgood : Q.goodRow i a) (L U : ℕ) :
    ‖∑ b ∈ col Q.P.n L U a, ((ArithmeticFunction.log b : ℝ) : ℂ) * Q.E (a * b)‖ ≤
      Q.P.n * (((2 : ℝ) ^ Q.P.n / a + 1) * (Q.M * Q.Bp) +
        2 ^ (3 * Q.P.l) * (Q.Lp i : ℝ) * Q.M0) := by
  have e : ∑ b ∈ col Q.P.n L U a, ((ArithmeticFunction.log b : ℝ) : ℂ) * Q.E (a * b) =
      ∑ b ∈ col Q.P.n L U a, ((Real.log b : ℝ) : ℂ) * Q.E (a * b) := by
    refine sum_congr rfl fun b _ => ?_; rw [ArithmeticFunction.log_apply]
  rw [e]
  have hT : ∀ b ∈ col Q.P.n L U a, 1 ≤ b ∧ b < 2 ^ Q.P.n := by
    intro b hb
    obtain ⟨h1, _, h3, _⟩ := col_mem _ _ _ _ hb
    exact ⟨h1, lt_of_le_of_lt (Nat.le_mul_of_pos_left b (by omega)) h3⟩
  have h := log_weight_bound (col Q.P.n L U a) (2 ^ Q.P.n) hT (fun b => Q.E (a * b)) _
    (Q.row_prefix i a ha hal hgood L U)
  refine h.trans ?_
  have h0 : 0 ≤ ((2 : ℝ) ^ Q.P.n / a + 1) * (Q.M * Q.Bp) + 2 ^ (3 * Q.P.l) * (Q.Lp i : ℝ) * Q.M0 :=
    le_trans (norm_nonneg _) (Q.row_prefix i a ha hal hgood L U 0)
  have hlog : Real.log ((2 ^ Q.P.n : ℕ) : ℝ) ≤ Q.P.n := by
    push_cast; rw [Real.log_pow]
    have := Real.log_two_lt_d9
    have : (0 : ℝ) ≤ Q.P.n := by positivity
    nlinarith
  exact mul_le_mul_of_nonneg_right hlog h0

/-- Any row: the trivial bound, for weights bounded by `n` on the column. -/
lemma row_trivial (a : ℕ) (ha : 0 < a) (L U : ℕ) (w : ℕ → ℝ)
    (hw : ∀ b ∈ col Q.P.n L U a, |w b| ≤ Q.P.n) :
    ‖∑ b ∈ col Q.P.n L U a, ((w b : ℝ) : ℂ) * Q.E (a * b)‖ ≤
      Q.P.n * (((2 : ℝ) ^ Q.P.n / a + 1) * Q.M0) := by
  refine (norm_sum_le _ _).trans ?_
  calc ∑ b ∈ col Q.P.n L U a, ‖((w b : ℝ) : ℂ) * Q.E (a * b)‖
      ≤ ∑ _b ∈ col Q.P.n L U a, (Q.P.n : ℝ) * Q.M0 := by
        refine sum_le_sum fun b hb => ?_
        obtain ⟨_, _, h3, h4⟩ := col_mem _ _ _ _ hb
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul (hw b hb) (Q.hE _ (mem_range.2 h3) h4) (norm_nonneg _) (by positivity)
    _ = ((col Q.P.n L U a).card : ℝ) * (Q.P.n * Q.M0) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ((2 : ℝ) ^ Q.P.n / a + 1) * (Q.P.n * Q.M0) :=
        mul_le_mul_of_nonneg_right (col_card _ _ _ _ ha) (mul_nonneg (by positivity) Q.hM0)
    _ = _ := by ring

end ColSetting

end

end ColumnCS
