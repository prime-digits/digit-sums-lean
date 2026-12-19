import Mathlib
import DigitSums.H1A.ColumnVaughan
import DigitSums.H1A.VaughanTypeII
import DigitSums.H1A.DivisorMoment

/-!
# Two slopes and bilinear sums (`ColumnFinal`, step G8)

Paper 1 v4.3 `prop:sampler`, proof, l. 427: "for two rows apply Cauchy–Schwarz in the column,
expand over `(a,a')` at mass `M²` (`≤ S` tables), bound exceptional pairs and short pieces by
`M₀²`, and take square roots."

* `bilinear_exceptional`: Cauchy–Schwarz in the column with a set of exceptional row pairs.
-/

namespace ColumnCS

open Finset DigitSums.H1A.Spec DigitSums.H1A.InternalSpecs D40dSampler
open scoped BigOperators ComplexConjugate

noncomputable section

lemma sum_pairs_sqrt {R : Finset ℕ} (α : ℕ → ℂ) (Bad : Finset (ℕ × ℕ)) (hBad : Bad ⊆ R ×ˢ R) :
    ∑ p ∈ Bad, ‖α p.1‖ * ‖α p.2‖ ≤ Real.sqrt Bad.card * ∑ r ∈ R, ‖α r‖ ^ 2 := by
  have hcs : (∑ p ∈ Bad, ‖α p.1‖ * ‖α p.2‖) ^ 2 ≤
      Bad.card * ∑ p ∈ Bad, (‖α p.1‖ * ‖α p.2‖) ^ 2 := sq_sum_le_card_mul_sum_sq
  have hsub : ∑ p ∈ Bad, (‖α p.1‖ * ‖α p.2‖) ^ 2 ≤ (∑ r ∈ R, ‖α r‖ ^ 2) ^ 2 := by
    calc ∑ p ∈ Bad, (‖α p.1‖ * ‖α p.2‖) ^ 2 ≤ ∑ p ∈ R ×ˢ R, (‖α p.1‖ * ‖α p.2‖) ^ 2 :=
          sum_le_sum_of_subset_of_nonneg hBad fun _ _ _ => sq_nonneg _
      _ = (∑ r ∈ R, ‖α r‖ ^ 2) ^ 2 := by
          rw [sum_product, sq, sum_mul_sum]
          refine sum_congr rfl fun r _ => sum_congr rfl fun r' _ => ?_; ring
  have h0 : 0 ≤ ∑ p ∈ Bad, ‖α p.1‖ * ‖α p.2‖ := sum_nonneg fun _ _ => by positivity
  have h1 : 0 ≤ ∑ r ∈ R, ‖α r‖ ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  rw [← Real.sqrt_sq h0, ← Real.sqrt_sq h1, ← Real.sqrt_mul (by positivity)]
  apply Real.sqrt_le_sqrt
  calc _ ≤ Bad.card * ∑ p ∈ Bad, (‖α p.1‖ * ‖α p.2‖) ^ 2 := hcs
    _ ≤ Bad.card * (∑ r ∈ R, ‖α r‖ ^ 2) ^ 2 := by gcongr

/-- **Cauchy–Schwarz in the column with exceptional row pairs.** -/
theorem bilinear_exceptional (R C : Finset ℕ) (α β : ℕ → ℂ) (F : ℕ → ℕ → ℂ)
    (Bad : Finset (ℕ × ℕ)) (hBad : Bad ⊆ R ×ˢ R) (Bg Bb : ℝ) (hBg : 0 ≤ Bg) (hBb : 0 ≤ Bb)
    (hgood : ∀ r ∈ R, ∀ r' ∈ R, (r, r') ∉ Bad → ‖∑ c ∈ C, F r c * conj (F r' c)‖ ≤ Bg)
    (hbad : ∀ p ∈ Bad, ‖∑ c ∈ C, F p.1 c * conj (F p.2 c)‖ ≤ Bb) :
    ‖∑ r ∈ R, ∑ c ∈ C, α r * β c * F r c‖ ^ 2 ≤
      (∑ c ∈ C, ‖β c‖ ^ 2) * ((∑ r ∈ R, ‖α r‖) ^ 2 * Bg +
        Real.sqrt Bad.card * (∑ r ∈ R, ‖α r‖ ^ 2) * Bb) := by
  classical
  have e : ∑ r ∈ R, ∑ c ∈ C, α r * β c * F r c =
      ∑ c ∈ C, β c * ∑ r ∈ R, α r * F r c := by
    rw [sum_comm]; refine sum_congr rfl fun c _ => ?_
    rw [mul_sum]; refine sum_congr rfl fun r _ => ?_; ring
  rw [e]
  have h1 := H1AVaughan.typeII_cauchy_schwarz C (fun _ => R) β (fun c r => α r * F r c)
  have h2 := H1AVaughan.typeII_correlation C R α (fun c r => F r c)
  refine h1.trans (mul_le_mul_of_nonneg_left (h2.trans ?_) (sum_nonneg fun _ _ => sq_nonneg _))
  -- split good and bad pairs
  have hsplit : ∑ r ∈ R, ∑ r' ∈ R, ‖α r‖ * ‖α r'‖ * ‖∑ c ∈ C, F r c * conj (F r' c)‖ ≤
      ∑ p ∈ R ×ˢ R, ‖α p.1‖ * ‖α p.2‖ * Bg + ∑ p ∈ Bad, ‖α p.1‖ * ‖α p.2‖ * Bb := by
    rw [← sum_product (f := fun p : ℕ × ℕ =>
      ‖α p.1‖ * ‖α p.2‖ * ‖∑ c ∈ C, F p.1 c * conj (F p.2 c)‖)]
    rw [← sum_filter_add_sum_filter_not (R ×ˢ R) (fun p => p ∈ Bad)]
    have hfb : (R ×ˢ R).filter (fun p => p ∈ Bad) = Bad := by
      ext p; simp only [mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hBad h, h⟩⟩
    rw [hfb, add_comm]
    apply add_le_add
    · calc ∑ p ∈ (R ×ˢ R).filter (fun p => p ∉ Bad), ‖α p.1‖ * ‖α p.2‖ *
            ‖∑ c ∈ C, F p.1 c * conj (F p.2 c)‖
          ≤ ∑ p ∈ (R ×ˢ R).filter (fun p => p ∉ Bad), ‖α p.1‖ * ‖α p.2‖ * Bg := by
            refine sum_le_sum fun p hp => ?_
            obtain ⟨hpR, hpB⟩ := mem_filter.1 hp
            obtain ⟨h1, h2⟩ := mem_product.1 hpR
            exact mul_le_mul_of_nonneg_left (hgood _ h1 _ h2 hpB) (by positivity)
        _ ≤ ∑ p ∈ R ×ˢ R, ‖α p.1‖ * ‖α p.2‖ * Bg :=
            sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
    · exact sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (hbad p hp) (by positivity)
  refine hsplit.trans (add_le_add (le_of_eq ?_) ?_)
  · rw [← sum_mul, sum_product, sq, sum_mul_sum]
  · rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (sum_pairs_sqrt α Bad hBad) hBb

/-! ## Ceiling division and column sets -/

/-- Ceiling division. -/
def cdiv (x r : ℕ) : ℕ := (x + r - 1) / r

lemma cdiv_le_iff {x r c : ℕ} (hr : 0 < r) : cdiv x r ≤ c ↔ x ≤ r * c := by
  unfold cdiv
  rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hr, Nat.succ_mul]
  constructor
  · intro h; have : x ≤ c * r := by omega
    linarith [mul_comm r c]
  · intro h; have : x ≤ c * r := by linarith [mul_comm r c]
    omega

lemma lt_cdiv_iff {x r c : ℕ} (hr : 0 < r) : c < cdiv x r ↔ r * c < x := by
  rw [← not_le, cdiv_le_iff hr, not_le]

/-- The odd-integer target set of `prop:sampler`. -/
def oddSet (n L U : ℕ) : Finset ℕ :=
  (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U ∧ m % 2 = 1)

/-- The column of an odd row in the target set. -/
lemma typeI_column_set (n L U a : ℕ) (ha : a % 2 = 1) :
    (Icc 1 (2 ^ n)).filter (fun b => a * b ∈ oddSet n L U) =
      (Ico (max 1 (cdiv L a)) (cdiv (min U (2 ^ n)) a)).filter (fun b => b % 2 = 1) := by
  have ha0 : 0 < a := by omega
  ext b
  simp only [oddSet, mem_filter, mem_Icc, mem_range, mem_Ico, max_le_iff]
  rw [lt_cdiv_iff ha0, show (1 ≤ b) = (1 ≤ b) from rfl]
  constructor
  · rintro ⟨⟨hb1, hbN⟩, h1, h2, h3, h4⟩
    refine ⟨⟨⟨hb1, (cdiv_le_iff ha0).2 h2⟩, lt_min h3 h1⟩, ?_⟩
    rw [Nat.mul_mod, ha, one_mul, Nat.mod_mod] at h4; exact h4
  · rintro ⟨⟨⟨hb1, hL⟩, hU⟩, hodd⟩
    have hU1 := lt_of_lt_of_le hU (min_le_left _ _)
    have hU2 := lt_of_lt_of_le hU (min_le_right _ _)
    refine ⟨⟨hb1, ?_⟩, hU2, (cdiv_le_iff ha0).1 hL, hU1, ?_⟩
    · have : b ≤ a * b := Nat.le_mul_of_pos_left b ha0
      omega
    · rw [Nat.mul_mod, ha, hodd]

lemma typeI_column_even (n L U a : ℕ) (ha : a % 2 = 0) :
    (Icc 1 (2 ^ n)).filter (fun b => a * b ∈ oddSet n L U) = ∅ := by
  rw [filter_eq_empty_iff]
  intro b _ h
  simp only [oddSet, mem_filter] at h
  have := h.2.2.2
  rw [Nat.mul_mod, ha, zero_mul] at this; simp at this

/-! ## Removing a logarithmic weight -/

lemma log_telescope (b : ℕ) (hb : 1 ≤ b) :
    Real.log b = ∑ c ∈ Ico 1 b, (Real.log (c + 1) - Real.log c) := by
  induction b, hb using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [sum_Ico_succ_top hk, ← ih]; push_cast; ring

lemma log_weight_bound (T : Finset ℕ) (Hn : ℕ) (hT : ∀ b ∈ T, 1 ≤ b ∧ b < Hn) (f : ℕ → ℂ)
    (Bd : ℝ) (hBd : ∀ c, ‖∑ b ∈ T.filter (fun b => c < b), f b‖ ≤ Bd) :
    ‖∑ b ∈ T, ((Real.log b : ℝ) : ℂ) * f b‖ ≤ Real.log Hn * Bd := by
  classical
  have e : ∑ b ∈ T, ((Real.log b : ℝ) : ℂ) * f b =
      ∑ c ∈ Ico 1 Hn, (((Real.log (c + 1) - Real.log c : ℝ)) : ℂ) *
        ∑ b ∈ T.filter (fun b => c < b), f b := by
    have h1 : ∀ b ∈ T, ((Real.log b : ℝ) : ℂ) * f b =
        ∑ c ∈ Ico 1 Hn, if c < b then (((Real.log (c + 1) - Real.log c : ℝ)) : ℂ) * f b else 0 := by
      intro b hb
      obtain ⟨hb1, hbH⟩ := hT b hb
      rw [log_telescope b hb1, Complex.ofReal_sum, sum_mul, ← sum_filter]
      congr 1
      ext c; simp only [mem_Ico, mem_filter]; omega
    rw [sum_congr rfl h1, sum_comm]
    refine sum_congr rfl fun c _ => ?_
    rw [mul_sum, sum_filter]
  rw [e]
  have hBd0 : 0 ≤ Bd := le_trans (norm_nonneg _) (hBd 0)
  refine (norm_sum_le _ _).trans ?_
  calc ∑ c ∈ Ico 1 Hn, ‖(((Real.log (c + 1) - Real.log c : ℝ)) : ℂ) *
        ∑ b ∈ T.filter (fun b => c < b), f b‖
      ≤ ∑ c ∈ Ico 1 Hn, (Real.log (c + 1) - Real.log c) * Bd := by
        refine sum_le_sum fun c hc => ?_
        have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast (mem_Ico.1 hc).1
        have hmono : Real.log c ≤ Real.log (c + 1) := Real.log_le_log (by linarith) (by linarith)
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
        exact mul_le_mul_of_nonneg_left (hBd c) (by linarith)
    _ = (Real.log Hn - Real.log 1) * Bd := by
        rw [← sum_mul]; congr 1
        rcases Nat.lt_or_ge Hn 1 with h | h
        · interval_cases Hn; simp
        · rw [sum_Ico_eq_sum_range]
          have := sum_range_sub (fun i : ℕ => Real.log ((1 + i : ℕ) : ℝ)) (Hn - 1)
          rw [show 1 + (Hn - 1) = Hn by omega, show ((1 + 0 : ℕ) : ℝ) = 1 by norm_num] at this
          rw [← this]
          refine sum_congr rfl fun k _ => ?_
          push_cast; ring_nf
    _ = Real.log Hn * Bd := by simp

/-! ## One-slope rows -/

lemma nuisDecomp_one (P : ColGeom) (D S : ℕ) : NuisDecomp P D S 1 True (fun _ => 1) := by
  intro z _
  refine ⟨{0}, fun _ => 1, fun _ => 0, fun _ q => q.elim0, by simp, ?_, ?_⟩
  · intro β _; exact ⟨Nat.zero_le _, fun q => q.elim0, fun _ => rfl⟩
  · intro m _ _ _; simp

lemma pairSlope_self (a : ℕ) : pairSlope a a = fun _ => a := by
  funext σ; cases σ <;> rfl

/-- The per-row column bound for a good odd row (one slope). -/
theorem row_bound (P : ColGeom)
    (hdisj : ∀ j j', j ≠ j' → P.lo j < P.hi j → P.lo j' < P.hi j' →
      P.hi j ≤ P.lo j' ∨ P.hi j' ≤ P.lo j)
    (hΓ6 : 6 ≤ P.Γ) (hW₀4 : 4 ≤ P.W₀) (hl1 : 1 ≤ P.l) (hln : P.l ≤ P.n)
    (D S : ℕ) (hD : 1 ≤ D) (hNo : 2 * D ≤ P.No)
    (κ u M M0 : ℝ) (hM : 0 ≤ M) (hM0 : 0 ≤ M0) (hu0 : 0 ≤ u) (E : ℕ → ℂ)
    (hdec : DistDecomp P D S κ u M E)
    (hE : ∀ m ∈ range (2 ^ P.n), m % 2 = 1 → ‖E m‖ ≤ M0)
    (hpos : ∀ j, P.lo j < P.hi j → κ * (P.n : ℝ) ≤ P.lo j → (P.hi j : ℝ) ≤ (1 - κ) * P.n →
      P.l + P.Wmax < P.lo j ∧ P.hi j + P.Wmax < P.n)
    (a : ℕ) (ha : a % 2 = 1) (hal : a * 2 ^ P.l ≤ 2 ^ P.n)
    (lo hi : ℕ) (hJ : ∀ v ∈ Ico lo hi, a * v < 2 ^ P.n)
    (Lpmin : ℕ) (hLpmin : 2 ^ (4 * P.Wmax + 1) ≤ Lpmin)
    (hgood : ∀ Obs : Bool → Finset (Fin P.b), (Obs true).card + (Obs false).card ≤ P.No →
      Obs false = ∅ → (chosenSys P Obs).good (fun _ => a) (goodLevel P Obs Lpmin))
    (hδ : 2 * (((S + 2 * D : ℕ) : ℝ) * opDelta P) ≤ 1) :
    ‖∑ v ∈ (Ico lo hi).filter (fun v => v % 2 = 1), E (a * v)‖ ≤
      (hi - lo : ℕ) * (M * (colMass P.b P.n (S + 2 * D) *
        (u + (2 * (((S + 2 * D : ℕ) : ℝ) * opDelta P)) ^ ((1 : ℝ) / (2 : ℝ) ^ (S + 2 * D))))) +
      2 ^ (3 * P.l) * Lpmin * M0 := by
  have h := column_bound P hdisj hΓ6 hW₀4 hl1 hln D S hD hNo κ u M 1 M0 1 hM zero_le_one hM0
    zero_le_one hu0 E (fun _ => 1) True hdec (nuisDecomp_one P D S) hE (fun _ _ _ => by simp)
    hpos a a ha ha hal hal lo hi (fun v hv => ⟨hJ v hv, hJ v hv⟩) Lpmin hLpmin
    (fun Obs hc hO => by rw [pairSlope_self]; exact hgood Obs hc (hO trivial)) hδ
  simpa using h

end

end ColumnCS
