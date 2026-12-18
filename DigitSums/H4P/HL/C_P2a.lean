import DigitSums.H4P.HL.C_L1b
import DigitSums.H4P.HL.C_T7b

/-!
# Node P2a (Duet C): the major-arc `L¹` bound

Blueprint node **P2a** (paper v3, line 539; `BLUEPRINT.md` §1e), from the proof of
`prop:peeling` for `j₀ ∈ {0, 1}`: "on `𝔐_{b,D}`, the `L¹` bound
`∫_{𝔐_{b,D}} |Λ̂_b(α)| dα ≤ (XL) · L^{2b+D}/X = L^{2b+D+1}` times `sup_α |f̂_dig(α)| ≪ X^{1-c}`
gives `O(X^{-c} L^{2b+D+1}) = o(1)`."

Formalized here (`SpecHL.majorArcs`, which is `1`-periodic, cut to one period `[t, t+1]`;
`L = log X`, `r = L^D/X`, `Q = ⌊L^b⌋`):
* `majorArcs_period_subset`: `[t, t+1] ∩ 𝔐_{b,D} ⊆ ⋃_{q ≤ Q} ⋃_{a ∈ [q(t−r), q(t+1+r)]} [a/q − r, a/q + r]`;
* `volume_majorArcs_le`: `|[t, t+1] ∩ 𝔐_{b,D}| ≤ ∑_{q=1}^{Q} (q(1+2r) + 1) · 2r`, and
  `volume_majorArcs_le'`: `≤ 6 (L^b)² L^D / X` when `r ≤ 1/2` (the paper's `L^{2b+D}/X`, with
  the constant made explicit);
* `card_win_le`: `#(X, 2X] ≤ X + 1`; `norm_expSum_le`: `|∑_{n∈(X,2X]} c(n) e(nα)| ≤ (X+1) log 2X`
  for `|c| ≤ Λ` (the paper's `XL`);
* `major_L1_bound` (**P2a**): for coefficients `|c(n)| ≤ Λ(n)` on `(X, 2X]` (e.g. `Λ_b`, the
  restriction of `Λ` to a residue class) and any `g` with `|g| ≤ G` (e.g. `f̂_dig`),
  `∫_{[t,t+1] ∩ 𝔐_{b,D}} |∑ c(n) e(nα)| |g(α)| dα ≤ G (X+1) log(2X) · 6 (L^b)² L^D / X`;
* `major_L1_bound_rpow`: the paper's shape `≤ 24 G L^{2b+D+1}` (`X ≥ 2`, any real `b, D`).
-/

open Finset MeasureTheory

namespace DigitSums.H4P.HL.C

open H4P.SpecHL

/-- One period of the major arcs is covered by `≤ Q` families of short intervals. -/
theorem majorArcs_period_subset (X b D t : ℝ) :
    Set.Icc t (t + 1) ∩ majorArcs X b D ⊆
      ⋃ q ∈ Icc 1 ⌊Real.log X ^ b⌋₊,
        ⋃ a ∈ Icc ⌈(q : ℝ) * (t - Real.log X ^ D / X)⌉ ⌊(q : ℝ) * (t + 1 + Real.log X ^ D / X)⌋,
          Set.Icc ((a : ℝ) / q - Real.log X ^ D / X) ((a : ℝ) / q + Real.log X ^ D / X) := by
  set r := Real.log X ^ D / X with hr
  rintro α ⟨⟨ht1, ht2⟩, q, hq1, hqQ, a, -, hd⟩
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq1
  set k : ℤ := round (α - a / q) with hk
  have hd' : |α - a / q - k| ≤ r := hd
  set a' : ℤ := a + k * q with ha'
  have ha'q : (a' : ℝ) / q = a / q + k := by
    rw [ha']; push_cast; field_simp
  have hlo : α - r ≤ (a' : ℝ) / q := by rw [ha'q]; linarith [(abs_le.mp hd').2]
  have hhi : (a' : ℝ) / q ≤ α + r := by rw [ha'q]; linarith [(abs_le.mp hd').1]
  simp only [Set.mem_iUnion, Set.mem_Icc, mem_Icc]
  refine ⟨q, ⟨hq1, Nat.le_floor hqQ⟩, a', ⟨?_, ?_⟩, ?_, ?_⟩
  · apply Int.ceil_le.mpr
    have : t - r ≤ (a' : ℝ) / q := by linarith
    rw [le_div_iff₀ hq0] at this; linarith
  · apply Int.le_floor.mpr
    have : (a' : ℝ) / q ≤ t + 1 + r := by linarith
    rw [div_le_iff₀ hq0] at this; linarith
  · linarith
  · linarith

lemma card_Icc_int_le (q : ℕ) (u v : ℝ) (huv : 0 ≤ v - u) :
    (((Icc ⌈(q : ℝ) * u⌉ ⌊(q : ℝ) * v⌋).card : ℕ) : ℝ) ≤ q * (v - u) + 1 := by
  rw [Int.card_Icc]
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have h1 : ((⌊(q : ℝ) * v⌋ : ℤ) : ℝ) ≤ q * v := Int.floor_le _
  have h2 : (q : ℝ) * u ≤ ((⌈(q : ℝ) * u⌉ : ℤ) : ℝ) := Int.le_ceil _
  have hcast : (((⌊(q : ℝ) * v⌋ + 1 - ⌈(q : ℝ) * u⌉).toNat : ℕ) : ℝ) =
      max (((⌊(q : ℝ) * v⌋ + 1 - ⌈(q : ℝ) * u⌉ : ℤ)) : ℝ) 0 := by
    rw [← Int.cast_natCast, Int.toNat_eq_max]; push_cast; rfl
  rw [hcast]
  apply max_le
  · push_cast
    nlinarith
  · nlinarith

/-- **P2a, measure of one period of the major arcs.** -/
theorem volume_majorArcs_le (X b D t : ℝ) (hr : 0 ≤ Real.log X ^ D / X) :
    volume.real (Set.Icc t (t + 1) ∩ majorArcs X b D) ≤
      ∑ q ∈ Icc 1 ⌊Real.log X ^ b⌋₊,
        ((q : ℝ) * (1 + 2 * (Real.log X ^ D / X)) + 1) * (2 * (Real.log X ^ D / X)) := by
  set r := Real.log X ^ D / X with hrdef
  have hsub := majorArcs_period_subset X b D t
  rw [← hrdef] at hsub
  have hfin : volume (⋃ q ∈ Icc 1 ⌊Real.log X ^ b⌋₊,
        ⋃ a ∈ Icc ⌈(q : ℝ) * (t - r)⌉ ⌊(q : ℝ) * (t + 1 + r)⌋,
          Set.Icc ((a : ℝ) / q - r) ((a : ℝ) / q + r)) ≠ ⊤ := by
    refine (lt_of_le_of_lt (measure_biUnion_finset_le _ _) ?_).ne
    refine ENNReal.sum_lt_top.mpr fun q _ => ?_
    refine lt_of_le_of_lt (measure_biUnion_finset_le _ _) ?_
    exact ENNReal.sum_lt_top.mpr fun a _ => measure_Icc_lt_top
  refine (measureReal_mono hsub hfin).trans ?_
  refine (measureReal_biUnion_finset_le _ _).trans (sum_le_sum fun q hq => ?_)
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  have hI : ∀ a : ℤ, volume.real (Set.Icc ((a : ℝ) / q - r) ((a : ℝ) / q + r)) = 2 * r := by
    intro a; rw [Real.volume_real_Icc_of_le (by linarith)]; ring
  simp_rw [hI]
  rw [sum_const, nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (by linarith)
  have := card_Icc_int_le q (t - r) (t + 1 + r) (by linarith)
  calc _ ≤ (q : ℝ) * (t + 1 + r - (t - r)) + 1 := this
    _ = (q : ℝ) * (1 + 2 * r) + 1 := by ring

/-- **P2a, measure bound in the paper's shape**: `|[t,t+1] ∩ 𝔐_{b,D}| ≤ 6 (L^b)² L^D/X`
when `0 ≤ L^D/X ≤ 1/2`. -/
theorem volume_majorArcs_le' (X b D t : ℝ) (hr0 : 0 ≤ Real.log X ^ D / X)
    (hr : Real.log X ^ D / X ≤ 1 / 2) (hL : 0 ≤ Real.log X ^ b) :
    volume.real (Set.Icc t (t + 1) ∩ majorArcs X b D) ≤
      6 * (Real.log X ^ b) ^ 2 * (Real.log X ^ D / X) := by
  set r := Real.log X ^ D / X with hrdef
  set Q := ⌊Real.log X ^ b⌋₊ with hQ
  refine (volume_majorArcs_le X b D t hr0).trans ?_
  have hQle : (Q : ℝ) ≤ Real.log X ^ b := Nat.floor_le hL
  have hterm : ∀ q ∈ Icc 1 Q, ((q : ℝ) * (1 + 2 * r) + 1) * (2 * r) ≤ 3 * Q * (2 * r) := by
    intro q hq
    have hq' := mem_Icc.mp hq
    have h1 : (1 : ℝ) ≤ q := by exact_mod_cast hq'.1
    have h2 : (q : ℝ) ≤ Q := by exact_mod_cast hq'.2
    apply mul_le_mul_of_nonneg_right _ (by linarith)
    nlinarith
  refine (sum_le_sum hterm).trans ?_
  rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  have hQ0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  calc (Q : ℝ) * (3 * Q * (2 * r)) = 6 * (Q : ℝ) ^ 2 * r := by ring
    _ ≤ 6 * (Real.log X ^ b) ^ 2 * r := by
        apply mul_le_mul_of_nonneg_right _ hr0
        have : (Q : ℝ) ^ 2 ≤ (Real.log X ^ b) ^ 2 := pow_le_pow_left₀ hQ0 hQle 2
        linarith

/-- `#(X, 2X] ≤ X + 1`. -/
lemma card_win_le (X : ℝ) (hX : 0 ≤ X) : ((win X).card : ℝ) ≤ X + 1 := by
  rw [win, Nat.card_Ioc]
  have hmono : ⌊X⌋₊ ≤ ⌊2 * X⌋₊ := Nat.floor_le_floor (by linarith)
  rw [Nat.cast_sub hmono]
  have h1 : (⌊2 * X⌋₊ : ℝ) ≤ 2 * X := Nat.floor_le (by linarith)
  have h2 : X < (⌊X⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one X
  linarith

/-- Trivial bound `|∑_{n∈(X,2X]} c(n) e(nα)| ≤ (X+1) log(2X)` for `|c| ≤ Λ` (the paper's `XL`). -/
lemma norm_expSum_le (X : ℝ) (hX : 1 ≤ X) (c : ℕ → ℂ) (hc : ∀ n ∈ win X, ‖c n‖ ≤ vM n)
    (α : ℝ) :
    ‖∑ n ∈ win X, c n * e (n * α)‖ ≤ (X + 1) * Real.log (2 * X) := by
  refine (norm_sum_le _ _).trans ?_
  have hlog : 0 ≤ Real.log (2 * X) := Real.log_nonneg (by linarith)
  calc ∑ n ∈ win X, ‖c n * e (n * α)‖ ≤ ∑ _n ∈ win X, Real.log (2 * X) := by
        apply sum_le_sum; intro n hn
        rw [norm_mul, norm_e, mul_one]
        exact (hc n hn).trans (vM_le_log X hX n hn).2
    _ = (win X).card * Real.log (2 * X) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (X + 1) * Real.log (2 * X) :=
        mul_le_mul_of_nonneg_right (card_win_le X (by linarith)) hlog

/-- **P2a, the major-arc `L¹` bound.** For `X ≥ 1`, `0 ≤ L^D/X ≤ 1/2`, coefficients
`|c(n)| ≤ Λ(n)` on `(X, 2X]` and any `g` with `|g| ≤ G`:
`∫_{[t,t+1] ∩ 𝔐_{b,D}} |∑_{n} c(n) e(nα)| |g(α)| dα ≤ G (X+1) log(2X) · 6 (L^b)² L^D / X`. -/
theorem major_L1_bound (X b D t : ℝ) (hX : 1 ≤ X) (hr0 : 0 ≤ Real.log X ^ D / X)
    (hr : Real.log X ^ D / X ≤ 1 / 2) (hL : 0 ≤ Real.log X ^ b)
    (c : ℕ → ℂ) (hc : ∀ n ∈ win X, ‖c n‖ ≤ vM n) (g : ℝ → ℂ) (G : ℝ) (hg : ∀ α, ‖g α‖ ≤ G) :
    ∫ α in Set.Icc t (t + 1) ∩ majorArcs X b D,
        ‖∑ n ∈ win X, c n * e (n * α)‖ * ‖g α‖
      ≤ G * ((X + 1) * Real.log (2 * X)) * (6 * (Real.log X ^ b) ^ 2 * (Real.log X ^ D / X)) := by
  have hG : 0 ≤ G := (norm_nonneg _).trans (hg 0)
  have hfin : volume (Set.Icc t (t + 1) ∩ majorArcs X b D) < ⊤ :=
    lt_of_le_of_lt (measure_mono Set.inter_subset_left) measure_Icc_lt_top
  have hpt : ∀ α ∈ Set.Icc t (t + 1) ∩ majorArcs X b D,
      ‖‖∑ n ∈ win X, c n * e (n * α)‖ * ‖g α‖‖ ≤ G * ((X + 1) * Real.log (2 * X)) := by
    intro α _
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_comm G]
    exact mul_le_mul (norm_expSum_le X hX c hc α) (hg α) (norm_nonneg _)
      (mul_nonneg (by linarith) (Real.log_nonneg (by linarith)))
  have h1 := norm_setIntegral_le_of_norm_le_const hfin hpt
  have hC : 0 ≤ G * ((X + 1) * Real.log (2 * X)) :=
    mul_nonneg hG (mul_nonneg (by linarith) (Real.log_nonneg (by linarith)))
  calc _ ≤ ‖∫ α in Set.Icc t (t + 1) ∩ majorArcs X b D,
          ‖∑ n ∈ win X, c n * e (n * α)‖ * ‖g α‖‖ := Real.le_norm_self _
    _ ≤ G * ((X + 1) * Real.log (2 * X)) * volume.real (Set.Icc t (t + 1) ∩ majorArcs X b D) := h1
    _ ≤ _ := mul_le_mul_of_nonneg_left (volume_majorArcs_le' X b D t hr0 hr hL) hC

/-- **P2a in the paper's shape.** For `X ≥ 2` and `L^D/X ≤ 1/2`:
`∫_{[t,t+1] ∩ 𝔐_{b,D}} |∑ c(n) e(nα)| |g(α)| dα ≤ 24 G L^{2b+D+1}` (`L = log X`). -/
theorem major_L1_bound_rpow (X b D t : ℝ) (hX : 2 ≤ X)
    (hr : Real.log X ^ D / X ≤ 1 / 2)
    (c : ℕ → ℂ) (hc : ∀ n ∈ win X, ‖c n‖ ≤ vM n) (g : ℝ → ℂ) (G : ℝ) (hg : ∀ α, ‖g α‖ ≤ G) :
    ∫ α in Set.Icc t (t + 1) ∩ majorArcs X b D,
        ‖∑ n ∈ win X, c n * e (n * α)‖ * ‖g α‖
      ≤ 24 * G * Real.log X ^ (2 * b + D + 1) := by
  have hG : 0 ≤ G := (norm_nonneg _).trans (hg 0)
  have hL0 : 0 < Real.log X := Real.log_pos (by linarith)
  have hXp : 0 < X := by linarith
  have hr0 : 0 ≤ Real.log X ^ D / X := by positivity
  have hLb : 0 ≤ Real.log X ^ b := by positivity
  refine (major_L1_bound X b D t (by linarith) hr0 hr hLb c hc g G hg).trans ?_
  -- `(X+1) log 2X ≤ 4 X log X` for `X ≥ 2`
  have hlog2 : Real.log (2 * X) ≤ 2 * Real.log X := by
    rw [Real.log_mul (by norm_num) hXp.ne']
    have : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) hX
    linarith
  have hXL : (X + 1) * Real.log (2 * X) ≤ 4 * X * Real.log X := by
    have h1 : X + 1 ≤ 2 * X := by linarith
    calc (X + 1) * Real.log (2 * X) ≤ (2 * X) * (2 * Real.log X) :=
          mul_le_mul h1 hlog2 (Real.log_nonneg (by linarith)) (by linarith)
      _ = 4 * X * Real.log X := by ring
  have hpow : (Real.log X ^ b) ^ 2 * Real.log X ^ D * Real.log X =
      Real.log X ^ (2 * b + D + 1) := by
    rw [Real.rpow_add hL0, Real.rpow_add hL0, Real.rpow_one, ← Real.rpow_natCast,
      ← Real.rpow_mul hL0.le]
    push_cast; ring_nf
  have hK : 0 ≤ 6 * (Real.log X ^ b) ^ 2 * (Real.log X ^ D / X) := by positivity
  calc G * ((X + 1) * Real.log (2 * X)) * (6 * (Real.log X ^ b) ^ 2 * (Real.log X ^ D / X))
      ≤ G * (4 * X * Real.log X) * (6 * (Real.log X ^ b) ^ 2 * (Real.log X ^ D / X)) := by
        apply mul_le_mul_of_nonneg_right _ hK
        exact mul_le_mul_of_nonneg_left hXL hG
    _ = 24 * G * ((Real.log X ^ b) ^ 2 * Real.log X ^ D * Real.log X) := by
        field_simp; ring
    _ = 24 * G * Real.log X ^ (2 * b + D + 1) := by rw [hpow]

end DigitSums.H4P.HL.C

#print axioms DigitSums.H4P.HL.C.majorArcs_period_subset
#print axioms DigitSums.H4P.HL.C.volume_majorArcs_le
#print axioms DigitSums.H4P.HL.C.volume_majorArcs_le'
#print axioms DigitSums.H4P.HL.C.norm_expSum_le
#print axioms DigitSums.H4P.HL.C.major_L1_bound
#print axioms DigitSums.H4P.HL.C.major_L1_bound_rpow
