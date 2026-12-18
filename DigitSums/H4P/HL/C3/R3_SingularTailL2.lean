import DigitSums.H4P.HL_Telescope
import DigitSums.H4P.HL2b_SingularTail
import DigitSums.H4P.HL.C3.R0_SdMultipliable

/-!
# R3 — `‖𝔖_{d,W} - 𝔖_d‖_{L²(h ≤ H)} → 0` as `w → ∞` (uniformly in `H`)

Paper: `final-papers/v7.1/H4-final-v7.1.tex`.
* Top-down section (l.291–303): `𝔖_{d,W}(h) = (∏_{p≤w} (1-ν_p(h)/p)/(1-1/p)^{d+1})
  (∏_{p>w} (1-ν_{1,p}(h)/p)/(1-1/p)^2)`, `ν_{1,p}(h) = |{0,h} mod p|`, and (l.303)
  "`‖𝔖_{d,W} - 𝔖_d‖_{L²(h≤H)} → 0` as `w → ∞`".
* Bottom-up proof of Thms 1.1/1.2 (l.512): the finite truncation
  `𝔖_{d,w}(h) = ∏_{p ≤ w(X)} (1-ν_p(h)/p)/(1-1/p)^{d+1}` and the claim
  "`‖𝔖_{d,w} - 𝔖_d‖_{L²(h≤H)} = o(1)` as `w(X) → ∞`".

Both are proved here, in the form uniform in `H` (`∀ ε > 0, ∃ w₀, ∀ w ≥ w₀, ∀ H ≥ 1, … ≤ ε`).

* `singular_tail_L2_SdW` : the l.303 claim for `H4P.HL.SdW` (Duet A's verbatim transcription of
  the display l.295, `HL_Telescope.lean`), derived from Duet A's `HL2b.singular_tail_L2` via
  `HL2b.SdW_eq_split`.
* `singular_tail_hsing_SdW` : the same in the hypothesis form `hsing` of
  `H4P.HL.telescope_reduction`.
* `Sdw` (finite truncation, l.309/l.512), `Sdw_sub_Sd_le` (pointwise bound),
  `singular_tail_L2_Sdw` (uniform form) and `singular_tail_Sdw_tendsto` (the l.512 form:
  `→ 0` along any `w(X) → ∞`, any `H(X)`).
* `sq_bound_of`, `avg_bound_of`, `tail_L2_of` : Duet A's `sq_bound`, `avg_bound`,
  `singular_tail_L2` (`HL2b_SingularTail.lean`) re-proved verbatim for an arbitrary function
  satisfying the pointwise bound `|F(h) - 𝔖_d(h)| ≤ M_d(h)·2δe^δ` (A's proofs only use that bound).
-/

open Finset Filter Real Topology

namespace H4P.HL.C3

open H4P.SpecHL H4P.HL2b

/-! ### Generic averaging (Duet A's proof, abstracted over the function) -/

/-- Duet A's `sq_bound` for any value `F` obeying A's pointwise majorant. -/
theorem sq_bound_of (d w h : ℕ) (F : ℝ)
    (hX : |F - Sd d h| ≤ Mprod d d h * (2 * delta d w h * Real.exp (delta d w h))) :
    (F - Sd d h) ^ 2
      ≤ cw d * Mprod d (Kw d) h * (Swt w (Dpoly d h).natAbs + 1 / ((w : ℝ) + 1)) := by
  set S := Swt w (Dpoly d h).natAbs with hS
  set M := Mprod d d h
  set Q := Mprod d 1 h
  set P := Mprod d (6 * (d + 1)) h
  set δ := delta d w h with hδ
  set a : ℝ := 3 * ((d : ℝ) + 1)
  set b : ℝ := 4 * ((d : ℝ) + 1) ^ 2 / ((w : ℝ) + 1)
  have hS0 : 0 ≤ S := Swt_nonneg _ _
  have hM0 : 0 ≤ M := Mprod_nonneg _ _ _
  have hQ1 : 1 ≤ Q := one_le_Mprod _ _ _
  have hP0 : 0 ≤ P := Mprod_nonneg _ _ _
  have hw1 : (1 : ℝ) ≤ (w : ℝ) + 1 := by have := (Nat.cast_nonneg w : (0 : ℝ) ≤ w); linarith
  have hb0 : 0 ≤ b := by positivity
  have hbb : b ≤ 4 * ((d : ℝ) + 1) ^ 2 := by
    apply div_le_self (by positivity) hw1
  have hδab : δ = a * S + b := by rw [hδ, delta]
  have hδ0 : 0 ≤ δ := delta_nonneg d w h
  -- `S ≤ Q`
  have hSQ : S ≤ Q := by
    have h1 := exp_Swt_le d w h 1
    have h2 := Real.add_one_le_exp S
    simp only [Nat.cast_one, one_mul] at h1
    linarith
  -- the pointwise bound, squared
  have hsq : (F - Sd d h) ^ 2 ≤ (M * (2 * δ * Real.exp δ)) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hX 2
  have hexp2 : Real.exp δ ^ 2 = Real.exp (a * S) ^ 2 * Real.exp b ^ 2 := by
    rw [hδab, Real.exp_add, mul_pow]
  have hEa : Real.exp (a * S) ^ 2 ≤ P := by
    rw [← Real.exp_natCast_mul]
    have := exp_Swt_le d w h (6 * (d + 1))
    calc Real.exp ((2 : ℕ) * (a * S)) = Real.exp (((6 * (d + 1) : ℕ) : ℝ) * S) := by
          congr 1; push_cast; ring
      _ ≤ P := this
  have hEb : Real.exp b ^ 2 ≤ Real.exp (8 * ((d : ℝ) + 1) ^ 2) := by
    rw [← Real.exp_natCast_mul]; apply Real.exp_le_exp.mpr; push_cast; linarith
  have hδ2 : δ ^ 2 ≤ 2 * Q * (9 * ((d : ℝ) + 1) ^ 2 + 16 * ((d : ℝ) + 1) ^ 4) *
      (S + 1 / ((w : ℝ) + 1)) := by
    have hb2 : b ^ 2 ≤ 16 * ((d : ℝ) + 1) ^ 4 / ((w : ℝ) + 1) := by
      have : b ^ 2 = 16 * ((d : ℝ) + 1) ^ 4 / ((w : ℝ) + 1) * (1 / ((w : ℝ) + 1)) := by
        simp only [b]; field_simp; ring
      rw [this]
      apply mul_le_of_le_one_right (by positivity)
      rw [div_le_one (by linarith)]; exact hw1
    have hS2 : S ^ 2 ≤ S * Q := by rw [sq]; exact mul_le_mul_of_nonneg_left hSQ hS0
    have ha2 : a ^ 2 = 9 * ((d : ℝ) + 1) ^ 2 := by simp only [a]; ring
    have hc0 : 0 ≤ 9 * ((d : ℝ) + 1) ^ 2 := by positivity
    have hc1 : 0 ≤ 16 * ((d : ℝ) + 1) ^ 4 := by positivity
    have hiw : 0 ≤ 1 / ((w : ℝ) + 1) := by positivity
    have hT : 16 * ((d : ℝ) + 1) ^ 4 / ((w : ℝ) + 1) = 16 * ((d : ℝ) + 1) ^ 4 * (1 / ((w : ℝ) + 1)) := by
      ring
    rw [hT] at hb2
    calc δ ^ 2 = (a * S + b) ^ 2 := by rw [hδab]
      _ ≤ 2 * (a ^ 2 * S ^ 2) + 2 * b ^ 2 := by nlinarith [sq_nonneg (a * S - b)]
      _ ≤ 2 * (9 * ((d : ℝ) + 1) ^ 2 * (S * Q)) + 2 * (16 * ((d : ℝ) + 1) ^ 4 * (1 / ((w : ℝ) + 1))) := by
          rw [ha2]; gcongr
      _ ≤ 2 * Q * (9 * ((d : ℝ) + 1) ^ 2 + 16 * ((d : ℝ) + 1) ^ 4) * (S + 1 / ((w : ℝ) + 1)) := by
          nlinarith [mul_nonneg hc0 hS0, mul_nonneg hc1 hiw, mul_nonneg hc0 hiw, mul_nonneg hc1 hS0,
            mul_nonneg (mul_nonneg hc1 hiw) (by linarith : (0 : ℝ) ≤ Q - 1),
            mul_nonneg (mul_nonneg hc0 hiw) (by linarith : (0 : ℝ) ≤ Q),
            mul_nonneg (mul_nonneg hc1 hS0) (by linarith : (0 : ℝ) ≤ Q)]
  have hMPQ : M ^ 2 * P * Q = Mprod d (Kw d) h := by
    rw [sq, Mprod_add, Mprod_add, Mprod_add, Kw]; congr 1; ring
  have hc' : 0 ≤ 9 * ((d : ℝ) + 1) ^ 2 + 16 * ((d : ℝ) + 1) ^ 4 := by positivity
  have hSw : 0 ≤ S + 1 / ((w : ℝ) + 1) := by positivity
  calc (F - Sd d h) ^ 2 ≤ (M * (2 * δ * Real.exp δ)) ^ 2 := hsq
    _ = 4 * M ^ 2 * δ ^ 2 * (Real.exp (a * S) ^ 2 * Real.exp b ^ 2) := by rw [← hexp2]; ring
    _ ≤ 4 * M ^ 2 * (2 * Q * (9 * ((d : ℝ) + 1) ^ 2 + 16 * ((d : ℝ) + 1) ^ 4) *
          (S + 1 / ((w : ℝ) + 1))) * (P * Real.exp (8 * ((d : ℝ) + 1) ^ 2)) := by
        gcongr
    _ = cw d * (M ^ 2 * P * Q) * (S + 1 / ((w : ℝ) + 1)) := by unfold cw; ring
    _ = cw d * Mprod d (Kw d) h * (S + 1 / ((w : ℝ) + 1)) := by rw [hMPQ]

/-- Duet A's `avg_bound` (explicit in `w`, uniform in `H`) for any `F` obeying A's pointwise
majorant at `h ≥ 2` and `F 1 = 𝔖_d(1)`. -/
theorem avg_bound_of (d w H : ℕ) (hH : 1 ≤ H) (C1 C2 : ℝ) (F : ℕ → ℝ) (hF1 : F 1 = Sd d 1)
    (hF : ∀ h, 2 ≤ h →
      |F h - Sd d h| ≤ Mprod d d h * (2 * delta d w h * Real.exp (delta d w h)))
    (hC1 : ∑ h ∈ Icc 2 H, Mprod d (Kw d) h ≤ C1 * H)
    (hC2 : ∑ h ∈ Icc 2 H, Mprod d (2 * Kw d) h ≤ C2 * H) :
    avgPow H 2 (fun h => F h - Sd d h)
      ≤ cw d * ((2 * (d * d + 1 : ℕ) + C2) * tail32 w + ((d * d + 1 : ℕ) + 1) * C1 / ((w : ℝ) + 1)) := by
  set K := Kw d
  set E : ℝ := ((d * d + 1 : ℕ) : ℝ)
  have hHr : (0 : ℝ) < H := by exact_mod_cast hH
  have hw1 : (0 : ℝ) < (w : ℝ) + 1 := by positivity
  have hE0 : (0 : ℝ) ≤ E := by positivity
  have hC10 : 0 ≤ C1 := by
    have : 0 ≤ ∑ h ∈ Icc 2 H, Mprod d K h := sum_nonneg fun h _ => Mprod_nonneg _ _ _
    nlinarith
  have hC20 : 0 ≤ C2 := by
    have : 0 ≤ ∑ h ∈ Icc 2 H, Mprod d (2 * K) h := sum_nonneg fun h _ => Mprod_nonneg _ _ _
    nlinarith
  -- reduce to `∑_{2 ≤ h ≤ H}` of squares
  have hav : avgPow H 2 (fun h => F h - Sd d h)
      = (1 / (H : ℝ)) * ∑ h ∈ Icc 2 H, (F h - Sd d h) ^ 2 := by
    unfold avgPow
    have hI : Icc 1 H = insert 1 (Icc 2 H) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    have h1 : (1 : ℕ) ∉ Icc 2 H := by simp
    rw [hI, sum_insert h1]
    simp only [hF1, sub_self, abs_zero]
    rw [Real.zero_rpow (by norm_num), zero_add]
    congr 1
    apply sum_congr rfl
    intro h _
    rw [Real.rpow_two, sq_abs]
  rw [hav]
  -- pointwise
  set S : ℕ → ℝ := fun h => Swt w (Dpoly d h).natAbs
  set Slo : ℕ → ℝ := fun h => ∑ p ∈ ((Dpoly d h).natAbs.primeFactors.filter (fun p => w < p)).filter
      (fun p => p ≤ H), (1 : ℝ) / p
  set Shi : ℕ → ℝ := fun h => ∑ p ∈ ((Dpoly d h).natAbs.primeFactors.filter (fun p => w < p)).filter
      (fun p => ¬ p ≤ H), (1 : ℝ) / p
  have hSsplit : ∀ h, S h = Slo h + Shi h := fun h => (sum_filter_add_sum_filter_not _ _ _).symm
  have hpt : ∀ h ∈ Icc 2 H, (F h - Sd d h) ^ 2
      ≤ cw d * (Mprod d K h * Slo h + Mprod d K h * (E / ((w : ℝ) + 1))
          + Mprod d K h * (1 / ((w : ℝ) + 1))) := by
    intro h hh
    rw [mem_Icc] at hh
    have h1 := sq_bound_of d w h (F h) (hF h hh.1)
    have h2 := Shigh_le d w h H hh.1 hh.2
    have hM := Mprod_nonneg d K h
    calc (F h - Sd d h) ^ 2 ≤ cw d * Mprod d K h * (S h + 1 / ((w : ℝ) + 1)) := h1
      _ = cw d * (Mprod d K h * Slo h + Mprod d K h * Shi h + Mprod d K h * (1 / ((w : ℝ) + 1))) := by
          rw [hSsplit]; ring
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (cw_nonneg d)
          have := mul_le_mul_of_nonneg_left h2 hM
          linarith
  -- the low primes
  have hlow : ∑ h ∈ Icc 2 H, Mprod d K h * Slo h ≤ (2 * E + C2) * H * tail32 w := by
    have hrw : ∀ h ∈ Icc 2 H, Mprod d K h * Slo h = ∑ p ∈ (Ioc w H).filter Nat.Prime,
        (if (p : ℤ) ∣ Dpoly d h then Mprod d K h * (1 / (p : ℝ)) else 0) := by
      intro h hh
      rw [mem_Icc] at hh
      simp only [Slo]
      rw [Slow_eq d w h H hh.1, mul_sum]
      apply sum_congr rfl; intro p _; split_ifs <;> simp
    rw [sum_congr rfl hrw, sum_comm]
    calc ∑ p ∈ (Ioc w H).filter Nat.Prime, ∑ h ∈ Icc 2 H,
          (if (p : ℤ) ∣ Dpoly d h then Mprod d K h * (1 / (p : ℝ)) else 0)
        ≤ ∑ p ∈ (Ioc w H).filter Nat.Prime, (2 * E + C2) * H * g32 p := by
          apply sum_le_sum
          intro p hp
          simp only [mem_filter, mem_Ioc] at hp
          exact weighted_le d K H p C2 hp.2 hp.1.2 hC2
      _ = (2 * E + C2) * H * ∑ p ∈ (Ioc w H).filter Nat.Prime, g32 p := by rw [mul_sum]
      _ ≤ (2 * E + C2) * H * tail32 w := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
            fun k _ _ => g32_nonneg k) (sum_Ioc_le_tail w H)
  -- assembly
  calc (1 / (H : ℝ)) * ∑ h ∈ Icc 2 H, (F h - Sd d h) ^ 2
      ≤ (1 / (H : ℝ)) * ∑ h ∈ Icc 2 H, cw d * (Mprod d K h * Slo h
          + Mprod d K h * (E / ((w : ℝ) + 1)) + Mprod d K h * (1 / ((w : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_left (sum_le_sum hpt) (by positivity)
    _ = (1 / (H : ℝ)) * cw d * (∑ h ∈ Icc 2 H, Mprod d K h * Slo h
          + (E + 1) / ((w : ℝ) + 1) * ∑ h ∈ Icc 2 H, Mprod d K h) := by
        rw [← mul_sum, sum_add_distrib, sum_add_distrib, ← sum_mul, ← sum_mul]; ring
    _ ≤ (1 / (H : ℝ)) * cw d * ((2 * E + C2) * H * tail32 w + (E + 1) / ((w : ℝ) + 1) * (C1 * H)) := by
        apply mul_le_mul_of_nonneg_left _ (by have := cw_nonneg d; positivity)
        apply add_le_add hlow
        exact mul_le_mul_of_nonneg_left hC1 (by positivity)
    _ = cw d * ((2 * E + C2) * tail32 w + (E + 1) * C1 / ((w : ℝ) + 1)) := by
        field_simp

/-- Generic form of Duet A's `singular_tail_L2`: any family `F w` satisfying A's pointwise bound
and vanishing at `h = 1` tends to `𝔖_d` in `L²(h ≤ H)` as `w → ∞`, uniformly in `H ≥ 1`. -/
theorem tail_L2_of (d : ℕ) (F : ℕ → ℕ → ℝ) (hF1 : ∀ w, 2 ≤ w → F w 1 = Sd d 1)
    (hF : ∀ w h, 2 * (d + 1) ≤ w → 2 ≤ h →
      |F w h - Sd d h| ≤ Mprod d d h * (2 * delta d w h * Real.exp (delta d w h))) :
    ∀ ε : ℝ, 0 < ε → ∃ w₀ : ℕ, ∀ w, w₀ ≤ w → ∀ H : ℕ, 1 ≤ H →
      avgPow H 2 (fun h => F w h - Sd d h) ≤ ε := by
  intro ε hε
  obtain ⟨C1, hC1⟩ := Mprod_moment_bound d (Kw d)
  obtain ⟨C2, hC2⟩ := Mprod_moment_bound d (2 * Kw d)
  set E : ℝ := ((d * d + 1 : ℕ) : ℝ)
  set B : ℕ → ℝ := fun w => cw d * ((2 * E + C2) * tail32 w + (E + 1) * C1 / ((w : ℝ) + 1))
  have hB : Tendsto B atTop (nhds 0) := by
    have h1 : Tendsto (fun w : ℕ => (E + 1) * C1 / ((w : ℝ) + 1)) atTop (nhds 0) := by
      have := (tendsto_const_div_atTop_nhds_zero_nat ((E + 1) * C1)).comp (tendsto_add_atTop_nat 1)
      refine this.congr fun w => ?_
      simp only [Function.comp_apply]; push_cast; ring
    have h2 := ((tendsto_tail32.const_mul (2 * E + C2)).add h1).const_mul (cw d)
    simp only [mul_zero, add_zero] at h2
    exact h2
  have hev : ∀ᶠ w in atTop, B w < ε ∧ 2 * (d + 1) ≤ w :=
    (hB.eventually (gt_mem_nhds hε)).and (eventually_ge_atTop _)
  obtain ⟨w₀, hw₀⟩ := eventually_atTop.mp hev
  refine ⟨w₀, fun w hw H hH => ?_⟩
  obtain ⟨hBw, hdw⟩ := hw₀ w hw
  have hHr : (0 : ℝ) < H := by exact_mod_cast hH
  have hC1' : ∑ h ∈ Icc 2 H, Mprod d (Kw d) h ≤ C1 * H := by
    have := hC1 H hH
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hHr] at this; exact this
  have hC2' : ∑ h ∈ Icc 2 H, Mprod d (2 * Kw d) h ≤ C2 * H := by
    have := hC2 H hH
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hHr] at this; exact this
  exact (avg_bound_of d w H hH C1 C2 (F w) (hF1 w (by omega)) (fun h hh => hF w h hdw hh)
    hC1' hC2').trans hBw.le

/-! ### R3, top-down form (l.291–303): `𝔖_{d,W}` with the pair tail over `p > w` -/

/-- MATCH check: Duet A's `H4P.HL.SdW` (the verbatim display l.295) equals Duet A's single-`tprod`
form `H4P.HL2b.SdW` for `h ≥ 1`, `w ≥ 2`, `d ≥ 1`. (The tail `∏_{p>w}` is a `tprod` over the
subtype `{p : Nat.Primes // w < p}`; it is multipliable for `h ≥ 2` by `HL2b.multipliable_facW`,
and for `h = 1` both sides vanish through the `p = 2` factor.) -/
theorem SdW_eq_HL2b (d w h : ℕ) (hd : 1 ≤ d) (hw : 2 ≤ w) (hh : 1 ≤ h) :
    H4P.HL.SdW d w h = H4P.HL2b.SdW d w h :=
  (SdW_eq_split d w h hd hw hh).symm

/-- **R3 (v7.1 l.303), uniform in `H`.** For every `d ≥ 2` and `ε > 0` there is `w₀` such that for
all `w ≥ w₀` and all `H ≥ 1`, `H⁻¹ ∑_{1≤h≤H} |𝔖_{d,W}(h) - 𝔖_d(h)|² ≤ ε`, with `𝔖_{d,W}` exactly
the display l.295 (`H4P.HL.SdW`). -/
theorem singular_tail_L2_SdW (d : ℕ) (hd : 2 ≤ d) :
    ∀ ε : ℝ, 0 < ε → ∃ w₀ : ℕ, ∀ w, w₀ ≤ w → ∀ H : ℕ, 1 ≤ H →
      avgPow H 2 (fun h => H4P.HL.SdW d w h - Sd d h) ≤ ε := by
  intro ε hε
  obtain ⟨w₀, hw₀⟩ := singular_tail_L2 d (by omega) ε hε
  refine ⟨max w₀ 2, fun w hw H hH => ?_⟩
  have heq : avgPow H 2 (fun h => H4P.HL.SdW d w h - Sd d h)
      = avgPow H 2 (fun h => H4P.HL2b.SdW d w h - Sd d h) := by
    unfold avgPow
    congr 1
    apply sum_congr rfl
    intro h hh
    beta_reduce
    rw [SdW_eq_HL2b d w h (by omega) (le_of_max_le_right hw) (mem_Icc.mp hh).1]
  rw [heq]
  exact hw₀ w (le_of_max_le_left hw) H hH

/-- R3 in exactly the hypothesis form `hsing` of `H4P.HL.telescope_reduction` (any scale `H(X)`;
the bound in fact holds for every `X`). -/
theorem singular_tail_hsing_SdW (d : ℕ) (hd : 2 ≤ d) (H : ℝ → ℕ) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ w in atTop, ∀ᶠ X in atTop,
      avgPow (H X) 2 (fun h => H4P.HL.SdW d w h - Sd d h) ≤ ε := by
  intro ε hε
  obtain ⟨w₀, hw₀⟩ := singular_tail_L2_SdW d hd ε hε
  filter_upwards [eventually_ge_atTop w₀] with w hw
  refine Eventually.of_forall fun X => ?_
  rcases Nat.eq_zero_or_pos (H X) with h0 | hpos
  · rw [h0]; simp [avgPow]; exact hε.le
  · exact hw₀ w hw (H X) hpos

/-! ### R3, bottom-up form (l.309, l.512): the finite truncation `𝔖_{d,w}` -/

-- The finite truncation `𝔖_{d,w}(h) = ∏_{p ≤ w} (1 - ν_p(h)/p)/(1 - 1/p)^{d+1}` (v7.1 l.309,
-- l.512) is `Sdw` of `R0_SdMultipliable.lean` (same definition; imported, not redefined).

/-- Local factor of `𝔖_{d,w}`: `fac d h p` for `p ≤ w`, `1` for `p > w`. -/
noncomputable def facw (d w h p : ℕ) : ℝ := if p ≤ w then fac d h p else 1

theorem prod_facw_sub_le (d w h : ℕ) (hd : 1 ≤ d) (hh : 2 ≤ h) (hw : 2 * (d + 1) ≤ w)
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    |∏ p ∈ S, facw d w h p - ∏ p ∈ S, fac d h p|
      ≤ Mprod d d h * (2 * delta d w h * Real.exp (delta d w h)) := by
  classical
  set S1 := S.filter (fun p => p ≤ w)
  set S2 := S.filter (fun p => ¬ p ≤ w)
  have hS1 : ∀ p ∈ S1, p.Prime := fun p hp => hS p (mem_filter.mp hp).1
  have hS2 : ∀ p ∈ S2, p.Prime := fun p hp => hS p (mem_filter.mp hp).1
  have hS2w : ∀ p ∈ S2, w < p := fun p hp => by have := (mem_filter.mp hp).2; omega
  have hgS1 : ∏ p ∈ S1, facw d w h p = ∏ p ∈ S1, fac d h p :=
    prod_congr rfl fun p hp => by simp [facw, (mem_filter.mp hp).2]
  have hgS2 : ∏ p ∈ S2, facw d w h p = ∏ p ∈ S2, (fun _ : ℕ => (1 : ℝ)) p :=
    prod_congr rfl fun p hp => by simp [facw, (mem_filter.mp hp).2]
  have hP0 : 0 ≤ ∏ p ∈ S1, fac d h p := prod_nonneg fun p hp => fac_nonneg d h p (hS1 p hp)
  have hP1 : ∏ p ∈ S1, fac d h p ≤ Mprod d d h := prod_fac_le_Mprod d h hh S1 hS1
  have hbd : ∀ p ∈ S2, |fac d h p - 1| ≤ eta d h p :=
    fun p hp => (fac_bounds d h p hd (hS2 p hp) (by have := hS2w p hp; omega)).1
  have hη0 : ∀ p ∈ S2, 0 ≤ eta d h p := fun p _ => eta_nonneg d h p
  have htel := prod_sub_prod_le S2 (fun _ : ℕ => (1 : ℝ)) (fun p => fac d h p) (eta d h) hη0
    (fun p hp => by
      show |(1 : ℝ)| ≤ 1 + eta d h p
      rw [abs_one]; linarith [hη0 p hp])
    (fun p hp => by
      have := hbd p hp
      calc |fac d h p| = |(fac d h p - 1) + 1| := by ring_nf
        _ ≤ |fac d h p - 1| + |(1 : ℝ)| := abs_add_le _ _
        _ ≤ 1 + eta d h p := by rw [abs_one]; linarith)
    (fun p hp => by
      show |(1 : ℝ) - fac d h p| ≤ 2 * eta d h p
      rw [abs_sub_comm]; linarith [hbd p hp, hη0 p hp])
  set σ := ∑ p ∈ S2, eta d h p
  have hσ0 : 0 ≤ σ := sum_nonneg hη0
  have hσ : σ ≤ delta d w h := sum_eta_le d w h hh S2 hS2 hS2w
  have hexp : ∏ p ∈ S2, (1 + eta d h p) ≤ Real.exp σ := by
    rw [Real.exp_sum]
    apply prod_le_prod₀ (fun p hp => by linarith [hη0 p hp])
    intro p _; have := Real.add_one_le_exp (eta d h p); linarith
  rw [← prod_filter_mul_prod_filter_not S (fun p => p ≤ w),
    ← prod_filter_mul_prod_filter_not S (fun p => p ≤ w)]
  change |(∏ p ∈ S1, facw d w h p) * (∏ p ∈ S2, facw d w h p)
      - (∏ p ∈ S1, fac d h p) * (∏ p ∈ S2, fac d h p)| ≤ _
  rw [hgS1, hgS2, ← mul_sub, abs_mul, abs_of_nonneg hP0]
  have hM0 : 0 ≤ Mprod d d h := le_trans zero_le_one (one_le_Mprod d d h)
  apply mul_le_mul hP1 _ (abs_nonneg _) hM0
  calc _ ≤ 2 * σ * ∏ p ∈ S2, (1 + eta d h p) := htel
    _ ≤ 2 * σ * Real.exp σ := mul_le_mul_of_nonneg_left hexp (by positivity)
    _ ≤ 2 * delta d w h * Real.exp (delta d w h) := by
        apply mul_le_mul (by linarith) (Real.exp_le_exp.mpr hσ) (by positivity)
          (by have := delta_nonneg d w h; positivity)

/-- The finite product `𝔖_{d,w}` as an (eventually constant) product over all primes. -/
theorem hasProd_facw (d w h : ℕ) :
    HasProd (fun p : Nat.Primes => facw d w h p) (Sdw d w h) := by
  classical
  set T0 : Finset Nat.Primes := ((range (w + 1)).filter Nat.Prime).subtype Nat.Prime
  have hout : ∀ b ∉ T0, facw d w h b = 1 := by
    intro b hb
    have : ¬ (b : ℕ) ≤ w := by
      intro hbw; apply hb
      apply (Finset.mem_subtype (p := Nat.Prime)).2
      rw [mem_filter, mem_range]
      exact ⟨by omega, b.2⟩
    simp [facw, this]
  have hP := hasProd_prod_of_ne_finset_one (L := SummationFilter.unconditional Nat.Primes)
    (f := fun p : Nat.Primes => facw d w h p) hout
  convert hP using 1
  have e : (∏ b ∈ T0, facw d w h (b : ℕ))
      = ∏ p ∈ ((range (w + 1)).filter Nat.Prime).filter Nat.Prime, facw d w h p :=
    Finset.prod_subtype_eq_prod_filter (fun p => facw d w h p)
  rw [e, filter_filter]
  unfold Sdw
  apply prod_congr
  · ext p; simp only [mem_filter, mem_range]; tauto
  · intro p hp
    have : p ≤ w := by
      have := (mem_filter.mp hp).1; rw [mem_range] at this; omega
    simp [facw, this, fac]

/-- **Pointwise bound** for the finite truncation, `h ≥ 2`, `w ≥ 2(d+1)`:
`|𝔖_{d,w}(h) - 𝔖_d(h)| ≤ M_d(h)·2δe^δ` (same majorant as Duet A's `SdW_sub_Sd_le`). -/
theorem Sdw_sub_Sd_le (d w h : ℕ) (hd : 1 ≤ d) (hh : 2 ≤ h) (hw : 2 * (d + 1) ≤ w) :
    |Sdw d w h - Sd d h| ≤ Mprod d d h * (2 * delta d w h * Real.exp (delta d w h)) := by
  have hg : Tendsto (fun T : Finset Nat.Primes => ∏ p ∈ T, facw d w h p) atTop
      (nhds (Sdw d w h)) := hasProd_facw d w h
  have hf : Tendsto (fun T : Finset Nat.Primes => ∏ p ∈ T, fac d h p) atTop
      (nhds (Sd d h)) := (multipliable_fac d h hd hh).hasProd
  have ht := (hg.sub hf).abs
  refine le_of_tendsto' ht fun T => ?_
  have himg : ∀ F : ℕ → ℝ, ∏ p ∈ T, F p = ∏ q ∈ T.image ((↑) : Nat.Primes → ℕ), F q :=
    fun F => (Finset.prod_image (f := F) (s := T) (g := ((↑) : Nat.Primes → ℕ))
      (fun x _ y _ hxy => Nat.Primes.coe_nat_injective hxy)).symm
  show |∏ p ∈ T, facw d w h p - ∏ p ∈ T, fac d h p| ≤ _
  rw [himg (facw d w h), himg (fac d h)]
  apply prod_facw_sub_le d w h hd hh hw
  intro q hq
  obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hq
  exact p.2

theorem Sdw_one (d w : ℕ) (hd : 1 ≤ d) (hw : 2 ≤ w) : Sdw d w 1 = Sd d 1 := by
  rw [Sd_one d hd, Sdw]
  have h2mem : 2 ∈ (range (w + 1)).filter Nat.Prime :=
    mem_filter.mpr ⟨mem_range.mpr (by omega), Nat.prime_two⟩
  exact prod_eq_zero h2mem (by have := fac_one_two d hd; simpa [fac] using this)

/-- **R3, bottom-up form (v7.1 l.512), uniform in `H`.** For `d ≥ 1` (in particular `d ≥ 2`) and
every `ε > 0` there is `w₀` such that for all `w ≥ w₀` and all `H ≥ 1`,
`H⁻¹ ∑_{1≤h≤H} |𝔖_{d,w}(h) - 𝔖_d(h)|² ≤ ε`. -/
theorem singular_tail_L2_Sdw (d : ℕ) (hd : 1 ≤ d) :
    ∀ ε : ℝ, 0 < ε → ∃ w₀ : ℕ, ∀ w, w₀ ≤ w → ∀ H : ℕ, 1 ≤ H →
      avgPow H 2 (fun h => Sdw d w h - Sd d h) ≤ ε :=
  tail_L2_of d (Sdw d) (fun w hw => Sdw_one d w hd hw)
    (fun w h hw hh => Sdw_sub_Sd_le d w h hd hh hw)

/-- **R3 in the form used at v7.1 l.512**: along any `w = w(X) → ∞` and any scale `H = H(X)`,
`‖𝔖_{d,w(X)} - 𝔖_d‖²_{L²(h ≤ H(X))} → 0` as `X → ∞`. -/
theorem singular_tail_Sdw_tendsto (d : ℕ) (hd : 1 ≤ d) (w : ℝ → ℕ) (hw : Tendsto w atTop atTop)
    (H : ℝ → ℕ) :
    Tendsto (fun X => avgPow (H X) 2 (fun h => Sdw d (w X) h - Sd d h)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨w₀, hw₀⟩ := singular_tail_L2_Sdw d hd (ε / 2) (by positivity)
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp (hw.eventually (eventually_ge_atTop w₀))
  refine ⟨X₀, fun X hX => ?_⟩
  have hnn : 0 ≤ avgPow (H X) 2 (fun h => Sdw d (w X) h - Sd d h) := by
    unfold avgPow
    exact mul_nonneg (by positivity) (sum_nonneg fun h _ => by positivity)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  rcases Nat.eq_zero_or_pos (H X) with h0 | hpos
  · rw [h0]; simp [avgPow]; exact hε
  · exact lt_of_le_of_lt (hw₀ (w X) (hX₀ X hX) (H X) hpos) (by linarith)

end H4P.HL.C3
