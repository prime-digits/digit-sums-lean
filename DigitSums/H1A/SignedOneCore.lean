import Mathlib
import DigitSums.H1A.SignedOneCount
import DigitSums.H1A.GapLetterMajor
/-!
# The signed major-arc estimate for smoothed sums (`SignedOneCore`)

Summing `char_contour_bound` over the characters modulo `2^k` and counting the blocks by zeros
(`blocks_le_zeros`, Montgomery's density bound via `GapLetter.strip_bound`, the zero-free region
`GapLetter.zfr_two_power`):

`signed_core` : for a family of coefficients `f_χ` with `|f_χ| ≤ 1` whose `L`-series is
`N_χ(s) F_χ(s)/g_χ(s)` (`N_χ` holomorphic on `Re s > 1/2`, `|N_χ| ≤ 3` on `Re s ≥ 3/4`),
`Σ_χ ‖Σ_n f_χ(n) trap(n)‖ ≤ C x (log x)^D (x^{-1/200} + exp(-c log x / X(log x)))`
uniformly for `x ≥ e^{250}`, `2^k ≤ x^{1/100}`, `x ≤ a`, `a + 2h ≤ b ≤ 2x`, `h ≥ x^{998/1000}`.
-/

namespace SignedOne

open Complex Set
open scoped Classical

noncomputable section

/-- Hypotheses on the family (`f_χ`, `N_χ`). -/
def FamilyOK {k : ℕ} (f : DirichletCharacter ℂ (2 ^ k) → ℕ → ℂ)
    (Nf : DirichletCharacter ℂ (2 ^ k) → ℂ → ℂ) : Prop :=
  ∀ χ, (∀ n, ‖f χ n‖ ≤ 1) ∧ DifferentiableOn ℂ (Nf χ) {s : ℂ | 1 / 2 < s.re} ∧
    (∀ s : ℂ, 3 / 4 ≤ s.re → ‖Nf χ s‖ ≤ 3) ∧
    (∀ s : ℂ, 1 < s.re → LSeries (f χ) s = Nf χ s * (Fχ χ s / gχ χ s))

/-! ## Numerical facts -/

lemma num_facts {k : ℕ} {x : ℝ} (hx : Real.exp 250 ≤ x) (hq : (2 : ℝ) ^ k ≤ x ^ (1 / 100 : ℝ)) :
    let N : ℕ := ⌈x ^ (1 / 30 : ℝ)⌉₊
    let L := Real.log x
    250 ≤ L ∧ 1 ≤ x ∧ x ^ (1 / 30 : ℝ) ≤ N ∧ (N : ℝ) ≤ 2 * x ^ (1 / 30 : ℝ) ∧ 1 ≤ N ∧
    16 * Λk k N ≤ L ∧ Real.exp (C0k k N x) ≤ 512 * Real.exp 2 * L ^ 8 ∧
    (2 : ℝ) ^ k * ((N : ℝ) + 6) ≤ 8 * x ^ (13 / 300 : ℝ) ∧
    (((2 : ℝ) ^ k) ^ 2 * ((N : ℝ) + 5)) ^ (3 : ℝ) ≤ (x ^ (3 / 8 : ℝ)) ^ (1 / 2 : ℝ) ∧
    GapLetter.Lz k ((N : ℝ) + 5) ≤ L := by
  intro N L
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have hL : 250 ≤ L := by show 250 ≤ Real.log x; rw [Real.le_log_iff_exp_le hx0]; exact hx
  have hx1 : 1 ≤ x := by have := Real.add_one_le_exp 250; linarith
  have hpow : ∀ a b : ℝ, x ^ a * x ^ b = x ^ (a + b) := fun a b => (Real.rpow_add hx0 a b).symm
  have hp30 : 1 ≤ x ^ (1 / 30 : ℝ) := Real.one_le_rpow hx1 (by norm_num)
  have hN1 : x ^ (1 / 30 : ℝ) ≤ N := Nat.le_ceil _
  have hN2 : (N : ℝ) ≤ 2 * x ^ (1 / 30 : ℝ) := by
    have := Nat.ceil_lt_add_one (show 0 ≤ x ^ (1 / 30 : ℝ) by positivity); linarith
  have hN1' : 1 ≤ N := by exact_mod_cast (show (1 : ℝ) ≤ N by linarith)
  have hq1 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  -- `x^{1/100} x^{1/30} = x^{13/300}`
  have hQN : (2 : ℝ) ^ k * ((N : ℝ) + 6) ≤ 8 * x ^ (13 / 300 : ℝ) := by
    have h1 : (N : ℝ) + 6 ≤ 8 * x ^ (1 / 30 : ℝ) := by linarith
    calc (2 : ℝ) ^ k * ((N : ℝ) + 6) ≤ x ^ (1 / 100 : ℝ) * (8 * x ^ (1 / 30 : ℝ)) :=
          mul_le_mul hq h1 (by positivity) (by positivity)
      _ = 8 * x ^ (13 / 300 : ℝ) := by rw [mul_left_comm, hpow]; norm_num
  have hlog8 : Real.log 8 < 2.08 := by
    have := Real.log_two_lt_d9
    have e : Real.log 8 = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
    rw [e]; linarith
  have hΛ : Λk k N ≤ Real.log 8 + 13 / 300 * L := by
    unfold Λk
    have hpos : 0 < (2 : ℝ) ^ k * ((N : ℝ) + 6) := by positivity
    calc Real.log ((2 : ℝ) ^ k * ((N : ℝ) + 6)) ≤ Real.log (8 * x ^ (13 / 300 : ℝ)) :=
          Real.log_le_log hpos hQN
      _ = Real.log 8 + 13 / 300 * L := by
          rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hx0]
  have h16 : 16 * Λk k N ≤ L := by linarith
  have hΛ0 := Λk_nonneg k N
  refine ⟨hL, hx1, hN1, hN2, hN1', h16, ?_, hQN, ?_, ?_⟩
  · -- `exp C0 ≤ 512 e² L^8`
    unfold C0k δx
    have hLpos : 0 < L := by linarith
    have e1 : 8 / (1 / Real.log x) ^ 2 = 8 * L ^ 2 := by show 8 / (1 / L) ^ 2 = 8 * L ^ 2; field_simp
    rw [e1]
    have h4 : 4 * (Λk k N + 4) ≤ L := by linarith
    have h4pos : 0 < 4 * (Λk k N + 4) := by linarith
    rw [Real.exp_add, Real.exp_add, show 3 * Real.log (8 * L ^ 2) = Real.log ((8 * L ^ 2) ^ 3) by
        rw [Real.log_pow]; norm_num,
      show 2 * Real.log (4 * (Λk k N + 4)) = Real.log ((4 * (Λk k N + 4)) ^ 2) by
        rw [Real.log_pow]; norm_num,
      Real.exp_log (by positivity), Real.exp_log (by positivity)]
    have : (4 * (Λk k N + 4)) ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ h4pos.le h4 2
    calc (8 * L ^ 2) ^ 3 * (4 * (Λk k N + 4)) ^ 2 * Real.exp 2
        ≤ (8 * L ^ 2) ^ 3 * L ^ 2 * Real.exp 2 := by gcongr
      _ = 512 * Real.exp 2 * L ^ 8 := by ring
  · -- strip condition
    have h5 : ((2 : ℝ) ^ k) ^ 2 * ((N : ℝ) + 5) ≤ 8 * x ^ (16 / 300 : ℝ) := by
      have h1 : (N : ℝ) + 5 ≤ 8 * x ^ (1 / 30 : ℝ) := by linarith
      have hq2 : ((2 : ℝ) ^ k) ^ 2 ≤ x ^ (2 / 100 : ℝ) := by
        calc ((2 : ℝ) ^ k) ^ 2 ≤ (x ^ (1 / 100 : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) hq 2
          _ = x ^ (2 / 100 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; norm_num
      calc ((2 : ℝ) ^ k) ^ 2 * ((N : ℝ) + 5) ≤ x ^ (2 / 100 : ℝ) * (8 * x ^ (1 / 30 : ℝ)) :=
            mul_le_mul hq2 h1 (by positivity) (by positivity)
        _ = 8 * x ^ (16 / 300 : ℝ) := by rw [mul_left_comm, hpow]; norm_num
    have hY : (x ^ (3 / 8 : ℝ)) ^ (1 / 2 : ℝ) = x ^ (3 / 16 : ℝ) := by
      rw [← Real.rpow_mul hx0.le]; norm_num
    rw [hY]
    calc (((2 : ℝ) ^ k) ^ 2 * ((N : ℝ) + 5)) ^ (3 : ℝ) ≤ (8 * x ^ (16 / 300 : ℝ)) ^ (3 : ℝ) :=
          Real.rpow_le_rpow (by positivity) h5 (by norm_num)
      _ = 512 * x ^ (16 / 100 : ℝ) := by
          rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hx0.le]
          norm_num
      _ ≤ x ^ (11 / 400 : ℝ) * x ^ (16 / 100 : ℝ) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          -- `512 ≤ x^{11/400}` since `log x ≥ 250`
          rw [show (512 : ℝ) = Real.exp (Real.log 512) by rw [Real.exp_log (by norm_num)],
            Real.rpow_def_of_pos hx0]
          apply Real.exp_le_exp.mpr
          have : Real.log 512 = 9 * Real.log 2 := by
            rw [show (512 : ℝ) = 2 ^ 9 by norm_num, Real.log_pow]; norm_num
          have := Real.log_two_lt_d9
          show Real.log 512 ≤ L * (11 / 400)
          nlinarith
      _ = x ^ (3 / 16 : ℝ) := by rw [hpow]; norm_num
  · -- `Lz k (N+5) ≤ L`
    unfold GapLetter.Lz
    have hpos : 0 < (2 : ℝ) ^ k * ((N : ℝ) + 5 + 3) := by positivity
    have h16 : 16 * x ^ (13 / 300 : ℝ) ≤ x := by
      have : (16 : ℝ) ≤ x ^ (287 / 300 : ℝ) := by
        rw [show (16 : ℝ) = Real.exp (Real.log 16) by rw [Real.exp_log (by norm_num)],
          Real.rpow_def_of_pos hx0]
        apply Real.exp_le_exp.mpr
        have e : Real.log 16 = 4 * Real.log 2 := by
          rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
        have := Real.log_two_lt_d9
        show Real.log 16 ≤ L * (287 / 300)
        nlinarith
      calc 16 * x ^ (13 / 300 : ℝ) ≤ x ^ (287 / 300 : ℝ) * x ^ (13 / 300 : ℝ) :=
            mul_le_mul_of_nonneg_right this (by positivity)
        _ = x := by rw [hpow]; norm_num
    have hle : (2 : ℝ) ^ k * ((N : ℝ) + 5 + 3) ≤ x := by
      have : (2 : ℝ) ^ k * ((N : ℝ) + 5 + 3) ≤ 2 * ((2 : ℝ) ^ k * ((N : ℝ) + 6)) := by
        have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
        nlinarith
      linarith
    exact Real.log_le_log hpos hle

lemma b_pow_le {x b : ℝ} (hx1 : 1 ≤ x) (hb1 : 1 ≤ b) (hbx : b ≤ 2 * x) {δ : ℝ} (hδ : 0 ≤ δ)
    (hδ1 : δ ≤ 1) (hxδ : x ^ δ = Real.exp 1) : b ^ (1 + δ + 1) ≤ 8 * Real.exp 1 * x ^ 2 := by
  have hx0 : 0 < x := by linarith
  calc b ^ (1 + δ + 1) ≤ (2 * x) ^ (1 + δ + 1) := Real.rpow_le_rpow (by linarith) hbx (by linarith)
    _ = (2 * x) ^ (2 : ℝ) * ((2 : ℝ) ^ δ * x ^ δ) := by
        rw [show (1 + δ + 1) = (2 : ℝ) + δ by ring, Real.rpow_add (by positivity),
          Real.mul_rpow (z := δ) (by norm_num) hx0.le]
    _ ≤ (2 * x) ^ (2 : ℝ) * (2 * Real.exp 1) := by
        rw [hxδ]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have : (2 : ℝ) ^ δ ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hδ1
        rw [Real.rpow_one] at this
        nlinarith [Real.exp_pos 1]
    _ = 8 * Real.exp 1 * x ^ 2 := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring

set_option maxHeartbeats 4000000 in
/-- **Signed major arc (smoothed), all characters modulo `2^k`.** -/
theorem signed_core (hin : GapLetter.Inputs) :
    ∃ c > (0 : ℝ), ∃ (C : ℝ) (D : ℕ), ∀ (k : ℕ) (x a b h : ℝ), 1 ≤ k → Real.exp 250 ≤ x →
      (2 : ℝ) ^ k ≤ x ^ (1 / 100 : ℝ) → x ≤ a → a + 2 * h ≤ b → b ≤ 2 * x →
      x ^ (998 / 1000 : ℝ) ≤ h →
      ∀ (f : DirichletCharacter ℂ (2 ^ k) → ℕ → ℂ) (Nf : DirichletCharacter ℂ (2 ^ k) → ℂ → ℂ),
      FamilyOK f Nf →
      ∑ χ : DirichletCharacter ℂ (2 ^ k), ‖∑' n : ℕ, f χ n * ((trap a b h n : ℝ) : ℂ)‖ ≤
        C * x * Real.log x ^ D * (x ^ (-(1 / 200) : ℝ) +
          Real.exp (-(c * Real.log x / GapLetter.Xz (Real.log x)))) := by
  obtain ⟨CR, hCR, hcnt⟩ := GapLetter.zbox_count hin.rvm
  obtain ⟨B, Cm, hB, hstrip⟩ := GapLetter.strip_bound hin.mont
  obtain ⟨cZ, hcZ, hzfr⟩ := GapLetter.zfr_two_power hin.iwa hin.ford
  set D0 : ℕ := ⌈max Cm 0⌉₊ with hD0
  set K1 : ℝ := 128 * Real.exp 1 + 786432 * Real.exp 1 ^ 3 with hK1
  set K2 : ℝ := 7680 * Real.exp 1 ^ 3 with hK2
  refine ⟨3 / 16 * cZ, by positivity,
    (1 / (2 * Real.pi)) * (K1 + K2 * 4 + K2 * (9 * Real.exp 1 ^ 2 * B)), 9 + D0, ?_⟩
  intro k x a b h hk hx hq hxa hab hbx hhx f Nf hfam
  obtain ⟨hL, hx1, hN1, hN2, hN1', h16, hC0, hQN, hstripc, hLz⟩ := num_facts hx hq
  set N : ℕ := ⌈x ^ (1 / 30 : ℝ)⌉₊ with hNdef
  set L := Real.log x with hLdef
  have hx0 : 0 < x := by linarith
  have hh0 : 0 < h := lt_of_lt_of_le (by positivity) hhx
  have hpow : ∀ a b : ℝ, x ^ a * x ^ b = x ^ (a + b) := fun a b => (Real.rpow_add hx0 a b).symm
  have hx8 : Real.exp 8 ≤ x := le_trans (Real.exp_le_exp.mpr (by norm_num)) hx
  obtain ⟨hδ, hδ8, _, hxδ, _⟩ := δx_facts hx8
  have hb1 : 1 ≤ b := by linarith
  have hba : b - a ≤ x := by linarith
  have hba0 : 0 ≤ b - a := by linarith
  have hbpow := b_pow_le hx1 hb1 hbx hδ.le (by linarith) hxδ
  have hQ1 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  have hL1 : 1 ≤ L := by linarith
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN1'
  set Y : ℝ := x ^ (3 / 8 : ℝ) with hY
  have hx1' : 1 < x := by
    have := Real.add_one_lt_exp (show (250 : ℝ) ≠ 0 by norm_num); linarith
  have hY1 : 1 < Y := Real.one_lt_rpow hx1' (by norm_num)
  have hYe : Real.exp 1 ≤ Y := by
    rw [hY, Real.rpow_def_of_pos hx0]; apply Real.exp_le_exp.mpr; linarith
  have hlogY : Real.log Y = 3 / 8 * L := by rw [hY, Real.log_rpow hx0]
  -- finiteness of the zero boxes
  set T : ℝ := (N : ℝ) + 5 with hT
  have hT3 : 3 ≤ T := by linarith
  have hfin : ∀ χ : DirichletCharacter ℂ (2 ^ k),
      (GapLetter.zbox χ.primitiveCharacter T).Finite := by
    intro χ
    haveI : NeZero χ.conductor := ⟨DirichletCharacter.conductor_ne_zero χ⟩
    exact (hcnt χ.conductor χ.primitiveCharacter χ.primitiveCharacter_isPrimitive T (by linarith)).1
  -- zero-free region: `η = cZ / X(Lz k T)`
  set η : ℝ := cZ / GapLetter.Xz (GapLetter.Lz k T) with hη
  have hLz169 := GapLetter.Lz_ge (k := k) hT3
  have hXpos := GapLetter.Xz_pos hLz169
  have hη0 : 0 < η := div_pos hcZ hXpos
  have hzf : ∀ χ : DirichletCharacter ℂ (2 ^ k), ∀ ρ ∈ GapLetter.zbox χ.primitiveCharacter T,
      η ≤ 1 - ρ.re := by
    intro χ ρ hρ
    exact hzfr k χ T hT3 ρ hρ.2.2.2 hρ.2.1 hρ.2.2.1
  have hS := hstrip k T Y η (by linarith) hYe hη0 hstripc hfin hzf
  -- per-character bound
  set e : DirichletCharacter ℂ (2 ^ k) → ℕ → ℝ :=
    fun χ j => Real.exp (-(3 / 8 * dk χ (tb N j) * L)) with he
  have heY : ∀ χ j, e χ j = Y ^ (-dk χ (tb N j)) := by
    intro χ j
    rw [he, hY, Real.rpow_def_of_pos (by positivity), Real.log_rpow hx0]; ring_nf; rfl
  set T1 : ℝ := 2 * ((1 + L) * (4 * b ^ (1 + δx x + 1) / h)) / N with hT1
  set T3 : ℝ := 2 * (4 * b ^ (1 + δx x + 1) / (h * (N : ℝ) ^ 2) *
    Real.exp (C0k k N x + Λk k N) * 3) with hT3d
  have hchar : ∀ χ : DirichletCharacter ℂ (2 ^ k),
      ‖∑' n : ℕ, f χ n * ((trap a b h n : ℝ) : ℂ)‖ ≤ (1 / (2 * Real.pi)) * (T1 +
        5 / 4 * (4 * Real.exp 1 * Real.exp (C0k k N x) * 3 * (b - a)) *
          ∑ j ∈ Finset.range (2 * N), e χ j + T3) := by
    intro χ
    obtain ⟨hf, hNd, hNb, hLS⟩ := hfam χ
    exact char_contour_bound hk χ hx8 hN1' hxa hh0 hab hbx h16 (f χ) hf (Nf χ) 3 hNd hNb hLS
  -- blocks by zeros
  have hblocks : ∀ χ : DirichletCharacter ℂ (2 ^ k), ∑ j ∈ Finset.range (2 * N), e χ j ≤
      2 * N * Y ^ (-(1 / 4 : ℝ)) + 9 * Real.exp 1 *
        ∑ ρ ∈ (hfin χ).toFinset.filter (fun ρ => 1 / 2 ≤ ρ.re),
          (GapLetter.zmult χ.primitiveCharacter ρ : ℝ) * Y ^ (ρ.re - 1) := by
    intro χ
    simp_rw [heY]
    refine (blocks_le_zeros hk χ (hfin χ) hY1).trans ?_
    apply add_le_add le_rfl
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro ρ hρ; simp only [Finset.mem_filter] at hρ ⊢; exact ⟨hρ.1, by linarith [hρ.2]⟩
    · intro _ _ _; positivity
  -- numerical bounds
  have hxle : ∀ p q : ℝ, p ≤ q → x ^ p ≤ x ^ q := fun p q h => Real.rpow_le_rpow_of_exponent_le hx1 h
  have hxsq : x ^ 2 = x ^ (2 : ℝ) := by rw [← Real.rpow_natCast]; norm_num
  have hN30 : x ^ (1 / 30 : ℝ) ≤ N := hN1
  have hNsq : x ^ (2 / 30 : ℝ) ≤ (N : ℝ) ^ 2 := by
    calc x ^ (2 / 30 : ℝ) = (x ^ (1 / 30 : ℝ)) ^ 2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; norm_num
      _ ≤ (N : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hN30 2
  have hexpΛ : Real.exp (Λk k N) = (2 : ℝ) ^ k * ((N : ℝ) + 6) := by
    unfold Λk; rw [Real.exp_log (by positivity)]
  have hT1b : T1 ≤ 128 * Real.exp 1 * L * x ^ (2906 / 3000 : ℝ) := by
    rw [hT1]
    have hden : 0 < h * (N : ℝ) := by positivity
    rw [show 2 * ((1 + L) * (4 * b ^ (1 + δx x + 1) / h)) / (N : ℝ) =
      8 * (1 + L) * b ^ (1 + δx x + 1) / (h * N) by field_simp; ring]
    rw [div_le_iff₀ hden]
    have hhN : x ^ (998 / 1000 : ℝ) * x ^ (1 / 30 : ℝ) ≤ h * N :=
      mul_le_mul hhx hN30 (by positivity) (by positivity)
    have hpx : x ^ (2906 / 3000 : ℝ) * (x ^ (998 / 1000 : ℝ) * x ^ (1 / 30 : ℝ)) = x ^ 2 := by
      rw [hpow, hpow, hxsq]; norm_num
    calc 8 * (1 + L) * b ^ (1 + δx x + 1) ≤ 8 * (2 * L) * (8 * Real.exp 1 * x ^ 2) := by
          gcongr; linarith
      _ = 128 * Real.exp 1 * L * (x ^ (2906 / 3000 : ℝ) *
            (x ^ (998 / 1000 : ℝ) * x ^ (1 / 30 : ℝ))) := by rw [hpx]; ring
      _ ≤ 128 * Real.exp 1 * L * (x ^ (2906 / 3000 : ℝ) * (h * N)) := by gcongr
      _ = _ := by ring
  have hT3b : T3 ≤ 786432 * Real.exp 1 ^ 3 * L ^ 8 * x ^ (2936 / 3000 : ℝ) := by
    rw [hT3d, Real.exp_add, hexpΛ]
    have hden : 0 < h * (N : ℝ) ^ 2 := by positivity
    rw [show 2 * (4 * b ^ (1 + δx x + 1) / (h * (N : ℝ) ^ 2) *
        (Real.exp (C0k k N x) * ((2 : ℝ) ^ k * ((N : ℝ) + 6))) * 3) =
      24 * b ^ (1 + δx x + 1) * Real.exp (C0k k N x) * ((2 : ℝ) ^ k * ((N : ℝ) + 6)) /
        (h * (N : ℝ) ^ 2) by field_simp; ring]
    rw [div_le_iff₀ hden]
    have hhN : x ^ (998 / 1000 : ℝ) * x ^ (2 / 30 : ℝ) ≤ h * (N : ℝ) ^ 2 :=
      mul_le_mul hhx hNsq (by positivity) (by positivity)
    have hpx : x ^ (2936 / 3000 : ℝ) * (x ^ (998 / 1000 : ℝ) * x ^ (2 / 30 : ℝ)) =
        x ^ 2 * x ^ (13 / 300 : ℝ) := by
      rw [hpow, hpow, hxsq, hpow]; norm_num
    have he3 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    calc 24 * b ^ (1 + δx x + 1) * Real.exp (C0k k N x) * ((2 : ℝ) ^ k * ((N : ℝ) + 6))
        ≤ 24 * (8 * Real.exp 1 * x ^ 2) * (512 * Real.exp 2 * L ^ 8) * (8 * x ^ (13 / 300 : ℝ)) := by
          gcongr
      _ = 786432 * Real.exp 1 ^ 3 * L ^ 8 * (x ^ 2 * x ^ (13 / 300 : ℝ)) := by rw [he3]; ring
      _ = 786432 * Real.exp 1 ^ 3 * L ^ 8 * (x ^ (2936 / 3000 : ℝ) *
            (x ^ (998 / 1000 : ℝ) * x ^ (2 / 30 : ℝ))) := by rw [hpx]
      _ ≤ 786432 * Real.exp 1 ^ 3 * L ^ 8 * (x ^ (2936 / 3000 : ℝ) * (h * (N : ℝ) ^ 2)) := by gcongr
      _ = _ := by ring
  have hcard := GapLetter.card_dc_le k
  set card : ℝ := (Fintype.card (DirichletCharacter ℂ (2 ^ k)) : ℝ) with hcarddef
  have hcard' : card ≤ x ^ (1 / 100 : ℝ) := hcard.trans hq
  have hL8 : L ≤ L ^ 8 := by
    calc L = L ^ 1 := (pow_one L).symm
      _ ≤ L ^ 8 := pow_le_pow_right₀ hL1 (by norm_num)
  have hN13 : card * (T1 + T3) ≤ K1 * L ^ 8 * (x * x ^ (-(1 / 200) : ℝ)) := by
    have hT0 : 0 ≤ T1 + T3 := by rw [hT1, hT3d]; positivity
    have hx29 : x ^ (2906 / 3000 : ℝ) ≤ x ^ (2936 / 3000 : ℝ) := hxle _ _ (by norm_num)
    have hsum : T1 + T3 ≤ (128 * Real.exp 1 + 786432 * Real.exp 1 ^ 3) * L ^ 8 *
        x ^ (2936 / 3000 : ℝ) := by
      have h1 : 128 * Real.exp 1 * L * x ^ (2906 / 3000 : ℝ) ≤
          128 * Real.exp 1 * L ^ 8 * x ^ (2936 / 3000 : ℝ) := by gcongr
      nlinarith
    have hfin' : x ^ (1 / 100 : ℝ) * x ^ (2936 / 3000 : ℝ) ≤ x * x ^ (-(1 / 200) : ℝ) := by
      rw [hpow]; nth_rewrite 2 [← Real.rpow_one x]; rw [hpow]; exact hxle _ _ (by norm_num)
    calc card * (T1 + T3) ≤ x ^ (1 / 100 : ℝ) * ((128 * Real.exp 1 + 786432 * Real.exp 1 ^ 3) *
          L ^ 8 * x ^ (2936 / 3000 : ℝ)) := mul_le_mul hcard' hsum hT0 (by positivity)
      _ = K1 * L ^ 8 * (x ^ (1 / 100 : ℝ) * x ^ (2936 / 3000 : ℝ)) := by rw [hK1]; ring
      _ ≤ K1 * L ^ 8 * (x * x ^ (-(1 / 200) : ℝ)) := by
          apply mul_le_mul_of_nonneg_left hfin' (by rw [hK1]; positivity)
  -- the block-free term
  have hNY : card * (2 * N * Y ^ (-(1 / 4 : ℝ))) ≤ 4 * x ^ (-(1 / 200) : ℝ) := by
    have hY4 : Y ^ (-(1 / 4 : ℝ)) = x ^ (-(3 / 32) : ℝ) := by
      rw [hY, ← Real.rpow_mul hx0.le]; norm_num
    rw [hY4]
    calc card * (2 * N * x ^ (-(3 / 32) : ℝ)) ≤ x ^ (1 / 100 : ℝ) * (2 * (2 * x ^ (1 / 30 : ℝ)) *
          x ^ (-(3 / 32) : ℝ)) := by gcongr
      _ = 4 * (x ^ (1 / 100 : ℝ) * x ^ (1 / 30 : ℝ) * x ^ (-(3 / 32) : ℝ)) := by ring
      _ ≤ 4 * x ^ (-(1 / 200) : ℝ) := by
          rw [hpow, hpow]; exact mul_le_mul_of_nonneg_left (hxle _ _ (by norm_num)) (by norm_num)
  -- the zero term
  have hlogQT : Real.log ((2 : ℝ) ^ k * T) ^ Cm ≤ L ^ D0 := by
    have hQT1 : 1 ≤ Real.log ((2 : ℝ) ^ k * T) := by
      have : Real.exp 1 ≤ (2 : ℝ) ^ k * T := by
        have := Real.exp_one_lt_d9; nlinarith
      rw [Real.le_log_iff_exp_le (by positivity)]; exact this
    have hQTL : Real.log ((2 : ℝ) ^ k * T) ≤ L := by
      have := hLz; unfold GapLetter.Lz at this
      exact le_trans (Real.log_le_log (by positivity) (by nlinarith)) this
    rcases le_or_gt Cm 0 with hC | hC
    · calc Real.log ((2 : ℝ) ^ k * T) ^ Cm ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hQT1 hC
        _ ≤ L ^ D0 := one_le_pow₀ hL1
    · calc Real.log ((2 : ℝ) ^ k * T) ^ Cm ≤ L ^ Cm :=
            Real.rpow_le_rpow (by linarith) hQTL hC.le
        _ ≤ L ^ (D0 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by
            rw [hD0]; exact le_trans (le_max_left _ _) (Nat.le_ceil _))
        _ = L ^ D0 := Real.rpow_natCast L D0
  have hlogY2 : Real.log Y / 2 + 1 ≤ L := by rw [hlogY]; linarith
  have hYη : Y ^ (-(η / 2)) ≤ Real.exp (-(3 / 16 * cZ * L / GapLetter.Xz L)) := by
    rw [Real.rpow_def_of_pos (by linarith), hlogY]
    apply Real.exp_le_exp.mpr
    have hXm : GapLetter.Xz (GapLetter.Lz k T) ≤ GapLetter.Xz L := GapLetter.Xz_mono hLz169 hLz
    have hXL : 0 < GapLetter.Xz L := lt_of_lt_of_le hXpos hXm
    have : cZ / GapLetter.Xz L ≤ η := by
      rw [hη]; exact div_le_div_of_nonneg_left hcZ.le hXpos hXm
    have e1 : 3 / 16 * cZ * L / GapLetter.Xz L = 3 / 16 * L * (cZ / GapLetter.Xz L) := by ring
    rw [e1]
    nlinarith
  have hzero : ∑ χ : DirichletCharacter ℂ (2 ^ k),
      ∑ ρ ∈ (hfin χ).toFinset.filter (fun ρ => 1 / 2 ≤ ρ.re),
        (GapLetter.zmult χ.primitiveCharacter ρ : ℝ) * Y ^ (ρ.re - 1) ≤
      Real.exp 1 * B * L ^ (D0 + 1) *
        Real.exp (-(3 / 16 * cZ * L / GapLetter.Xz L)) := by
    refine hS.trans ?_
    rw [pow_succ]
    have h1 : 0 ≤ Real.log Y / 2 + 1 := by rw [hlogY]; linarith
    calc Real.exp 1 * (B * Real.log ((2 : ℝ) ^ k * T) ^ Cm) * (Real.log Y / 2 + 1) * Y ^ (-(η / 2))
        ≤ Real.exp 1 * (B * L ^ D0) * L * Real.exp (-(3 / 16 * cZ * L / GapLetter.Xz L)) := by
          gcongr
      _ = _ := by ring
  -- assemble
  set E : ℝ := Real.exp (-(3 / 16 * cZ * L / GapLetter.Xz L)) with hE
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  have hxpow0 : 0 ≤ x ^ (-(1 / 200) : ℝ) := by positivity
  have hcoef : 5 / 4 * (4 * Real.exp 1 * Real.exp (C0k k N x) * 3 * (b - a)) ≤ K2 * L ^ 8 * x := by
    rw [hK2]
    have he3 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    calc 5 / 4 * (4 * Real.exp 1 * Real.exp (C0k k N x) * 3 * (b - a))
        ≤ 5 / 4 * (4 * Real.exp 1 * (512 * Real.exp 2 * L ^ 8) * 3 * x) := by gcongr
      _ = 7680 * Real.exp 1 ^ 3 * L ^ 8 * x := by rw [he3]; ring
  have hesum0 : ∀ χ, 0 ≤ ∑ j ∈ Finset.range (2 * N), e χ j := fun χ =>
    Finset.sum_nonneg fun j _ => (Real.exp_pos _).le
  calc ∑ χ : DirichletCharacter ℂ (2 ^ k), ‖∑' n : ℕ, f χ n * ((trap a b h n : ℝ) : ℂ)‖
      ≤ ∑ χ : DirichletCharacter ℂ (2 ^ k), (1 / (2 * Real.pi)) * (T1 + T3 +
          K2 * L ^ 8 * x * ∑ j ∈ Finset.range (2 * N), e χ j) := by
        refine Finset.sum_le_sum fun χ _ => (hchar χ).trans ?_
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have := mul_le_mul_of_nonneg_right hcoef (hesum0 χ)
        linarith
    _ = (1 / (2 * Real.pi)) * (card * (T1 + T3) + K2 * L ^ 8 * x *
          ∑ χ : DirichletCharacter ℂ (2 ^ k), ∑ j ∈ Finset.range (2 * N), e χ j) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul, ← Finset.mul_sum]
    _ ≤ (1 / (2 * Real.pi)) * (K1 * L ^ 8 * (x * x ^ (-(1 / 200) : ℝ)) + K2 * L ^ 8 * x *
          (card * (2 * N * Y ^ (-(1 / 4 : ℝ))) + 9 * Real.exp 1 *
            (Real.exp 1 * B * L ^ (D0 + 1) * E))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply add_le_add hN13
        apply mul_le_mul_of_nonneg_left _ (by rw [hK2]; positivity)
        calc ∑ χ : DirichletCharacter ℂ (2 ^ k), ∑ j ∈ Finset.range (2 * N), e χ j
            ≤ ∑ χ : DirichletCharacter ℂ (2 ^ k), (2 * N * Y ^ (-(1 / 4 : ℝ)) + 9 * Real.exp 1 *
              ∑ ρ ∈ (hfin χ).toFinset.filter (fun ρ => 1 / 2 ≤ ρ.re),
                (GapLetter.zmult χ.primitiveCharacter ρ : ℝ) * Y ^ (ρ.re - 1)) :=
              Finset.sum_le_sum fun χ _ => hblocks χ
          _ = card * (2 * N * Y ^ (-(1 / 4 : ℝ))) + 9 * Real.exp 1 *
              ∑ χ : DirichletCharacter ℂ (2 ^ k),
                ∑ ρ ∈ (hfin χ).toFinset.filter (fun ρ => 1 / 2 ≤ ρ.re),
                  (GapLetter.zmult χ.primitiveCharacter ρ : ℝ) * Y ^ (ρ.re - 1) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
                ← Finset.mul_sum]
          _ ≤ _ := by gcongr
    _ ≤ (1 / (2 * Real.pi)) * (K1 + K2 * 4 + K2 * (9 * Real.exp 1 ^ 2 * B)) * x *
          L ^ (9 + D0) * (x ^ (-(1 / 200) : ℝ) + E) := by
        have hL9 : L ^ 8 ≤ L ^ (9 + D0) := pow_le_pow_right₀ hL1 (by omega)
        have hLD : L ^ 8 * L ^ (D0 + 1) = L ^ (9 + D0) := by rw [← pow_add]; congr 1; omega
        have hK10 : 0 ≤ K1 := by rw [hK1]; positivity
        have hK20 : 0 ≤ K2 := by rw [hK2]; positivity
        have hpi : 0 ≤ 1 / (2 * Real.pi) := by positivity
        have h1 : K1 * L ^ 8 * (x * x ^ (-(1 / 200) : ℝ)) ≤
            K1 * x * L ^ (9 + D0) * x ^ (-(1 / 200) : ℝ) := by
          have := mul_le_mul_of_nonneg_left hL9 (mul_nonneg hK10 (mul_nonneg hx0.le hxpow0))
          nlinarith
        have h2 : K2 * L ^ 8 * x * (card * (2 * N * Y ^ (-(1 / 4 : ℝ)))) ≤
            K2 * 4 * x * L ^ (9 + D0) * x ^ (-(1 / 200) : ℝ) := by
          have hx' : 0 ≤ K2 * L ^ 8 * x := by positivity
          have := mul_le_mul_of_nonneg_left hNY hx'
          have := mul_le_mul_of_nonneg_left hL9 (mul_nonneg (mul_nonneg hK20 hx0.le)
            (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hxpow0))
          nlinarith
        have h3 : K2 * L ^ 8 * x * (9 * Real.exp 1 * (Real.exp 1 * B * L ^ (D0 + 1) * E)) =
            K2 * (9 * Real.exp 1 ^ 2 * B) * x * L ^ (9 + D0) * E := by rw [← hLD]; ring
        calc (1 / (2 * Real.pi)) * (K1 * L ^ 8 * (x * x ^ (-(1 / 200) : ℝ)) + K2 * L ^ 8 * x *
              (card * (2 * N * Y ^ (-(1 / 4 : ℝ))) + 9 * Real.exp 1 *
                (Real.exp 1 * B * L ^ (D0 + 1) * E)))
            ≤ (1 / (2 * Real.pi)) * (K1 * x * L ^ (9 + D0) * x ^ (-(1 / 200) : ℝ) +
              K2 * 4 * x * L ^ (9 + D0) * x ^ (-(1 / 200) : ℝ) +
              K2 * (9 * Real.exp 1 ^ 2 * B) * x * L ^ (9 + D0) * E) := by
              apply mul_le_mul_of_nonneg_left _ hpi
              rw [mul_add, ← h3]; linarith
          _ ≤ _ := by
              have hB0 : 0 ≤ K2 * (9 * Real.exp 1 ^ 2 * B) := by positivity
              have hxL : 0 ≤ x * L ^ (9 + D0) := by positivity
              have := mul_nonneg (mul_nonneg hK10 hxL) hE0
              have := mul_nonneg (mul_nonneg hK20 hxL) hE0
              have := mul_nonneg (mul_nonneg hB0 hxL) hxpow0
              rw [show (1 / (2 * Real.pi)) * (K1 + K2 * 4 + K2 * (9 * Real.exp 1 ^ 2 * B)) * x *
                L ^ (9 + D0) * (x ^ (-(1 / 200) : ℝ) + E) = (1 / (2 * Real.pi)) *
                ((K1 + K2 * 4 + K2 * (9 * Real.exp 1 ^ 2 * B)) * x * L ^ (9 + D0) *
                  (x ^ (-(1 / 200) : ℝ) + E)) by ring]
              apply mul_le_mul_of_nonneg_left _ hpi
              nlinarith

end

end SignedOne

#print axioms SignedOne.signed_core
