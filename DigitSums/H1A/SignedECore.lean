import Mathlib
import DigitSums.H1A.SignedOneCore
/-!
# Signed smoothed major arc with main term proportional to the length (`SignedECore`)

Duet A's `SignedOne.signed_core` bounds `Σ_χ ‖Σ_n f_χ(n) trap(n)‖` by `C x (log x)^D (x^{-1/200} + E)`,
proportional to the location `x`.  Boxes of length `Y = X^{999/1000}` (v4.3 ll. 1062–1072, Mellin
bound `C Y₀ x^{σ-1} …`) need the main term proportional to `b − a`.  This file re-assembles the
same proof (same inputs `GapLetter.Inputs`, same contour bound `char_contour_bound`, same zero
counting), keeping `(b − a)` in the main term:

`signed_core_len` : `Σ_χ ‖Σ' f_χ(n) trap(n)‖ ≤ C L^D (x·x^{-1/200} + (b − a)(x^{-1/200} + e^{-cL/X(L)}))`.
-/

namespace SignedE

open Complex Set SignedOne
open scoped Classical

noncomputable section

set_option maxHeartbeats 4000000 in
/-- **Signed major arc (smoothed), all characters modulo `2^k`, main term proportional to `b − a`.** -/
theorem signed_core_len (hin : GapLetter.Inputs) :
    ∃ c > (0 : ℝ), ∃ (C : ℝ) (D : ℕ), ∀ (k : ℕ) (x a b h : ℝ), 1 ≤ k → Real.exp 250 ≤ x →
      (2 : ℝ) ^ k ≤ x ^ (1 / 100 : ℝ) → x ≤ a → a + 2 * h ≤ b → b ≤ 2 * x →
      x ^ (998 / 1000 : ℝ) ≤ h →
      ∀ (f : DirichletCharacter ℂ (2 ^ k) → ℕ → ℂ) (Nf : DirichletCharacter ℂ (2 ^ k) → ℂ → ℂ),
      FamilyOK f Nf →
      ∑ χ : DirichletCharacter ℂ (2 ^ k), ‖∑' n : ℕ, f χ n * ((trap a b h n : ℝ) : ℂ)‖ ≤
        C * Real.log x ^ D * (x * x ^ (-(1 / 200) : ℝ) + (b - a) * (x ^ (-(1 / 200) : ℝ) +
          Real.exp (-(c * Real.log x / GapLetter.Xz (Real.log x))))) := by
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
  -- assemble (main term kept proportional to `b - a`)
  set E : ℝ := Real.exp (-(3 / 16 * cZ * L / GapLetter.Xz L)) with hE
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  have hxpow0 : 0 ≤ x ^ (-(1 / 200) : ℝ) := by positivity
  have hcoef : 5 / 4 * (4 * Real.exp 1 * Real.exp (C0k k N x) * 3 * (b - a)) ≤
      K2 * L ^ 8 * (b - a) := by
    rw [hK2]
    have he3 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    calc 5 / 4 * (4 * Real.exp 1 * Real.exp (C0k k N x) * 3 * (b - a))
        ≤ 5 / 4 * (4 * Real.exp 1 * (512 * Real.exp 2 * L ^ 8) * 3 * (b - a)) := by gcongr
      _ = 7680 * Real.exp 1 ^ 3 * L ^ 8 * (b - a) := by rw [he3]; ring
  have hesum0 : ∀ χ, 0 ≤ ∑ j ∈ Finset.range (2 * N), e χ j := fun χ =>
    Finset.sum_nonneg fun j _ => (Real.exp_pos _).le
  have hK10 : 0 ≤ K1 := by rw [hK1]; positivity
  have hK20 : 0 ≤ K2 := by rw [hK2]; positivity
  have hpi : 0 ≤ 1 / (2 * Real.pi) := by positivity
  set K3 : ℝ := K2 * (9 * Real.exp 1 ^ 2 * B) with hK3
  have hK30 : 0 ≤ K3 := by rw [hK3]; positivity
  set A : ℝ := L ^ (9 + D0) with hA
  have hA0 : 0 ≤ A := by positivity
  have hL9 : L ^ 8 ≤ A := pow_le_pow_right₀ hL1 (by omega)
  have hLD : L ^ 8 * L ^ (D0 + 1) = A := by rw [hA, ← pow_add]; congr 1; omega
  set u : ℝ := x * x ^ (-(1 / 200) : ℝ) with hu
  set v : ℝ := (b - a) * x ^ (-(1 / 200) : ℝ) with hv
  set w : ℝ := (b - a) * E with hw
  have hu0 : 0 ≤ u := by positivity
  have hv0 : 0 ≤ v := mul_nonneg hba0 hxpow0
  have hw0 : 0 ≤ w := mul_nonneg hba0 hE0
  calc ∑ χ : DirichletCharacter ℂ (2 ^ k), ‖∑' n : ℕ, f χ n * ((trap a b h n : ℝ) : ℂ)‖
      ≤ ∑ χ : DirichletCharacter ℂ (2 ^ k), (1 / (2 * Real.pi)) * (T1 + T3 +
          K2 * L ^ 8 * (b - a) * ∑ j ∈ Finset.range (2 * N), e χ j) := by
        refine Finset.sum_le_sum fun χ _ => (hchar χ).trans ?_
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have := mul_le_mul_of_nonneg_right hcoef (hesum0 χ)
        linarith
    _ = (1 / (2 * Real.pi)) * (card * (T1 + T3) + K2 * L ^ 8 * (b - a) *
          ∑ χ : DirichletCharacter ℂ (2 ^ k), ∑ j ∈ Finset.range (2 * N), e χ j) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul, ← Finset.mul_sum]
    _ ≤ (1 / (2 * Real.pi)) * (K1 * L ^ 8 * (x * x ^ (-(1 / 200) : ℝ)) + K2 * L ^ 8 * (b - a) *
          (4 * x ^ (-(1 / 200) : ℝ) + 9 * Real.exp 1 *
            (Real.exp 1 * B * L ^ (D0 + 1) * E))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply add_le_add hN13
        apply mul_le_mul_of_nonneg_left _ (by positivity)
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
    _ ≤ (1 / (2 * Real.pi)) * (K1 * A * u + 4 * K2 * A * v + K3 * A * w) := by
        apply mul_le_mul_of_nonneg_left _ hpi
        have h1 : K1 * L ^ 8 * (x * x ^ (-(1 / 200) : ℝ)) ≤ K1 * A * u := by
          rw [hu, mul_assoc K1 A]; exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hL9 hu0) hK10 |>.trans_eq' (by ring)
        have h2 : K2 * L ^ 8 * (b - a) * (4 * x ^ (-(1 / 200) : ℝ)) ≤ 4 * K2 * A * v := by
          have := mul_le_mul_of_nonneg_right hL9 (mul_nonneg (mul_nonneg hK20 (by norm_num : (0:ℝ) ≤ 4)) hv0)
          rw [hv]; nlinarith
        have h3 : K2 * L ^ 8 * (b - a) * (9 * Real.exp 1 * (Real.exp 1 * B * L ^ (D0 + 1) * E)) =
            K3 * A * w := by rw [hK3, ← hLD, hw]; ring
        have e : K2 * L ^ 8 * (b - a) * (4 * x ^ (-(1 / 200) : ℝ) + 9 * Real.exp 1 *
            (Real.exp 1 * B * L ^ (D0 + 1) * E)) = K2 * L ^ 8 * (b - a) * (4 * x ^ (-(1 / 200) : ℝ))
            + K2 * L ^ 8 * (b - a) * (9 * Real.exp 1 * (Real.exp 1 * B * L ^ (D0 + 1) * E)) := by ring
        rw [e, h3]; linarith
    _ ≤ (1 / (2 * Real.pi)) * (K1 + K2 * 4 + K3) * L ^ (9 + D0) * (u + (b - a) * (x ^ (-(1 / 200) : ℝ) + E)) := by
        rw [show (1 / (2 * Real.pi)) * (K1 + K2 * 4 + K3) * L ^ (9 + D0) * (u + (b - a) *
          (x ^ (-(1 / 200) : ℝ) + E)) = (1 / (2 * Real.pi)) * ((K1 + K2 * 4 + K3) * A * (u + v + w)) by
            rw [hA, hv, hw]; ring]
        apply mul_le_mul_of_nonneg_left _ hpi
        have p1 := mul_nonneg (mul_nonneg hK10 hA0) (add_nonneg hv0 hw0)
        have p2 := mul_nonneg (mul_nonneg hK20 hA0) (add_nonneg hu0 hw0)
        have p3 := mul_nonneg (mul_nonneg hK30 hA0) (add_nonneg hu0 hv0)
        nlinarith

end

end SignedE

#print axioms SignedE.signed_core_len
