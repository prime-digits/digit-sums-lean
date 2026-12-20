import DigitSums.H4P.HL.UR.CubeBox.IntMCRegP

/-!
# Guard count for the corner family, part A (G3-CORNERS §6 ¶3): the generic pieces

* `guard_mainG`: `H4.Int.claim_guard_main` with the law `jw`, its weight `Wext`, the normalizer
  `Z` and the evaluated polynomial abstracted (the proof is the INT one, verbatim). It is
  instantiated with `MC.jwP` (the `S⁺` law) and `n ↦ P(m n + ρ ι)` (a label polynomial).
* `guard_countF`: `H4.IntU.guard_countU` with the polynomial quantified **after** `ν₀`, for
  every `Q` of degree `d` whose leading coefficient is in `(0, Lc]` (the proof of `guard_countU`
  uses `P` only through its degree and its leading coefficient). So it applies to the label
  polynomials `P(m x + ρ ι)` (leading coefficient `a_d m^d ≤ a_d b^d`), which vary with `ν`.
-/

open Finset Polynomial

namespace H4P.HL.UR.DC.IntMC

open H4P.HL.UR.DC.CubeBox H4P.HL.UR.DC.MultiCorner
open H4 H4.Int H4.IntU
open scoped Classical

set_option maxHeartbeats 2000000 in
/-- `claim_guard_main` with the law, weight, normalizer and polynomial abstracted. -/
theorem guard_mainG (ct : Ctx) (J Wx : ℤ → ℕ → ℝ) (Zc : ℝ) (f : ℤ → ℤ) (l : ℕ) (θ Bm Bs Bc : ℝ)
    (hJ : ∀ x M, J x M = Wx x M / Zc / (4 * (ct.Xn : ℝ) * ct.Mset.card))
    (hJ0 : ∀ x M, 0 ≤ J x M) (hZ0 : 0 ≤ Zc)
    (hWout : ∀ (n : ℤ) M, ¬ (0 ≤ n ∧ n < 4 * (ct.Xn : ℤ)) → Wx n M = 0)
    (hmass : ∑ x ∈ range (4 * ct.Xn),
      |∑ M ∈ ct.Mset, J x M - ((4 * ct.Xn : ℕ) : ℝ)⁻¹| ≤ Bm)
    (hstab : ∀ u ∈ ct.ubox, ∀ y < ct.Y, ∑ x ∈ Ico (-(ct.Xn : ℤ)) (5 * ct.Xn), ∑ M ∈ ct.Mset,
        |Wx (ct.pos x M u y) M - Wx x M| / Zc /
          (4 * (ct.Xn : ℝ) * ct.Mset.card) ≤ Bs)
    (hcount : (((range (4 * ct.Xn)).filter (fun n : ℕ =>
        dist1 (((f (n : ℤ) : ℤ) : ℝ) / (ct.b : ℝ) ^ l) ≤ θ)).card : ℝ)
          / (4 * (ct.b : ℝ) ^ ct.ν) ≤ Bc)
    (hB : 0 ≤ Bc + Bm + Bs) :
    ∑ x ∈ range (4 * ct.Xn), ∑ M ∈ ct.Mset, J x M *
        (((ct.ubox ×ˢ range ct.Y).filter (fun uy =>
          dist1 (((f (ct.pos x M uy.1 uy.2) : ℤ) : ℝ) / (ct.b : ℝ) ^ l) ≤ θ)).card : ℝ) /
        ((∏ h : Fin ct.H, (ct.R h : ℝ)) * ct.Y) ≤ Bc + Bm + Bs := by
  set D : ℝ := (∏ h : Fin ct.H, (ct.R h : ℝ)) * ct.Y with hD
  set mk : ℤ → ℝ := fun n =>
    if dist1 (((f n : ℤ) : ℝ) / (ct.b : ℝ) ^ l) ≤ θ then 1 else 0 with hmk
  have hmk01 : ∀ n, 0 ≤ mk n ∧ mk n ≤ 1 := by
    intro n; simp only [hmk]; split_ifs <;> norm_num
  set den : ℝ := 4 * (ct.Xn : ℝ) * ct.Mset.card with hden
  have hden0 : 0 ≤ den := by positivity
  set box := ct.ubox ×ˢ range ct.Y with hbox
  set F : (Fin ct.H → ℕ) × ℕ → ℝ := fun uy =>
    ∑ x ∈ range (4 * ct.Xn), ∑ M ∈ ct.Mset, J x M * mk (ct.pos x M uy.1 uy.2) with hF
  have hcardF : ∀ (x : ℕ) (M : ℕ), (((ct.ubox ×ˢ range ct.Y).filter (fun uy =>
          dist1 (((f (ct.pos x M uy.1 uy.2) : ℤ) : ℝ) / (ct.b : ℝ) ^ l) ≤ θ)).card : ℝ)
        = ∑ uy ∈ box, mk (ct.pos x M uy.1 uy.2) := by
    intro x M
    rw [Finset.natCast_card_filter]
  have e : ∑ x ∈ range (4 * ct.Xn), ∑ M ∈ ct.Mset, J x M *
        (((ct.ubox ×ˢ range ct.Y).filter (fun uy =>
          dist1 (((f (ct.pos x M uy.1 uy.2) : ℤ) : ℝ) / (ct.b : ℝ) ^ l) ≤ θ)).card : ℝ) / D
      = ∑ uy ∈ box, F uy / D := by
    calc _ = ∑ x ∈ range (4 * ct.Xn), ∑ M ∈ ct.Mset, ∑ uy ∈ box,
          J x M * mk (ct.pos x M uy.1 uy.2) / D := by
          refine sum_congr rfl fun x _ => sum_congr rfl fun M _ => ?_
          rw [hcardF, mul_sum, sum_div]
      _ = ∑ x ∈ range (4 * ct.Xn), ∑ uy ∈ box, ∑ M ∈ ct.Mset,
          J x M * mk (ct.pos x M uy.1 uy.2) / D :=
          sum_congr rfl fun x _ => sum_comm
      _ = ∑ uy ∈ box, ∑ x ∈ range (4 * ct.Xn), ∑ M ∈ ct.Mset,
          J x M * mk (ct.pos x M uy.1 uy.2) / D := sum_comm
      _ = _ := by
          refine sum_congr rfl fun uy _ => ?_
          simp only [hF, sum_div]
  rw [e]
  have hFb : ∀ uy ∈ box, F uy ≤ Bc + Bm + Bs := by
    rintro ⟨u, y⟩ huy
    rw [hbox, mem_product, mem_range] at huy
    obtain ⟨hu, hy⟩ := huy
    set S : ℕ → ℤ := fun M => (∑ h : Fin ct.H, ct.q h M * (u h : ℤ)) + (ct.Q : ℤ) * y with hS
    have hpos : ∀ (x : ℤ) M, ct.pos x M u y = x + S M := by
      intro x M; simp only [Ctx.pos, hS]; ring
    have hA : ∀ (x : ℕ) M, J x M * mk (ct.pos x M u y) ≤
        J ((x : ℤ) + S M) M * mk ((x : ℤ) + S M) +
          |Wx (ct.pos x M u y) M - Wx x M| / Zc / den := by
      intro x M
      rw [hpos]
      have hj : J x M - J ((x : ℤ) + S M) M ≤
          |Wx ((x : ℤ) + S M) M - Wx x M| / Zc / den := by
        rw [hJ, hJ, ← sub_div, ← sub_div]
        apply div_le_div_of_nonneg_right _ hden0
        apply div_le_div_of_nonneg_right _ hZ0
        rw [abs_sub_comm]; exact le_abs_self _
      have h0 : 0 ≤ |Wx ((x : ℤ) + S M) M - Wx x M| / Zc / den := by
        positivity
      obtain ⟨m0, m1⟩ := hmk01 ((x : ℤ) + S M)
      have hjn := hJ0 x M
      have hjn' := hJ0 ((x : ℤ) + S M) M
      nlinarith
    have hB2 : ∑ x ∈ range (4 * ct.Xn), ∑ M ∈ ct.Mset,
        |Wx (ct.pos x M u y) M - Wx x M| / Zc / den ≤ Bs := by
      refine le_trans ?_ (hstab u hu y hy)
      have hinj : Set.InjOn (fun x : ℕ => (x : ℤ)) (range (4 * ct.Xn)) := by
        intro a _ c _ h; simpa using h
      rw [← Finset.sum_image (f := fun x : ℤ => ∑ M ∈ ct.Mset,
        |Wx (ct.pos x M u y) M - Wx x M| / Zc / den) hinj]
      apply sum_le_sum_of_subset_of_nonneg
      · intro n hn
        rw [mem_image] at hn
        obtain ⟨x, hx, rfl⟩ := hn
        rw [mem_range] at hx
        rw [mem_Ico]
        constructor <;> push_cast <;> omega
      · intro _ _ _; exact sum_nonneg fun _ _ => by positivity
    set g : ℕ → ℤ → ℝ := fun M n => J n M * mk n with hg
    have hC : ∑ x ∈ range (4 * ct.Xn), ∑ M ∈ ct.Mset, J ((x : ℤ) + S M) M * mk ((x : ℤ) + S M)
        ≤ ∑ x ∈ range (4 * ct.Xn), ∑ M ∈ ct.Mset, J x M * mk x := by
      rw [sum_comm, sum_comm (s := range (4 * ct.Xn))]
      refine sum_le_sum fun M _ => ?_
      refine claim_guard_shift (4 * ct.Xn) (g M) (fun n => ?_) (fun n hn => ?_) (S M)
      · exact mul_nonneg (hJ0 n M) (hmk01 n).1
      · simp only [hg]
        rw [hJ, hWout n M (by push_cast at hn ⊢; exact hn)]
        simp
    have hNr : ((4 * ct.Xn : ℕ) : ℝ) = 4 * (ct.b : ℝ) ^ ct.ν := by
      simp [Ctx.Xn]
    have hD' : ∑ x ∈ range (4 * ct.Xn), ∑ M ∈ ct.Mset, J x M * mk x ≤ Bc + Bm := by
      have h1 : ∀ x ∈ range (4 * ct.Xn), ∑ M ∈ ct.Mset, J x M * mk x ≤
          mk x * ((4 * ct.Xn : ℕ) : ℝ)⁻¹ +
            |∑ M ∈ ct.Mset, J x M - ((4 * ct.Xn : ℕ) : ℝ)⁻¹| := by
        intro x _
        rw [← sum_mul]
        obtain ⟨m0, m1⟩ := hmk01 x
        have := le_abs_self (∑ M ∈ ct.Mset, J x M - ((4 * ct.Xn : ℕ) : ℝ)⁻¹)
        have hs0 : 0 ≤ ∑ M ∈ ct.Mset, J x M := sum_nonneg fun M _ => hJ0 x M
        have hab := abs_nonneg (∑ M ∈ ct.Mset, J x M - ((4 * ct.Xn : ℕ) : ℝ)⁻¹)
        have h3 : mk x * (∑ M ∈ ct.Mset, J x M - ((4 * ct.Xn : ℕ) : ℝ)⁻¹)
            ≤ mk x * |∑ M ∈ ct.Mset, J x M - ((4 * ct.Xn : ℕ) : ℝ)⁻¹| :=
          mul_le_mul_of_nonneg_left this m0
        have h4 := mul_le_of_le_one_left hab m1
        linarith
      refine (sum_le_sum h1).trans ?_
      rw [sum_add_distrib]
      have h2 : ∑ x ∈ range (4 * ct.Xn), mk x * ((4 * ct.Xn : ℕ) : ℝ)⁻¹ ≤ Bc := by
        rw [← sum_mul, ← div_eq_mul_inv, hNr]
        refine le_trans (le_of_eq ?_) hcount
        congr 1
        rw [Finset.natCast_card_filter]
      linarith
    calc F (u, y) ≤ ∑ x ∈ range (4 * ct.Xn), ∑ M ∈ ct.Mset,
          (J ((x : ℤ) + S M) M * mk ((x : ℤ) + S M) +
            |Wx (ct.pos x M u y) M - Wx x M| / Zc / den) :=
          sum_le_sum fun x _ => sum_le_sum fun M _ => hA x M
      _ = ∑ x ∈ range (4 * ct.Xn), ∑ M ∈ ct.Mset, J ((x : ℤ) + S M) M * mk ((x : ℤ) + S M)
          + ∑ x ∈ range (4 * ct.Xn), ∑ M ∈ ct.Mset,
            |Wx (ct.pos x M u y) M - Wx x M| / Zc / den := by
          rw [← sum_add_distrib]
          exact sum_congr rfl fun x _ => sum_add_distrib
      _ ≤ (Bc + Bm) + Bs := add_le_add (hC.trans hD') hB2
  have hcardbox : (box.card : ℝ) = D := by
    simp only [hbox, Ctx.ubox, card_product, Fintype.card_piFinset, card_range, hD]
    push_cast
    rfl
  have hD0 : 0 ≤ D := by rw [← hcardbox]; positivity
  calc ∑ uy ∈ box, F uy / D ≤ ∑ uy ∈ box, (Bc + Bm + Bs) / D :=
        sum_le_sum fun uy huy => div_le_div_of_nonneg_right (hFb uy huy) hD0
    _ = D * (Bc + Bm + Bs) / D := by
        rw [sum_const, nsmul_eq_mul, hcardbox, mul_div_assoc]
    _ ≤ Bc + Bm + Bs := by
        rcases hD0.lt_or_eq with h | h
        · rw [mul_div_cancel_left₀ _ h.ne']
        · rw [← h]; simpa using hB

set_option maxHeartbeats 2000000 in
/-- `guard_countU` with the polynomial after `ν₀`: every `Q` of degree `d` with leading
coefficient in `(0, Lc]`. -/
theorem guard_countF (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 1 ≤ d) (ε : ℝ) (hε : 0 < ε)
    (hε1 : ε ≤ 1) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ Lc : ℝ, ∀ CP : ℕ, ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ Q : ℤ[X],
      Q.natDegree = d → 0 < Q.leadingCoeff → (Q.leadingCoeff : ℝ) ≤ Lc →
      ∀ l : ℕ, (ν : ℝ) ≤ l → (l : ℝ) ≤ d * ν + CP - ε * ν → ∀ η : ℝ, 0 ≤ η →
      (((Finset.range (4 * b ^ ν)).filter (fun n : ℕ =>
          dist1 (((Q.eval (n : ℤ) : ℤ) : ℝ) / (b : ℝ) ^ l) ≤ η)).card : ℝ) / (4 * (b : ℝ) ^ ν)
        ≤ 2 * η + 12 * ((b : ℝ) ^ ν) ^ (-τ) := by
  obtain ⟨Cp, Kp, hCp, hKp, hPAC⟩ := H4.poly_arc_count d hd
  have hdr : (1 : ℝ) ≤ d := by exact_mod_cast hd
  set τ : ℝ := ε / (2 * (2 * Kp + d + 1)) with hτ
  have hden : 0 < 2 * (2 * Kp + d + 1) := by positivity
  have hτ0 : 0 < τ := by positivity
  have hτd : (2 * Kp + d) * τ ≤ ε / 2 := by
    rw [hτ, mul_div_assoc', div_le_div_iff₀ hden (by norm_num)]; nlinarith
  have hs1 : 0 < 1 - 2 * τ * Kp := by
    have : 2 * τ * Kp ≤ (2 * Kp + d) * τ := by nlinarith
    linarith
  have hs2 : 0 < 1 - (2 * Kp + 1) * τ := by
    have : (2 * Kp + 1) * τ ≤ (2 * Kp + d) * τ := by nlinarith
    linarith
  refine ⟨τ, hτ0, ?_⟩
  intro Lc CP
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have hb0 : (0 : ℝ) < b := by linarith
  obtain ⟨νa, hνa⟩ := claim_guard_tend b hb (2 * τ) (by positivity) 2
  obtain ⟨νb, hνb⟩ := claim_guard_tend b hb _ hs1 Cp
  obtain ⟨νc, hνc⟩ := claim_guard_tend b hb _ hs2 (Cp * max Lc 0 + 1)
  obtain ⟨νd, hνd⟩ := claim_guard_tend b hb (ε / 2) (by positivity) (Cp * (b : ℝ) ^ CP + 1)
  refine ⟨max (max νa νb) (max νc νd), fun ν hν Q hQd hlead hLc l hl1 hl2 η hη => ?_⟩
  subst hQd
  set P := Q with hPQ
  set d := P.natDegree with hdd
  have had : (0 : ℝ) < (P.leadingCoeff : ℝ) := by exact_mod_cast hlead
  have hνa' := hνa ν (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hν)
  have hνb' := hνb ν (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hν)
  have hνc' := hνc ν (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν)
  have hνd' := hνd ν (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hν)
  set X : ℝ := (b : ℝ) ^ ν with hX
  have hX1 : 1 ≤ X := one_le_pow₀ hb1.le
  have hX0 : 0 < X := by linarith
  set T : ℝ := X ^ (2 * τ) with hT
  set H' : ℕ := ⌊X ^ τ⌋₊ with hH'
  have hXτ1 : 1 ≤ X ^ τ := Real.one_le_rpow hX1 hτ0.le
  have hH'1 : 1 ≤ H' := (Nat.one_le_floor_iff _).2 hXτ1
  have hH'le : (H' : ℝ) ≤ X ^ τ := Nat.floor_le (by positivity)
  have hH'lt : X ^ τ < (H' : ℝ) + 1 := Nat.lt_floor_add_one _
  have hTK : T ^ Kp = X ^ (2 * τ * Kp) := by
    rw [hT, ← Real.rpow_mul hX0.le]
  have hNr : ((4 * b ^ ν : ℕ) : ℝ) = 4 * X := by push_cast; rfl
  have hCT : Cp * T ^ Kp ≤ X := by
    rw [hTK]
    calc Cp * X ^ (2 * τ * Kp) ≤ X ^ (1 - 2 * τ * Kp) * X ^ (2 * τ * Kp) :=
          mul_le_mul_of_nonneg_right hνb' (by positivity)
      _ = X := by rw [← Real.rpow_add hX0]; simp
  have hbl : X ≤ (b : ℝ) ^ l := by
    rw [hX]; exact pow_le_pow_right₀ hb1.le (by exact_mod_cast hl1)
  have hbl2 : (b : ℝ) ^ l ≤ X ^ d * (b : ℝ) ^ CP * (X ^ ε)⁻¹ := by
    have h1 : (b : ℝ) ^ ((d : ℝ) * ν) = X ^ d := by
      rw [mul_comm, Real.rpow_mul hb0.le, Real.rpow_natCast, Real.rpow_natCast]
    have h2 : (b : ℝ) ^ (ε * ν) = X ^ ε := by
      rw [mul_comm, Real.rpow_mul hb0.le, Real.rpow_natCast]
    have h3 : (b : ℝ) ^ ((CP : ℕ) : ℝ) = (b : ℝ) ^ CP := Real.rpow_natCast _ _
    calc (b : ℝ) ^ l = (b : ℝ) ^ ((l : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ (b : ℝ) ^ ((d : ℝ) * ν + CP - ε * ν) := Real.rpow_le_rpow_of_exponent_le hb1.le hl2
      _ = _ := by rw [Real.rpow_sub hb0, Real.rpow_add hb0, h1, h2, h3, div_eq_mul_inv]
  have hcard := hPAC (4 * b ^ ν) H' T η 0 (fun i => (P.coeff i : ℝ) / (b : ℝ) ^ l) hνa'
    (by rw [hNr]; linarith) hH'1 hη (by
      intro q hq1 hqle
      have hqle' : (q : ℝ) ≤ Cp * X ^ ((2 * Kp + 1) * τ) := by
        refine hqle.trans ?_
        rw [hTK, mul_assoc]
        apply mul_le_mul_of_nonneg_left _ hCp.le
        calc X ^ (2 * τ * Kp) * (H' : ℝ) ≤ X ^ (2 * τ * Kp) * X ^ τ :=
              mul_le_mul_of_nonneg_left hH'le (by positivity)
          _ = _ := by rw [← Real.rpow_add hX0]; ring_nf
      have hLc' : (P.leadingCoeff : ℝ) ≤ max Lc 0 := hLc.trans (le_max_left _ _)
      have hqa : (q : ℝ) * P.leadingCoeff < X := by
        calc (q : ℝ) * P.leadingCoeff ≤ Cp * X ^ ((2 * Kp + 1) * τ) * max Lc 0 :=
              mul_le_mul hqle' hLc' had.le (by positivity)
          _ < (Cp * max Lc 0 + 1) * X ^ ((2 * Kp + 1) * τ) := by
              have : 0 < X ^ ((2 * Kp + 1) * τ) := by positivity
              nlinarith
          _ ≤ X ^ (1 - (2 * Kp + 1) * τ) * X ^ ((2 * Kp + 1) * τ) :=
              mul_le_mul_of_nonneg_right hνc' (by positivity)
          _ = X := by rw [← Real.rpow_add hX0]; simp
      have hcd : (q : ℝ) * ((P.coeff d : ℝ) / (b : ℝ) ^ l)
          = (((q * P.leadingCoeff : ℤ)) : ℝ) / ((b ^ l : ℕ) : ℝ) := by
        rw [Polynomial.leadingCoeff]; push_cast; ring
      have hfr := claim_guard_dist1_frac (q * P.leadingCoeff) (b ^ l)
        (mul_pos (by exact_mod_cast hq1) hlead) (by
          have : (((q * P.leadingCoeff : ℤ)) : ℝ) < ((b ^ l : ℕ) : ℝ) := by
            push_cast; linarith
          exact_mod_cast this)
      show _ < dist1 ((q : ℝ) * ((P.coeff d : ℝ) / (b : ℝ) ^ l))
      rw [hcd]
      refine lt_of_lt_of_le ?_ hfr
      have hblpos : (0 : ℝ) < (b : ℝ) ^ l := by positivity
      have hnum : Cp * T ^ Kp * (H' : ℝ) ^ d ≤ Cp * X ^ (ε / 2) := by
        rw [hTK, mul_assoc]
        apply mul_le_mul_of_nonneg_left _ hCp.le
        calc X ^ (2 * τ * Kp) * (H' : ℝ) ^ d ≤ X ^ (2 * τ * Kp) * (X ^ τ) ^ d :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hH'le d) (by positivity)
          _ = X ^ ((2 * Kp + d) * τ) := by
              rw [← Real.rpow_natCast (X ^ τ) d, ← Real.rpow_mul hX0.le, ← Real.rpow_add hX0]
              ring_nf
          _ ≤ X ^ (ε / 2) := Real.rpow_le_rpow_of_exponent_le hX1 hτd
      have hNd : X ^ d ≤ ((4 * b ^ ν : ℕ) : ℝ) ^ d := by
        rw [hNr]; exact pow_le_pow_left₀ hX0.le (by linarith) d
      have hXd : 0 < X ^ d := by positivity
      have hXe : X ^ ε = X ^ (ε / 2) * X ^ (ε / 2) := by
        rw [← Real.rpow_add hX0]; ring_nf
      have hkey : Cp * X ^ (ε / 2) * (b : ℝ) ^ l < X ^ d := by
        have h1 : Cp * X ^ (ε / 2) * (b : ℝ) ^ l
            ≤ Cp * X ^ (ε / 2) * (X ^ d * (b : ℝ) ^ CP * (X ^ ε)⁻¹) :=
          mul_le_mul_of_nonneg_left hbl2 (by positivity)
        have h2 : Cp * X ^ (ε / 2) * (X ^ d * (b : ℝ) ^ CP * (X ^ ε)⁻¹)
            = X ^ d * (Cp * (b : ℝ) ^ CP) / X ^ (ε / 2) := by
          rw [hXe]; field_simp
        have h3 : X ^ d * (Cp * (b : ℝ) ^ CP) / X ^ (ε / 2) < X ^ d := by
          rw [div_lt_iff₀ (by positivity)]
          have : Cp * (b : ℝ) ^ CP < X ^ (ε / 2) := by linarith
          exact mul_lt_mul_of_pos_left this hXd
        linarith
      have hpos : (0 : ℝ) < ((4 * b ^ ν : ℕ) : ℝ) ^ d := by positivity
      rw [div_lt_div_iff₀ hpos (by positivity)]
      push_cast
      calc Cp * T ^ Kp * (H' : ℝ) ^ d * (b : ℝ) ^ l ≤ Cp * X ^ (ε / 2) * (b : ℝ) ^ l :=
            mul_le_mul_of_nonneg_right hnum hblpos.le
        _ < X ^ d := hkey
        _ ≤ _ := by rw [one_mul]; push_cast at hNd; exact hNd)
  have hfil : ((Finset.range (4 * b ^ ν)).filter (fun n : ℕ =>
          dist1 (((P.eval (n : ℤ) : ℤ) : ℝ) / (b : ℝ) ^ l) ≤ η))
      = (Finset.range (4 * b ^ ν)).filter (fun t : ℕ =>
          dist1 (∑ i ∈ Finset.range (d + 1), (fun i => (P.coeff i : ℝ) / (b : ℝ) ^ l) i *
            (t : ℝ) ^ i - 0) ≤ η) := by
    refine Finset.filter_congr fun t _ => ?_
    have : (((P.eval (t : ℤ) : ℤ) : ℝ) / (b : ℝ) ^ l) = ∑ i ∈ Finset.range (d + 1),
        (fun i => (P.coeff i : ℝ) / (b : ℝ) ^ l) i * (t : ℝ) ^ i - 0 := by
      rw [Polynomial.eval_eq_sum_range, sub_zero]
      push_cast
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [this]
  rw [hfil]
  rw [hNr] at hcard
  have h4X : 0 < 4 * X := by linarith
  rw [div_le_iff₀ h4X]
  have hH1 : (8 : ℝ) / ((H' : ℝ) + 1) ≤ 8 * X ^ (-τ) := by
    rw [Real.rpow_neg hX0.le, div_le_iff₀ (by positivity)]
    calc (8 : ℝ) = 8 * (X ^ τ)⁻¹ * X ^ τ := by field_simp
      _ ≤ 8 * (X ^ τ)⁻¹ * ((H' : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left hH'lt.le (by positivity)
  have hlog : 1 + Real.log H' ≤ 2 * X ^ τ := by
    have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < H' by exact_mod_cast hH'1)
    linarith
  have hT2 : T = X ^ τ * X ^ τ := by rw [hT, ← Real.rpow_add hX0]; ring_nf
  have hH2 : 2 * (1 + Real.log H') / T ≤ 4 * X ^ (-τ) := by
    rw [div_le_iff₀ (by positivity), hT2, Real.rpow_neg hX0.le]
    have : 4 * (X ^ τ)⁻¹ * (X ^ τ * X ^ τ) = 4 * X ^ τ := by field_simp
    rw [this]; linarith
  have e1 : 8 * (4 * X) / ((H' : ℝ) + 1) = 4 * X * (8 / ((H' : ℝ) + 1)) := by ring
  have e2 : 2 * (4 * X) * (1 + Real.log H') / T = 4 * X * (2 * (1 + Real.log H') / T) := by ring
  calc _ ≤ 2 * η * (4 * X) + 8 * (4 * X) / ((H' : ℝ) + 1) + 2 * (4 * X) * (1 + Real.log H') / T :=
        hcard
    _ ≤ 2 * η * (4 * X) + 4 * X * (8 * X ^ (-τ)) + 4 * X * (4 * X ^ (-τ)) := by
        rw [e1, e2]
        have := mul_le_mul_of_nonneg_left hH1 h4X.le
        have := mul_le_mul_of_nonneg_left hH2 h4X.le
        linarith
    _ = (2 * η + 12 * X ^ (-τ)) * (4 * X) := by ring

end H4P.HL.UR.DC.IntMC

#print axioms H4P.HL.UR.DC.IntMC.guard_mainG
#print axioms H4P.HL.UR.DC.IntMC.guard_countF
