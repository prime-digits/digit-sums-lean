import DigitSums.H4P.HL.UR.CubeBox.IntMCQD2_Unif

/-!
# App. G, d = 2, §8: the glue of the path-0 labels — `GlueMCQ` PROVED, hence `BlockDelMCQ` PROVED

* `deg2_eval`, `deg2_deriv`: exact Taylor expansion at degree 2;
* `glue_identity`: `(mF_ι + aF_ι z)/U = (mF_0/U + z aF_0/U + σ_ι φ/L) + n + e`, `n ∈ ℤ`,
  `e = (a₂σ² − r_ι + r_0)/(QU) + 2a₂mσ z/U` (`r` the remainders mod `Q`);
* `floor_glue`: the `L`-digit of the shifted point is unchanged when `‖L·G‖ > L|e|`;
* `glue_count_ct`: the glue fails on at most `2^q (3 thr Y + 8Y/(H+1) + (1 + log H)/δ)` of
  `y < Y` (`H = L^99`, `δ = Y^{-1/4}`, tests of `pass9Q` at `(0, lab0)`, `v = B`);
* `eGlue_bound`, `glue_sample`: with `Y ≤ X^{1/1000}`, `L ≤ Y`, `U ≥ X^{.03}/b`, offsets
  `|σ| ≤ 2X^{1/1000}`, the error is `L|e| ≤ C₁ b X^{-1/40}` and the count is `≤ C X^{-c} Y`;
* `smallQU` (the regime makes `η₁ < 1/1000`, `χ ≤ 1`, so `Y = ⌊X^{χ^{2H} η₁}⌋ ≤ X^{1/1000}`) and
  **`glueMCQ_holds : GlueMCQ b D q`**; **`blockDelMCQ_holds : BlockDelMCQ b hb γ D q`**.
-/

open Finset Polynomial

namespace H4P.HL.UR.DC.IntMCQD2

open H4P.HL.UR.DC.CubeBox H4P.HL.UR.DC.MultiCorner H4P.HL.UR.DC.IntMC H4P.HL.UR.DC.IntMCQ
open H4.Int H4.IntQ
open scoped Classical

theorem deg2_expand (P : ℤ[X]) (hd : P.natDegree = 2) :
    P = C (P.coeff 0) + C (P.coeff 1) * X + C P.leadingCoeff * X ^ 2 := by
  conv_lhs => rw [P.as_sum_range_C_mul_X_pow, hd]
  rw [Polynomial.leadingCoeff, hd]
  simp [Finset.sum_range_succ]

theorem deg2_eval (P : ℤ[X]) (hd : P.natDegree = 2) (w σ : ℤ) :
    P.eval (w + σ) = P.eval w + σ * (derivative P).eval w + P.leadingCoeff * σ ^ 2 := by
  have hP := deg2_expand P hd
  set a := P.leadingCoeff
  set c0 := P.coeff 0
  set c1 := P.coeff 1
  rw [hP]
  simp
  ring

theorem deg2_deriv (P : ℤ[X]) (hd : P.natDegree = 2) (w σ : ℤ) :
    (derivative P).eval (w + σ) = (derivative P).eval w + 2 * P.leadingCoeff * σ := by
  have hP := deg2_expand P hd
  set a := P.leadingCoeff
  set c0 := P.coeff 0
  set c1 := P.coeff 1
  rw [hP]
  simp
  ring

theorem labP_deriv_eval (ct : Ctx) {q : ℕ} (m : ℕ) (ρ : (Fin q → Bool) → ℤ) (ι : Fin q → Bool)
    (z : ℤ) : (derivative (MC.labCtx ct m ρ ι).P).eval z
      = (m : ℤ) * (derivative ct.P).eval ((m : ℤ) * z + ρ ι) := by
  show (derivative (ct.P.comp (Polynomial.C (m : ℤ) * Polynomial.X + Polynomial.C (ρ ι)))).eval z = _
  rw [derivative_comp]
  simp

/-- an integer shift and a small real shift do not move the `L`-digit away from the integers. -/
theorem floor_glue (L : ℕ) (hL : 1 ≤ L) (G e : ℝ) (n : ℤ)
    (hfar : (L : ℝ) * |e| < H4.dist1 ((L : ℝ) * G)) :
    ⌊(L : ℝ) * Int.fract (G + n + e)⌋ = ⌊(L : ℝ) * Int.fract G⌋ := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have key : ∀ y : ℝ, ⌊(L : ℝ) * Int.fract y⌋ = ⌊(L : ℝ) * y⌋ - L * ⌊y⌋ := by
    intro y
    rw [Int.fract, mul_sub, show (L : ℝ) * (⌊y⌋ : ℝ) = (((L : ℤ) * ⌊y⌋ : ℤ) : ℝ) by push_cast; ring,
      Int.floor_sub_intCast]
  have hfr : Int.fract (G + n + e) = Int.fract (G + e) := by
    rw [show G + (n : ℝ) + e = (G + e) + n by ring, Int.fract_add_intCast]
  have hd : ∀ j : ℤ, (L : ℝ) * |e| < |(L : ℝ) * G - j| := fun j =>
    lt_of_lt_of_le hfar (round_le _ j)
  -- an integer between `x` and `x + d` is within `|d|` of `x`
  have hstep : ∀ x d : ℝ, ⌊x + d⌋ ≠ ⌊x⌋ → ∃ j : ℤ, |x - j| ≤ |d| := by
    intro x d hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine ⟨⌊x⌋, ?_⟩
      have h1 : x + d < ⌊x⌋ := by
        have := Int.lt_floor_add_one (x + d)
        have h2 : ((⌊x + d⌋ + 1 : ℤ) : ℝ) ≤ ⌊x⌋ := by exact_mod_cast hlt
        push_cast at h2; linarith
      have h3 := Int.floor_le x
      rw [abs_le]; constructor <;> cases abs_cases d <;> linarith
    · refine ⟨⌊x + d⌋, ?_⟩
      have h1 : x < ⌊x + d⌋ := by
        have := Int.lt_floor_add_one x
        have h2 : ((⌊x⌋ + 1 : ℤ) : ℝ) ≤ ⌊x + d⌋ := by exact_mod_cast hgt
        push_cast at h2; linarith
      have h3 := Int.floor_le (x + d)
      rw [abs_le]; constructor <;> cases abs_cases d <;> linarith
  have h1 : ⌊G + e⌋ = ⌊G⌋ := by
    by_contra hne
    obtain ⟨j, hj⟩ := hstep G e hne
    have := hd (L * j)
    have e1 : |(L : ℝ) * G - ((L * j : ℤ) : ℝ)| = (L : ℝ) * |G - j| := by
      push_cast; rw [← mul_sub, abs_mul, abs_of_pos hL0]
    rw [e1] at this
    have := mul_le_mul_of_nonneg_left hj hL0.le
    linarith
  have h2 : ⌊(L : ℝ) * (G + e)⌋ = ⌊(L : ℝ) * G⌋ := by
    by_contra hne
    rw [mul_add] at hne
    obtain ⟨j, hj⟩ := hstep _ _ hne
    have := hd j
    rw [abs_mul, abs_of_pos hL0] at hj
    linarith
  rw [hfr, key, key, h1, h2]


section glue

variable (ct : Ctx) {q : ℕ} (m : ℕ) (ρ : (Fin q → Bool) → ℤ) {N : ℕ} (ms : MSched ct.H N q)
  (x : ℤ) (M : ℕ) (u : Fin ct.H → ℕ) (t t' : Fin N → ℕ)

/-- the small glue error of label `ι` at `z`. -/
noncomputable def eGlue (ι : Fin q → Bool) (z : ℝ) : ℝ :=
  ((ct.P.leadingCoeff * (ρ ι - ρ (lab0 q)) ^ 2
      - ct.P.eval ((m : ℤ) * ct.zc ms.s x M u t t' (fun _ => false) + ρ (lab0 q) + (ρ ι - ρ (lab0 q)))
          % (ct.Q : ℤ)
      + ct.P.eval ((m : ℤ) * ct.zc ms.s x M u t t' (fun _ => false) + ρ (lab0 q)) % (ct.Q : ℤ) : ℤ)
      : ℝ) / ((ct.Q : ℝ) * (ct.b : ℝ) ^ C2.B ct)
  + 2 * (ct.P.leadingCoeff : ℝ) * (m : ℝ) * ((ρ ι - ρ (lab0 q) : ℤ) : ℝ) * z / (ct.b : ℝ) ^ C2.B ct

/-- **the glue identity** (PROVED): label `ι`'s point is the glued point plus an integer plus the
small error `eGlue`. -/
theorem glue_identity (hb : 2 ≤ ct.b) (hd : ct.P.natDegree = 2) (ℓ : ℝ) (ι : Fin q → Bool) (z : ℝ) :
    ∃ n : ℤ, ((MC.mF ct m ρ ms x M u t t' ((fun _ => false), ι) : ℝ)
        + (MC.aF ct m ρ ms x M u t t' ((fun _ => false), ι) : ℝ) * z) / (ct.b : ℝ) ^ C2.B ct
      = ((MC.mF ct m ρ ms x M u t t' (MC.cor0 N q) : ℝ) / (ct.b : ℝ) ^ C2.B ct
          + z * ((MC.aF ct m ρ ms x M u t t' (MC.cor0 N q) : ℝ) / (ct.b : ℝ) ^ C2.B ct)
          + ((ρ ι - ρ (lab0 q) : ℤ) : ℝ) * MCQ.phiQ ct m ρ ms ℓ x M u t t'
            / ((ct.b ^ ct.lexp ℓ : ℕ) : ℝ))
        + n + eGlue ct m ρ ms x M u t t' ι z := by
  set z0 := ct.zc ms.s x M u t t' (fun _ => false) with hz0
  set w : ℤ := (m : ℤ) * z0 + ρ (lab0 q) with hw
  set σ : ℤ := ρ ι - ρ (lab0 q) with hσ
  set a := ct.P.leadingCoeff with ha
  set D1 : ℤ := (derivative ct.P).eval w with hD1
  set Qr : ℝ := (ct.Q : ℝ) with hQr
  set U : ℝ := (ct.b : ℝ) ^ C2.B ct with hU
  have hQ0 : (0 : ℝ) < Qr := by
    rw [hQr]; unfold Ctx.Q; push_cast; exact pow_pos (by exact_mod_cast (by omega : 0 < ct.b)) _
  have hU0 : U ≠ 0 := by
    rw [hU]; exact pow_ne_zero _ (by exact_mod_cast (by omega : ct.b ≠ 0))
  set Lr : ℝ := ((ct.b ^ ct.lexp ℓ : ℕ) : ℝ) with hLr
  have hL0 : Lr ≠ 0 := by
    rw [hLr]; exact_mod_cast pow_ne_zero _ (by omega : ct.b ≠ 0)
  -- the label data
  have hwι : (m : ℤ) * z0 + ρ ι = w + σ := by rw [hw, hσ]; ring
  have hmι : MC.mF ct m ρ ms x M u t t' ((fun _ => false), ι) = ct.P.eval (w + σ) / (ct.Q : ℤ) := by
    unfold MC.mF; rw [MC.labCtx_eval, hwι]
  have hm0 : MC.mF ct m ρ ms x M u t t' (MC.cor0 N q) = ct.P.eval w / (ct.Q : ℤ) := by
    unfold MC.mF MC.cor0; rw [MC.labCtx_eval]
  have haι : MC.aF ct m ρ ms x M u t t' ((fun _ => false), ι) = (m : ℤ) * (D1 + 2 * a * σ) := by
    unfold MC.aF; rw [labP_deriv_eval, hwι, deg2_deriv _ hd]
  have ha0 : MC.aF ct m ρ ms x M u t t' (MC.cor0 N q) = (m : ℤ) * D1 := by
    unfold MC.aF MC.cor0; rw [labP_deriv_eval]
  have hdiv : ∀ v : ℤ, ((v / (ct.Q : ℤ) : ℤ) : ℝ) = ((v - v % (ct.Q : ℤ) : ℤ) : ℝ) / Qr := by
    intro v
    have := Int.emod_add_mul_ediv v (ct.Q : ℤ)
    rw [eq_div_iff hQ0.ne', hQr]
    have h2 : ((v - v % (ct.Q : ℤ) : ℤ) : ℝ) = (((ct.Q : ℤ) * (v / (ct.Q : ℤ)) : ℤ) : ℝ) := by
      congr 1; linarith
    rw [h2]; push_cast; ring
  have hPσ := deg2_eval ct.P hd w σ
  refine ⟨σ * ⌊(D1 : ℝ) / (Qr * U)⌋, ?_⟩
  have hφ : MCQ.phiQ ct m ρ ms ℓ x M u t t' = Lr * Int.fract ((D1 : ℝ) / (Qr * U)) := by
    unfold MCQ.phiQ; rfl
  rw [hφ, hmι, hm0, haι, ha0, hdiv, hdiv]
  unfold eGlue
  rw [← hz0, ← hw, ← hσ, ← ha, ← hQr, ← hU]
  rw [Int.fract]
  have hPw : ct.P.eval (w + σ) = ct.P.eval w + σ * D1 + a * σ ^ 2 := by rw [hPσ]
  rw [hPw]
  field_simp
  push_cast
  ring

set_option maxHeartbeats 1000000 in
/-- **the glue count at one sample** (PROVED): if the glue error is `≤ thr / L` along the window,
the glue fails on at most `2^q` arcs' worth of `y` (Erdős–Turán via `claim_block_deletion_arc_count`,
tests of `pass9Q` at `(0, lab0)`, `v = B`, frequencies `k L`, `k ≤ L^99`). -/
theorem glue_count_ct (hb : 2 ≤ ct.b) (hd : ct.P.natDegree = 2) (ℓ : ℝ)
    (hp : MCQ.pass9Q ct m ρ ms ℓ x M u t t') (hBE : C2.B ct ∈ C2.endpts ct ℓ) (hY1 : 1 ≤ ct.Y)
    (s : ℤ) (thr : ℝ) (hthr0 : 0 < thr) (hthr : thr ≤ 1 / 4)
    (he : ∀ y : ℕ, y < ct.Y → ∀ ι : Fin q → Bool,
      (ct.L ℓ : ℝ) * |eGlue ct m ρ ms x M u t t' ι ((y : ℝ) + s)| ≤ thr) :
    ((((Finset.range ct.Y).filter (fun y : ℕ => ∃ ι : Fin q → Bool,
          ⌊(ct.b : ℝ) ^ ct.lexp ℓ * Int.fract
            (((MC.mF ct m ρ ms x M u t t' ((fun _ => false), ι) : ℝ)
              + (MC.aF ct m ρ ms x M u t t' ((fun _ => false), ι) : ℝ) * ((y : ℝ) + s))
              / (ct.b : ℝ) ^ C2.B ct)⌋ ≠
          ⌊(ct.b : ℝ) ^ ct.lexp ℓ * Int.fract
            ((MC.mF ct m ρ ms x M u t t' (MC.cor0 N q) : ℝ) / (ct.b : ℝ) ^ C2.B ct
              + ((y : ℝ) + s) * ((MC.aF ct m ρ ms x M u t t' (MC.cor0 N q) : ℝ)
                / (ct.b : ℝ) ^ C2.B ct)
              + ((ρ ι - ρ (lab0 q) : ℤ) : ℝ) * MCQ.phiQ ct m ρ ms ℓ x M u t t'
                / ((ct.b ^ ct.lexp ℓ : ℕ) : ℝ))⌋)).card : ℕ) : ℝ)
      ≤ 2 ^ q * (3 * thr * ct.Y + 8 * ct.Y / (((ct.L ℓ ^ 99 : ℕ) : ℝ) + 1)
          + (1 + Real.log ((ct.L ℓ ^ 99 : ℕ) : ℝ)) / (ct.Y : ℝ) ^ (-(1 / 4 : ℝ))) := by
  set Ln : ℕ := ct.b ^ ct.lexp ℓ with hLn
  have hLn1 : 1 ≤ Ln := Nat.one_le_pow _ _ (by omega)
  have hLr : ((Ln : ℕ) : ℝ) = (ct.b : ℝ) ^ ct.lexp ℓ := by rw [hLn]; push_cast; ring
  have hLL : (ct.L ℓ : ℝ) = ((Ln : ℕ) : ℝ) := rfl
  have hLpos : (0 : ℝ) < (Ln : ℝ) := by exact_mod_cast (by omega : 0 < Ln)
  set U : ℝ := (ct.b : ℝ) ^ C2.B ct with hU
  have hU0 : U ≠ 0 := by rw [hU]; exact pow_ne_zero _ (by exact_mod_cast (by omega : ct.b ≠ 0))
  set a0 : ℝ := (MC.aF ct m ρ ms x M u t t' (MC.cor0 N q) : ℝ) with ha0
  set m0 : ℝ := (MC.mF ct m ρ ms x M u t t' (MC.cor0 N q) : ℝ) with hm0
  set ξ : ℝ := (Ln : ℝ) * (a0 / U) with hξ
  set βι : (Fin q → Bool) → ℝ := fun ι => (Ln : ℝ) * (m0 / U + (s : ℝ) * (a0 / U))
    + ((ρ ι - ρ (lab0 q) : ℤ) : ℝ) * MCQ.phiQ ct m ρ ms ℓ x M u t t' with hβι
  set H : ℕ := ct.L ℓ ^ 99 with hH
  set δ : ℝ := (ct.Y : ℝ) ^ (-(1 / 4 : ℝ)) with hδ
  have hY0 : (0 : ℝ) ≤ ct.Y := Nat.cast_nonneg _
  have hδ0 : 0 < δ := by
    rw [hδ]; exact Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < ct.Y)) _
  -- the tests
  have htest : ∀ k : ℕ, 1 ≤ k → k ≤ H → δ ≤ H4.dist1 ((k : ℝ) * ξ) := by
    intro k hk1 hk2
    have hL1' : (1 : ℤ) ≤ (ct.L ℓ : ℤ) := by exact_mod_cast (show 1 ≤ ct.L ℓ from hLn1)
    have hLc : (1 : ℤ) ≤ (ct.L ℓ : ℤ) ^ 100 := one_le_pow₀ hL1'
    have hkL1 : (1 : ℤ) ≤ |((k * ct.L ℓ : ℕ) : ℤ)| := by
      rw [abs_of_nonneg (by positivity)]
      exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by
        show ct.L ℓ ≠ 0; omega))
    have hkL2 : |((k * ct.L ℓ : ℕ) : ℤ)| ≤ (ct.L ℓ : ℤ) ^ 100 := by
      rw [abs_of_nonneg (by positivity)]
      have : k * ct.L ℓ ≤ ct.L ℓ ^ 100 := by
        calc k * ct.L ℓ ≤ ct.L ℓ ^ 99 * ct.L ℓ := Nat.mul_le_mul_right _ hk2
          _ = ct.L ℓ ^ 100 := by ring
      exact_mod_cast this
    have h9 := (hp 1 ((k * ct.L ℓ : ℕ) : ℤ) (by norm_num) (by simpa using hLc) hkL1 hkL2
      (C2.B ct) hBE (fun _ => false) (lab0 q)).1
    have e : (k : ℝ) * ξ = (((k * ct.L ℓ : ℕ) : ℤ) : ℝ) * a0 / U := by
      rw [hξ]; push_cast; rw [hLL]; ring
    rw [e]
    exact h9
  -- each bad `y` lies on an arc of some label
  have hsub : (Finset.range ct.Y).filter (fun y : ℕ => ∃ ι : Fin q → Bool,
          ⌊(ct.b : ℝ) ^ ct.lexp ℓ * Int.fract
            (((MC.mF ct m ρ ms x M u t t' ((fun _ => false), ι) : ℝ)
              + (MC.aF ct m ρ ms x M u t t' ((fun _ => false), ι) : ℝ) * ((y : ℝ) + s))
              / (ct.b : ℝ) ^ C2.B ct)⌋ ≠
          ⌊(ct.b : ℝ) ^ ct.lexp ℓ * Int.fract
            ((MC.mF ct m ρ ms x M u t t' (MC.cor0 N q) : ℝ) / (ct.b : ℝ) ^ C2.B ct
              + ((y : ℝ) + s) * ((MC.aF ct m ρ ms x M u t t' (MC.cor0 N q) : ℝ)
                / (ct.b : ℝ) ^ C2.B ct)
              + ((ρ ι - ρ (lab0 q) : ℤ) : ℝ) * MCQ.phiQ ct m ρ ms ℓ x M u t t'
                / ((ct.b ^ ct.lexp ℓ : ℕ) : ℝ))⌋)
      ⊆ (Finset.univ : Finset (Fin q → Bool)).biUnion (fun ι =>
          (Finset.range ct.Y).filter (fun y : ℕ => H4.dist1 ((y : ℝ) * ξ + βι ι) ≤ thr)) := by
    intro y hy
    obtain ⟨hyY, ι, hne⟩ := Finset.mem_filter.1 hy
    refine Finset.mem_biUnion.2 ⟨ι, Finset.mem_univ _, Finset.mem_filter.2 ⟨hyY, ?_⟩⟩
    obtain ⟨n, hn⟩ := glue_identity ct m ρ ms x M u t t' hb hd ℓ ι ((y : ℝ) + s)
    set G : ℝ := (MC.mF ct m ρ ms x M u t t' (MC.cor0 N q) : ℝ) / (ct.b : ℝ) ^ C2.B ct
          + ((y : ℝ) + s) * ((MC.aF ct m ρ ms x M u t t' (MC.cor0 N q) : ℝ)
            / (ct.b : ℝ) ^ C2.B ct)
          + ((ρ ι - ρ (lab0 q) : ℤ) : ℝ) * MCQ.phiQ ct m ρ ms ℓ x M u t t'
            / ((ct.b ^ ct.lexp ℓ : ℕ) : ℝ) with hG
    have hLG : (Ln : ℝ) * G = (y : ℝ) * ξ + βι ι := by
      rw [hG, hξ, hβι]
      simp only
      rw [← hLn]
      field_simp
      ring
    by_contra hfar
    push_neg at hfar
    exact hne (by
      rw [hn, ← hLr]
      refine floor_glue Ln hLn1 G _ n ?_
      rw [hLG, ← hLL]
      exact lt_of_le_of_lt (he y (Finset.mem_range.1 hyY) ι) hfar)
  have hc1 := Finset.card_le_card hsub
  have hc2 := Finset.card_biUnion_le (s := (Finset.univ : Finset (Fin q → Bool))) (t := fun ι =>
          (Finset.range ct.Y).filter (fun y : ℕ => H4.dist1 ((y : ℝ) * ξ + βι ι) ≤ thr))
  have hc3 : ∀ ι : Fin q → Bool, ((((Finset.range ct.Y).filter
      (fun y : ℕ => H4.dist1 ((y : ℝ) * ξ + βι ι) ≤ thr)).card : ℕ) : ℝ)
      ≤ 3 * thr * ct.Y + 8 * ct.Y / ((H : ℝ) + 1) + (1 + Real.log H) / δ := fun ι =>
    claim_block_deletion_arc_count ct.Y ξ (βι ι) thr hthr0 hthr H δ hδ0 htest
  calc _ ≤ ((∑ ι : Fin q → Bool, ((Finset.range ct.Y).filter
          (fun y : ℕ => H4.dist1 ((y : ℝ) * ξ + βι ι) ≤ thr)).card : ℕ) : ℝ) := by
        exact Nat.cast_le.2 (hc1.trans hc2)
    _ ≤ ∑ _ι : Fin q → Bool, (3 * thr * ct.Y + 8 * ct.Y / ((H : ℝ) + 1) + (1 + Real.log H) / δ) := by
        push_cast; exact Finset.sum_le_sum fun ι _ => hc3 ι
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring

/-- the size of the glue error. -/
theorem eGlue_bound (hb : 2 ≤ ct.b) (hlead : 0 < ct.P.leadingCoeff) (ι : Fin q → Bool) (z : ℝ) :
    |eGlue ct m ρ ms x M u t t' ι z| ≤
      ((ct.P.leadingCoeff : ℝ) * (((ρ ι - ρ (lab0 q) : ℤ) : ℝ)) ^ 2 + 1
        + 2 * (ct.P.leadingCoeff : ℝ) * m * |((ρ ι - ρ (lab0 q) : ℤ) : ℝ)| * |z|)
        / (ct.b : ℝ) ^ C2.B ct := by
  set σ : ℤ := ρ ι - ρ (lab0 q) with hσ
  set a : ℤ := ct.P.leadingCoeff with ha
  set w : ℤ := (m : ℤ) * ct.zc ms.s x M u t t' (fun _ => false) + ρ (lab0 q) with hw
  set U : ℝ := (ct.b : ℝ) ^ C2.B ct with hU
  have hU0 : 0 < U := by rw [hU]; exact pow_pos (by exact_mod_cast (by omega : 0 < ct.b)) _
  have hQz : (0 : ℤ) < (ct.Q : ℤ) := by unfold Ctx.Q; push_cast; exact pow_pos (by omega) _
  have hQ1 : (1 : ℝ) ≤ (ct.Q : ℝ) := by exact_mod_cast (show 1 ≤ ct.Q from by unfold Ctx.Q; exact Nat.one_le_pow _ _ (by omega))
  have hQ0 : (0 : ℝ) < (ct.Q : ℝ) := by linarith
  set r1 : ℤ := ct.P.eval (w + σ) % (ct.Q : ℤ) with hr1
  set r0 : ℤ := ct.P.eval w % (ct.Q : ℤ) with hr0
  have hr1a : 0 ≤ r1 := Int.emod_nonneg _ hQz.ne'
  have hr1b : r1 < (ct.Q : ℤ) := Int.emod_lt_of_pos _ hQz
  have hr0a : 0 ≤ r0 := Int.emod_nonneg _ hQz.ne'
  have hr0b : r0 < (ct.Q : ℤ) := Int.emod_lt_of_pos _ hQz
  have hint : |((a * σ ^ 2 - r1 + r0 : ℤ) : ℝ)| ≤ (a : ℝ) * (σ : ℝ) ^ 2 + (ct.Q : ℝ) := by
    have h1 : |(a * σ ^ 2 - r1 + r0 : ℤ)| ≤ a * σ ^ 2 + (ct.Q : ℤ) := by
      have : 0 ≤ a * σ ^ 2 := mul_nonneg hlead.le (sq_nonneg _)
      rw [abs_le]; constructor <;> nlinarith
    have := (Int.cast_le (R := ℝ)).2 h1
    push_cast at this ⊢
    exact this
  unfold eGlue
  rw [← hσ, ← ha, ← hw, ← hU]
  have e1 : |((a * σ ^ 2 - r1 + r0 : ℤ) : ℝ) / ((ct.Q : ℝ) * U)| ≤ ((a : ℝ) * (σ : ℝ) ^ 2 + 1) / U := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (ct.Q : ℝ) * U), div_le_div_iff₀ (by positivity) hU0]
    have ha0 : (0 : ℝ) ≤ (a : ℝ) * (σ : ℝ) ^ 2 := mul_nonneg (by exact_mod_cast hlead.le) (sq_nonneg _)
    have h3 : |((a * σ ^ 2 - r1 + r0 : ℤ) : ℝ)| ≤ ((a : ℝ) * (σ : ℝ) ^ 2 + 1) * (ct.Q : ℝ) :=
      le_trans hint (by nlinarith)
    have h4 := mul_le_mul_of_nonneg_right h3 hU0.le
    linarith [show ((a : ℝ) * (σ : ℝ) ^ 2 + 1) * (ct.Q : ℝ) * U
      = ((a : ℝ) * (σ : ℝ) ^ 2 + 1) * ((ct.Q : ℝ) * U) by ring]
  have e2 : |2 * (a : ℝ) * (m : ℝ) * (σ : ℝ) * z / U| = 2 * (a : ℝ) * m * |(σ : ℝ)| * |z| / U := by
    rw [abs_div, abs_of_pos hU0, abs_mul, abs_mul, abs_mul, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos (by exact_mod_cast hlead : (0 : ℝ) < a),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ m)]
  have hr1' : ct.P.eval (w + σ) % (ct.Q : ℤ) = r1 := rfl
  calc _ ≤ |((a * σ ^ 2 - r1 + r0 : ℤ) : ℝ) / ((ct.Q : ℝ) * U)|
        + |2 * (a : ℝ) * (m : ℝ) * (σ : ℝ) * z / U| := abs_add_le _ _
    _ ≤ ((a : ℝ) * (σ : ℝ) ^ 2 + 1) / U + 2 * (a : ℝ) * m * |(σ : ℝ)| * |z| / U := by
        rw [e2]; linarith
    _ = _ := by ring

set_option maxHeartbeats 2000000 in
/-- **the glue at one sample, with scales** (PROVED from `glue_count_ct`, `eGlue_bound`). -/
theorem glue_sample (hb : 2 ≤ ct.b) (hd : ct.P.natDegree = 2) (hlead : 0 < ct.P.leadingCoeff)
    (ℓ θ : ℝ) (hθ : 0 < θ) (hp : MCQ.pass9Q ct m ρ ms ℓ x M u t t')
    (hBE : C2.B ct ∈ C2.endpts ct ℓ)
    (hX1 : 1 ≤ (ct.b : ℝ) ^ ct.ν)
    (hLX : ((ct.b : ℝ) ^ ct.ν) ^ θ ≤ (ct.L ℓ : ℝ)) (hYX : ((ct.b : ℝ) ^ ct.ν) ^ θ ≤ (ct.Y : ℝ))
    (hLY : (ct.L ℓ : ℝ) ≤ ct.Y) (hYle : (ct.Y : ℝ) ≤ ((ct.b : ℝ) ^ ct.ν) ^ (1 / 1000 : ℝ))
    (hUge : ((ct.b : ℝ) ^ ct.ν) ^ (3 / 100 : ℝ) ≤ (ct.b : ℝ) * (ct.b : ℝ) ^ C2.B ct)
    (hσ : ∀ ι : Fin q → Bool, |((ρ ι - ρ (lab0 q) : ℤ) : ℝ)| ≤ 2 * ((ct.b : ℝ) ^ ct.ν) ^ (1 / 1000 : ℝ))
    (hm : (m : ℝ) ≤ ct.b) (Kmax : ℝ) (hK0 : 0 ≤ Kmax) (s : ℤ)
    (hs : |(s : ℝ)| ≤ Kmax * (2 * ct.J))
    (hthr : (4 * (ct.P.leadingCoeff : ℝ) + 1 + 4 * (ct.P.leadingCoeff : ℝ) * ct.b * (1 + 2 * Kmax))
      * ct.b * ((ct.b : ℝ) ^ ct.ν) ^ (-(1 / 40 : ℝ)) ≤ 1 / 4) :
    ((((Finset.range ct.Y).filter (fun y : ℕ => ∃ ι : Fin q → Bool,
          ⌊(ct.b : ℝ) ^ ct.lexp ℓ * Int.fract
            (((MC.mF ct m ρ ms x M u t t' ((fun _ => false), ι) : ℝ)
              + (MC.aF ct m ρ ms x M u t t' ((fun _ => false), ι) : ℝ) * ((y : ℝ) + s))
              / (ct.b : ℝ) ^ C2.B ct)⌋ ≠
          ⌊(ct.b : ℝ) ^ ct.lexp ℓ * Int.fract
            ((MC.mF ct m ρ ms x M u t t' (MC.cor0 N q) : ℝ) / (ct.b : ℝ) ^ C2.B ct
              + ((y : ℝ) + s) * ((MC.aF ct m ρ ms x M u t t' (MC.cor0 N q) : ℝ)
                / (ct.b : ℝ) ^ C2.B ct)
              + ((ρ ι - ρ (lab0 q) : ℤ) : ℝ) * MCQ.phiQ ct m ρ ms ℓ x M u t t'
                / ((ct.b ^ ct.lexp ℓ : ℕ) : ℝ))⌋)).card : ℕ) : ℝ)
      ≤ 2 ^ q * (3 * (4 * (ct.P.leadingCoeff : ℝ) + 1
          + 4 * (ct.P.leadingCoeff : ℝ) * ct.b * (1 + 2 * Kmax)) * ct.b + 8 + 397)
        * ((ct.b : ℝ) ^ ct.ν) ^ (-(min (1 / 40) (θ / 2))) * ct.Y := by
  set X : ℝ := (ct.b : ℝ) ^ ct.ν with hX
  have hX0 : 0 < X := by linarith
  set A : ℝ := (ct.P.leadingCoeff : ℝ) with hA
  have hA1 : 1 ≤ A := by rw [hA]; exact_mod_cast hlead
  set C1 : ℝ := 4 * A + 1 + 4 * A * ct.b * (1 + 2 * Kmax) with hC1
  have hb1 : (1 : ℝ) ≤ ct.b := by exact_mod_cast (by omega : 1 ≤ ct.b)
  have hC1p : 0 < C1 := by positivity
  set Yr : ℝ := (ct.Y : ℝ) with hYr
  set Lr : ℝ := (ct.L ℓ : ℝ) with hLr
  have hXθ0 : 0 < X ^ θ := by positivity
  have hY1 : 1 ≤ Yr := le_trans (Real.one_le_rpow hX1 hθ.le) hYX
  have hY0 : 0 < Yr := by linarith
  have hYn : 1 ≤ ct.Y := by have h := hY1; rw [hYr] at h; exact_mod_cast h
  have hL1 : 1 ≤ Lr := le_trans (Real.one_le_rpow hX1 hθ.le) hLX
  have hL0 : 0 < Lr := by linarith
  set U : ℝ := (ct.b : ℝ) ^ C2.B ct with hU
  have hU0 : 0 < U := by rw [hU]; positivity
  set c := min (1 / 40 : ℝ) (θ / 2) with hc
  have hXc : ∀ c' : ℝ, c ≤ c' → X ^ (-c') ≤ X ^ (-c) := fun c' h =>
    Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  set thr : ℝ := C1 * ct.b * X ^ (-(1 / 40 : ℝ)) with hthrdef
  have hthr0 : 0 < thr := by positivity
  have hX1k : 1 ≤ X ^ (1 / 1000 : ℝ) := Real.one_le_rpow hX1 (by norm_num)
  have hX2k : X ^ (1 / 1000 : ℝ) ≤ X ^ (1 / 500 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
  have hJY : (ct.J : ℝ) ≤ Yr := by
    rw [hYr]; exact_mod_cast (Nat.sqrt_le_self ct.Y : ct.J ≤ ct.Y)
  -- the glue error along the window
  have he : ∀ y : ℕ, y < ct.Y → ∀ ι : Fin q → Bool,
      Lr * |eGlue ct m ρ ms x M u t t' ι ((y : ℝ) + s)| ≤ thr := by
    intro y hy ι
    have hz : |(y : ℝ) + s| ≤ (1 + 2 * Kmax) * Yr := by
      have hyY : (y : ℝ) ≤ Yr := by rw [hYr]; exact_mod_cast hy.le
      calc |(y : ℝ) + s| ≤ |(y : ℝ)| + |(s : ℝ)| := abs_add_le _ _
        _ ≤ Yr + Kmax * (2 * Yr) := by
            rw [abs_of_nonneg (Nat.cast_nonneg y)]
            exact add_le_add hyY (hs.trans (mul_le_mul_of_nonneg_left (by linarith) hK0))
        _ = (1 + 2 * Kmax) * Yr := by ring
    have hsg := hσ ι
    set σr : ℝ := ((ρ ι - ρ (lab0 q) : ℤ) : ℝ) with hσr
    have hsq : σr ^ 2 ≤ 4 * X ^ (1 / 500 : ℝ) := by
      have : σr ^ 2 = |σr| ^ 2 := (sq_abs σr).symm
      rw [this]
      have h2 : |σr| ^ 2 ≤ (2 * X ^ (1 / 1000 : ℝ)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hsg 2
      have h3 : (X ^ (1 / 1000 : ℝ)) ^ 2 = X ^ (1 / 500 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hX0.le]; norm_num
      nlinarith
    have hnum : A * σr ^ 2 + 1 + 2 * A * m * |σr| * |(y : ℝ) + s|
        ≤ C1 * X ^ (1 / 500 : ℝ) * Yr := by
      have t1 : A * σr ^ 2 ≤ 4 * A * X ^ (1 / 500 : ℝ) * Yr := by
        have := mul_le_mul_of_nonneg_left hsq (by linarith : (0 : ℝ) ≤ A)
        have h5 : 4 * A * X ^ (1 / 500 : ℝ) ≤ 4 * A * X ^ (1 / 500 : ℝ) * Yr :=
          le_mul_of_one_le_right (by positivity) hY1
        linarith
      have t2 : (1 : ℝ) ≤ X ^ (1 / 500 : ℝ) * Yr :=
        one_le_mul_of_one_le_of_one_le (le_trans hX1k hX2k) hY1
      have t3 : 2 * A * m * |σr| * |(y : ℝ) + s|
          ≤ 4 * A * ct.b * (1 + 2 * Kmax) * X ^ (1 / 500 : ℝ) * Yr := by
        have h1 : 2 * A * m * |σr| ≤ 2 * A * ct.b * (2 * X ^ (1 / 1000 : ℝ)) := by
          have : (m : ℝ) * |σr| ≤ ct.b * (2 * X ^ (1 / 1000 : ℝ)) :=
            mul_le_mul hm hsg (abs_nonneg _) (by positivity)
          nlinarith
        have h2 := mul_le_mul h1 hz (abs_nonneg _) (by positivity)
        have h3 : 2 * A * ct.b * (2 * X ^ (1 / 1000 : ℝ)) * ((1 + 2 * Kmax) * Yr)
            ≤ 2 * A * ct.b * (2 * X ^ (1 / 500 : ℝ)) * ((1 + 2 * Kmax) * Yr) := by
          gcongr
        nlinarith
      rw [hC1]; nlinarith
    have hb := eGlue_bound ct m ρ ms x M u t t' hb hlead ι ((y : ℝ) + s)
    rw [← hA, ← hσr, ← hU] at hb
    have h1 : Lr * |eGlue ct m ρ ms x M u t t' ι ((y : ℝ) + s)|
        ≤ Lr * (C1 * X ^ (1 / 500 : ℝ) * Yr / U) :=
      mul_le_mul_of_nonneg_left (hb.trans (div_le_div_of_nonneg_right hnum hU0.le)) hL0.le
    refine h1.trans ?_
    -- `L Y X^{1/500} / U ≤ b X^{-1/40}`
    have hLYX : Lr * Yr ≤ X ^ (1 / 1000 : ℝ) * X ^ (1 / 1000 : ℝ) :=
      mul_le_mul (hLY.trans hYle) hYle hY0.le (by positivity)
    have hUinv : 1 / U ≤ ct.b / X ^ (3 / 100 : ℝ) := by
      rw [div_le_div_iff₀ hU0 (by positivity)]; linarith
    have hpow : X ^ (1 / 1000 : ℝ) * X ^ (1 / 1000 : ℝ) * X ^ (1 / 500 : ℝ) / X ^ (3 / 100 : ℝ)
        ≤ X ^ (-(1 / 40 : ℝ)) := by
      rw [← Real.rpow_add hX0, ← Real.rpow_add hX0, ← Real.rpow_sub hX0]
      exact Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
    calc Lr * (C1 * X ^ (1 / 500 : ℝ) * Yr / U)
        = C1 * (Lr * Yr) * X ^ (1 / 500 : ℝ) * (1 / U) := by ring
      _ ≤ C1 * (X ^ (1 / 1000 : ℝ) * X ^ (1 / 1000 : ℝ)) * X ^ (1 / 500 : ℝ)
            * (ct.b / X ^ (3 / 100 : ℝ)) := by gcongr
      _ = C1 * ct.b * (X ^ (1 / 1000 : ℝ) * X ^ (1 / 1000 : ℝ) * X ^ (1 / 500 : ℝ)
            / X ^ (3 / 100 : ℝ)) := by ring
      _ ≤ C1 * ct.b * X ^ (-(1 / 40 : ℝ)) := by gcongr
  have hcount := glue_count_ct ct m ρ ms x M u t t' hb hd ℓ hp hBE hYn s thr hthr0 hthr he
  refine hcount.trans ?_
  -- the three error terms
  have t1 : 3 * thr * Yr ≤ 3 * C1 * ct.b * X ^ (-c) * Yr := by
    have := hXc (1 / 40) (min_le_left _ _)
    rw [hthrdef]
    have h0 : 0 ≤ 3 * C1 * ct.b * Yr := by positivity
    nlinarith
  have hH1 : Lr ≤ ((ct.L ℓ ^ 99 : ℕ) : ℝ) + 1 := by
    have : (ct.L ℓ : ℝ) ≤ ((ct.L ℓ ^ 99 : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_self_pow (by norm_num) _
    rw [hLr]; linarith
  have t2 : 8 * Yr / (((ct.L ℓ ^ 99 : ℕ) : ℝ) + 1) ≤ 8 * X ^ (-c) * Yr := by
    have h1 : 8 * Yr / (((ct.L ℓ ^ 99 : ℕ) : ℝ) + 1) ≤ 8 * Yr / X ^ θ :=
      div_le_div_of_nonneg_left (by positivity) hXθ0 (hLX.trans hH1)
    have h2 : 8 * Yr / X ^ θ = 8 * X ^ (-θ) * Yr := by rw [Real.rpow_neg hX0.le]; field_simp
    have h3 : X ^ (-θ) ≤ X ^ (-c) := hXc θ (by
      have := min_le_right (1 / 40 : ℝ) (θ / 2); linarith)
    rw [h2] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 (by norm_num)) hY0.le)
  have t3 : (1 + Real.log ((ct.L ℓ ^ 99 : ℕ) : ℝ)) / Yr ^ (-(1 / 4 : ℝ)) ≤ 397 * X ^ (-c) * Yr := by
    have hY4 : 1 ≤ Yr ^ (1 / 4 : ℝ) := Real.one_le_rpow hY1 (by norm_num)
    have hlogY : Real.log Yr ≤ 4 * Yr ^ (1 / 4 : ℝ) := by
      have := Real.log_le_rpow_div hY0.le (show (0 : ℝ) < 1 / 4 by norm_num)
      linarith [show Yr ^ (1 / 4 : ℝ) / (1 / 4) = 4 * Yr ^ (1 / 4 : ℝ) by ring]
    have hlogL : Real.log ((ct.L ℓ ^ 99 : ℕ) : ℝ) ≤ 396 * Yr ^ (1 / 4 : ℝ) := by
      push_cast
      rw [Real.log_pow]
      have h1 := Real.log_le_log hL0 hLY
      push_cast; nlinarith
    have hinv : 1 / Yr ^ (-(1 / 4 : ℝ)) = Yr ^ (1 / 4 : ℝ) := by
      rw [Real.rpow_neg hY0.le]; field_simp
    have hhalf : Yr ^ (1 / 4 : ℝ) * Yr ^ (1 / 4 : ℝ) = Yr * Yr ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_add hY0, show Yr * Yr ^ (-(1 / 2 : ℝ)) = Yr ^ (1 : ℝ) * Yr ^ (-(1 / 2 : ℝ)) by
        rw [Real.rpow_one], ← Real.rpow_add hY0]; norm_num
    have hYhalf : Yr ^ (-(1 / 2 : ℝ)) ≤ X ^ (-c) := by
      calc Yr ^ (-(1 / 2 : ℝ)) ≤ (X ^ θ) ^ (-(1 / 2 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos hXθ0 hYX (by norm_num)
        _ = X ^ (-(θ / 2)) := by rw [← Real.rpow_mul hX0.le]; ring_nf
        _ ≤ X ^ (-c) := hXc _ (min_le_right _ _)
    rw [div_eq_mul_one_div, hinv]
    have hlH0 : 0 ≤ Real.log ((ct.L ℓ ^ 99 : ℕ) : ℝ) := Real.log_natCast_nonneg _
    calc (1 + Real.log ((ct.L ℓ ^ 99 : ℕ) : ℝ)) * Yr ^ (1 / 4 : ℝ)
        ≤ (397 * Yr ^ (1 / 4 : ℝ)) * Yr ^ (1 / 4 : ℝ) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity); linarith
      _ = 397 * (Yr * Yr ^ (-(1 / 2 : ℝ))) := by rw [mul_assoc, hhalf]
      _ ≤ 397 * (Yr * X ^ (-c)) := by gcongr
      _ = 397 * X ^ (-c) * Yr := by ring
  have hq : (0 : ℝ) ≤ 2 ^ q := by positivity
  have hsum : 3 * thr * Yr + 8 * Yr / (((ct.L ℓ ^ 99 : ℕ) : ℝ) + 1)
      + (1 + Real.log ((ct.L ℓ ^ 99 : ℕ) : ℝ)) / Yr ^ (-(1 / 4 : ℝ))
      ≤ (3 * C1 * ct.b + 8 + 397) * X ^ (-c) * Yr := by nlinarith
  calc 2 ^ q * (3 * thr * Yr + 8 * Yr / (((ct.L ℓ ^ 99 : ℕ) : ℝ) + 1)
        + (1 + Real.log ((ct.L ℓ ^ 99 : ℕ) : ℝ)) / Yr ^ (-(1 / 4 : ℝ)))
      ≤ 2 ^ q * ((3 * C1 * ct.b + 8 + 397) * X ^ (-c) * Yr) := mul_le_mul_of_nonneg_left hsum hq
    _ = _ := by rw [hC1]; ring

end glue

open H4.IntU (withCP ForPU)
open H4.IntQU (RegimeQU regimeQU_and regimeQU_mono bLYQUd_holds bBmemQUd_holds bScalesQUd_holds
  bKboundQUd_holds)

/-- the regime makes `η₁` and `χ` small (`η₁ < 1/1000`, `χ ≤ 1`). -/
theorem smallQU : RegimeQU 2 (fun pr => 0 < pr.η1 ∧ pr.η1 < 1 / 1000 ∧ 0 < pr.χ ∧ pr.χ ≤ 1) := by
  intro m E hE a0 c0 l' ha1 ha2 hc0 hs
  exact ⟨0, fun k _ _ => ⟨1 / 1000, by norm_num, fun η1 h1 h2 =>
    ⟨1, one_pos, fun χ hχ hχ' => ⟨h1, h2, hχ, hχ'.le⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
/-- **`GlueMCQ` PROVED** (`glue_sample` in the regime: `Y ≤ X^{η₁} ≤ X^{1/1000}`,
`U ≥ X^{.03}/b`, offsets `≤ X^{1/1000}`). -/
theorem glueMCQ_holds (b : ℕ) (hb : 2 ≤ b) (D q : ℕ) : GlueMCQ b D q := by
  refine regimeQU_mono (regimeQU_and smallQU (regimeQU_and (bLYQUd_holds b hb 2 rfl)
    (regimeQU_and (bScalesQUd_holds b hb 2 rfl) (regimeQU_and (bKboundQUd_holds b hb 2 rfl)
      (bBmemQUd_holds b hb 2 rfl))))) ?_
  rintro pr ⟨⟨hη1, hη1s, hχ, hχ1⟩, hLY, hSc, hK, hBm⟩
  refine ⟨1 / 100, by norm_num, fun ℓ hℓ hℓ' Nmax => ?_⟩
  obtain ⟨θ, hθ, HL0⟩ := hLY ℓ hℓ (by linarith)
  obtain ⟨E0, HK0⟩ := hK ℓ hℓ
  set Kn : ℕ := 2 ^ Nmax * 2 ^ q * E0 + D + 2 with hKn
  refine ⟨min (1 / 40) (θ / 2), lt_min (by norm_num) (by positivity), 1 / 1000, by norm_num, ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨νL, HL⟩ := HL0 P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨νS, HS⟩ := hSc P hPd hlead CP hCP ν1 bands hbands ℓ hℓ
  obtain ⟨νK, HK⟩ := HK0 P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨νB, HB⟩ := hBm P hPd hlead CP hCP ν1 bands hbands ℓ hℓ
  set A : ℝ := (P.leadingCoeff : ℝ) with hA
  set C1 : ℝ := 4 * A + 1 + 4 * A * b * (1 + 2 * (Kn : ℝ)) with hC1
  have hlim : Filter.Tendsto (fun ν : ℕ => C1 * b * ((b : ℝ) ^ ν) ^ (-(1 / 40 : ℝ)))
      Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun ν : ℕ => (b : ℝ) ^ ν) Filter.atTop Filter.atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast hb)
    have h2 := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 40)).comp h1
    simpa using h2.const_mul (C1 * b)
  obtain ⟨νT, HT⟩ := Filter.eventually_atTop.1
    (hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)))
  refine ⟨2 ^ q * (3 * C1 * b + 8 + 397), by
      have : (0 : ℝ) ≤ A := by rw [hA]; exact_mod_cast hlead.le
      positivity,
    max (max νL νS) (max νK (max νB νT)), ?_⟩
  intro ν hν m ρ hF N hN ms hs x hx M hM u hu t ht t' ht' hp s hsb
  have hνL : νL ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hν
  have hνS : νS ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hν
  have hνK : νK ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν
  have hνB : νB ≤ ν :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hν
  have hνT : νT ≤ ν :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hν
  obtain ⟨hLX, hYX, hLY', hl1⟩ := HL ν hνL
  obtain ⟨hc, hlν, hB5, hBA⟩ := HS ν hνS
  have hE0 := HK ν hνK
  have hBE := (HB ν hνB).2
  have hthr := (HT ν hνT).le
  set ct : Ctx := ⟨b, P, withCP pr CP, ν, bands ν⟩ with hct
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
  set X : ℝ := (b : ℝ) ^ ν with hX
  have hX1 : 1 ≤ X := one_le_pow₀ hb1
  have hX0 : 0 < X := by linarith
  -- `Y ≤ X^{1/1000}`
  have hYle : (ct.Y : ℝ) ≤ X ^ (1 / 1000 : ℝ) := by
    have h1 : (ct.Y : ℝ) ≤ ct.Xr ^ ct.η ct.H := by
      show ((⌊ct.Xr ^ ct.η ct.H⌋₊ : ℕ) : ℝ) ≤ _
      exact Nat.floor_le (by unfold Ctx.Xr; positivity)
    have h2 : ct.η ct.H ≤ 1 / 1000 := by
      show pr.χ ^ (2 * ct.H) * pr.η1 ≤ 1 / 1000
      have : pr.χ ^ (2 * ct.H) ≤ 1 := pow_le_one₀ hχ.le hχ1
      nlinarith
    have h3 : ct.Xr = X := rfl
    rw [h3] at h1
    exact h1.trans (Real.rpow_le_rpow_of_exponent_le hX1 h2)
  -- `X^{.03} ≤ b U`
  have hUge : X ^ (3 / 100 : ℝ) ≤ (b : ℝ) * (b : ℝ) ^ C2.B ct := by
    have e1 : X ^ (3 / 100 : ℝ) = (b : ℝ) ^ ((3 / 100 : ℝ) * ν) := by
      rw [hX, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; ring_nf
    have e2 : (b : ℝ) * (b : ℝ) ^ C2.B ct = (b : ℝ) ^ (((C2.B ct + 1 : ℕ)) : ℝ) := by
      rw [Real.rpow_natCast]; ring
    rw [e1, e2]
    apply Real.rpow_le_rpow_of_exponent_le hb1
    push_cast
    have : (0.03 : ℝ) * ν - 1 < C2.B ct := hB5
    norm_num at this ⊢; linarith
  have hσ : ∀ ι : Fin q → Bool,
      |((ρ ι - ρ (lab0 q) : ℤ) : ℝ)| ≤ 2 * X ^ (1 / 1000 : ℝ) := by
    intro ι
    have h1 := hF.2.2.2 ι
    have h2 := hF.2.2.2 (lab0 q)
    push_cast
    calc |(ρ ι : ℝ) - ρ (lab0 q)| ≤ |(ρ ι : ℝ)| + |(ρ (lab0 q) : ℝ)| := abs_sub _ _
      _ ≤ X ^ (1 / 1000 : ℝ) + X ^ (1 / 1000 : ℝ) := by
          have e1 : |(ρ ι : ℝ)| = ((|ρ ι| : ℤ) : ℝ) := by push_cast; rfl
          have e2 : |(ρ (lab0 q) : ℝ)| = ((|ρ (lab0 q)| : ℤ) : ℝ) := by push_cast; rfl
          rw [e1, e2]; exact add_le_add h1 h2
      _ = 2 * X ^ (1 / 1000 : ℝ) := by ring
  have hm : (m : ℝ) ≤ b := by exact_mod_cast hF.2.1.le
  have hKle : MQ.KQ ct (N := N) (q := q) ℓ D ≤ Kn := by
    have := MQ.KQ_le ct (N := N) (q := q) ℓ D
    have h4 : 2 ^ N * 2 ^ q * (C2.endpts ct ℓ).card ≤ 2 ^ Nmax * 2 ^ q * E0 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hN) le_rfl) hE0
    omega
  have hs' : |(s : ℝ)| ≤ (Kn : ℝ) * (2 * ct.J) := by
    have h1 : |s| ≤ (Kn : ℤ) * (2 * ct.J) :=
      hsb.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hKle) (by positivity))
    have := (Int.cast_le (R := ℝ)).2 h1
    push_cast at this ⊢
    exact this
  have := glue_sample ct m ρ ms x M u t t' hb hPd hlead ℓ θ hθ hp hBE hX1 hLX hYX hLY' hYle
    hUge hσ hm (Kn : ℝ) (by positivity) s hs' hthr
  exact this

/-- **`BlockDelMCQ` PROVED** (App. G, d = 2, §8 for the corner family, no open input). -/
theorem blockDelMCQ_holds (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (D q : ℕ) : BlockDelMCQ b hb γ D q :=
  blockDelMCQ_of_glue b hb γ D q (glueMCQ_holds b hb D q)

end H4P.HL.UR.DC.IntMCQD2

#print axioms H4P.HL.UR.DC.IntMCQD2.deg2_eval
#print axioms H4P.HL.UR.DC.IntMCQD2.labP_deriv_eval
#print axioms H4P.HL.UR.DC.IntMCQD2.floor_glue
#print axioms H4P.HL.UR.DC.IntMCQD2.glue_identity
#print axioms H4P.HL.UR.DC.IntMCQD2.glue_count_ct
#print axioms H4P.HL.UR.DC.IntMCQD2.eGlue_bound
#print axioms H4P.HL.UR.DC.IntMCQD2.glue_sample
#print axioms H4P.HL.UR.DC.IntMCQD2.glueMCQ_holds
#print axioms H4P.HL.UR.DC.IntMCQD2.blockDelMCQ_holds
