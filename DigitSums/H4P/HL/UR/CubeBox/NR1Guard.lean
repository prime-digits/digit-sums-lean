import DigitSums.H4P.HL.UR.CubeBox.NR1Run
import DigitSums.H4P.HL.UR.CubeBox.NR1Place

/-!
# NR1Guard: the cube guard at `V_top`, one shift at a time, and the power mean

* `guard_count2`: the guard set `{y < 2H : V_top ≤ rlow(y) + a k J}` has `≤ 8 b H^{.96}` elements
  (`PL.guard_count` over `2H`, as in `PL.run_bound_of_good`).
* `dstep_off_guard`: off the guard, the differenced run function is `e(Psi0 t ·)` (the cube
  analogue of `PL.sd_shift_guard` + `PL.replace_off_guard`).
* `run_t_generic`: for one shift `t < J`: placement (`fejer_to_laws`), truncation `H → H - t`
  (`avg_trunc`) and replacement off a bad set (`cube_replace`).
* `fold_power`: folding (`fold_first`) and the power mean over the shifts.
-/

open Finset

namespace H4P.HL.UR.DC.NR1

open H4 H4.PL

local notation "cubeK" => H4.Int.claim_block_deletion_cube
local notation "dstep" => H4.Int.claim_block_deletion_dstep
local notation "EE" => H4.Int.claim_block_deletion_E

/-- **guard count** over `2H`. -/
lemma guard_count2 (b : ℕ) (hb : 2 ≤ b) (P : Polynomial ℤ) (hd : P.natDegree = 1)
    (hlead : 0 < P.leadingCoeff) (K η k x₀ : ℕ) (hk : 1 ≤ k) (hk2 : k < 2 * K)
    (hpos : ∀ y, 0 ≤ P.eval ((k * (x₀ + y) : ℕ) : ℤ)) :
    (((range (2 * b ^ η)).filter (fun y => Vtop b (P.coeff 1).toNat K η ≤
        rlow b P K η k x₀ y + (P.coeff 1).toNat * k * Jη b η)).card : ℝ)
      ≤ 8 * b * (((b ^ η : ℕ) : ℝ)) ^ ((96 : ℝ) / 100) := by
  set a := (P.coeff 1).toNat with ha_def
  have hlc : P.leadingCoeff = P.coeff 1 := by rw [Polynomial.leadingCoeff, hd]
  have ha1 : 1 ≤ a := by have := hlead; rw [hlc] at this; rw [ha_def]; omega
  set H := b ^ η with hH
  set J := Jη b η with hJ
  set V := Vtop b a K η with hV
  have hb1 : 1 < b := by omega
  have hb0 : (0:ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hb1r : (1:ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
  have hV1 : 1 ≤ V := Nat.one_le_pow _ _ (by omega)
  set e := 22 * η / 100 with he
  set f := 18 * η / 100 with hf
  set m := a * k with hm
  have hm1 : 1 ≤ m := by rw [hm]; nlinarith
  set A := (P.eval ((k * (x₀ + 0) : ℕ) : ℤ)).toNat with hA
  have hr : ∀ y, rlow b P K η k x₀ y = (m * y + A) % V := by
    intro y
    have := n_shift P hd hlead k x₀ 0 y (hpos 0)
    simp only [zero_add] at this
    show (P.eval ((k * (x₀ + y) : ℕ) : ℤ)).toNat % Vtop b (P.coeff 1).toNat K η = _
    rw [this, ← ha_def, ← hV, ← hA, ← hm, add_comm]
  have hfil : (range (2 * H)).filter (fun y => V ≤ rlow b P K η k x₀ y + a * k * J)
      = (range (2 * H)).filter (fun y => V ≤ (m * y + A) % V + m * J) := by
    refine filter_congr (fun y _ => ?_)
    simp only [hr y, hm]
  have hgc := guard_count m A V (m * J) (2 * H) hm1 hV1
  rw [Nat.mul_div_cancel_left J (by omega : 0 < m)] at hgc
  have hVge : m * b ^ e ≤ V := by
    have h1 : 4 * a * K * b ^ (e + 1) ≤ V := Nat.le_pow_clog hb1 _
    have h2 : m ≤ 4 * a * K := by rw [hm]; nlinarith
    have h3 : b ^ e ≤ b ^ (e + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    calc m * b ^ e ≤ (4 * a * K) * b ^ (e + 1) := Nat.mul_le_mul h2 h3
      _ ≤ V := h1
  have heη : e ≤ η := by omega
  have hdiv : m * (2 * H) / V ≤ 2 * b ^ (η - e) := by
    calc m * (2 * H) / V ≤ m * (2 * H) / (m * b ^ e) := Nat.div_le_div_left hVge (by positivity)
      _ = 2 * H / b ^ e := Nat.mul_div_mul_left _ _ (by omega)
      _ = 2 * b ^ (η - e) := by
          rw [Nat.mul_div_assoc _ (pow_dvd_pow b heη), Nat.pow_div heη (by omega)]
  have hnat : (m * (2 * H) / V + 2) * (J + 1) ≤ 8 * b ^ (η - e + f) := by
    have p1 : 1 ≤ b ^ (η - e) := Nat.one_le_pow _ _ (by omega)
    have p2 : 1 ≤ b ^ f := Nat.one_le_pow _ _ (by omega)
    have hJf : J = b ^ f := rfl
    have e3 : b ^ (η - e + f) = b ^ (η - e) * b ^ f := pow_add _ _ _
    rw [hJf, e3]
    calc (m * (2 * H) / V + 2) * (b ^ f + 1) ≤ (2 * b ^ (η - e) + 2) * (b ^ f + 1) :=
          Nat.mul_le_mul (by omega) le_rfl
      _ ≤ (4 * b ^ (η - e)) * (2 * b ^ f) := Nat.mul_le_mul (by omega) (by omega)
      _ = 8 * (b ^ (η - e) * b ^ f) := by ring
  have hexp : ((η - e + f : ℕ) : ℝ) ≤ (96:ℝ) / 100 * η + 1 := by
    have h1 : 22 * η ≤ 100 * e + 99 := by omega
    have h2 : 100 * f ≤ 18 * η := by omega
    obtain ⟨n, hn⟩ : ∃ n, n = η - e + f := ⟨_, rfl⟩
    rw [← hn]
    have h3 : 100 * n ≤ 96 * η + 99 := by omega
    have h4 : (100:ℝ) * n ≤ 96 * η + 99 := by exact_mod_cast h3
    linarith
  have hreal : ((b ^ (η - e + f) : ℕ) : ℝ) ≤ b * ((H:ℕ):ℝ) ^ ((96:ℝ) / 100) := by
    rw [hH]; push_cast
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hb0.le]
    calc (b:ℝ) ^ ((η - e + f : ℕ) : ℝ) ≤ (b:ℝ) ^ ((96:ℝ) / 100 * η + 1) :=
          Real.rpow_le_rpow_of_exponent_le hb1r hexp
      _ = b * (b:ℝ) ^ ((η:ℝ) * ((96:ℝ) / 100)) := by
          rw [Real.rpow_add hb0, Real.rpow_one]; ring_nf
  have hG' : (((range (2 * H)).filter (fun y => V ≤ rlow b P K η k x₀ y + a * k * J)).card : ℝ)
      ≤ (((m * (2 * H) / V + 2) * (J + 1) : ℕ) : ℝ) := by
    rw [hfil]; push_cast at hgc ⊢; exact hgc
  calc _ ≤ (((m * (2 * H) / V + 2) * (J + 1) : ℕ) : ℝ) := hG'
    _ ≤ ((8 * b ^ (η - e + f) : ℕ) : ℝ) := by exact_mod_cast hnat
    _ = 8 * ((b ^ (η - e + f) : ℕ) : ℝ) := by push_cast; ring
    _ ≤ 8 * (b * ((H:ℕ):ℝ) ^ ((96:ℝ) / 100)) := by gcongr
    _ = _ := by ring

lemma sb_eq_spec (b : ℕ) (z : ℤ) (hz : 0 ≤ z) : PureDigitCube.sb b z = Spec.sb b z := by
  unfold PureDigitCube.sb Spec.sb
  have : z.natAbs = z.toNat := by omega
  rw [this]

lemma e_eq_spec (t : ℝ) : PureDigitCube.e t = Spec.e t := rfl

/-- **off the guard** the differenced run function is `e(Psi0 t ·)`. -/
lemma dstep_off_guard (b : ℕ) (hb : 2 ≤ b) (P : Polynomial ℤ) (hd : P.natDegree = 1)
    (hlead : 0 < P.leadingCoeff) (γ : ℝ) (K η k₁ k₂ x₀ t : ℕ) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂)
    (hpos : ∀ k, 1 ≤ k → ∀ y, 0 ≤ P.eval ((k * (x₀ + y) : ℕ) : ℤ)) (ht : t < Jη b η)
    (u : ℤ) (hu : 0 ≤ u)
    (hg1 : ¬ Vtop b (P.coeff 1).toNat K η ≤ rlow b P K η k₁ x₀ u.toNat + (P.coeff 1).toNat * k₁ * Jη b η)
    (hg2 : ¬ Vtop b (P.coeff 1).toNat K η ≤ rlow b P K η k₂ x₀ u.toNat + (P.coeff 1).toNat * k₂ * Jη b η) :
    dstep (t : ℤ) (fun u : ℤ => PureDigitCube.e (γ * (PureDigitCube.sb b
        (P.eval ((k₁ * (x₀ + u.toNat) : ℕ) : ℤ)) : ℝ) - γ * (PureDigitCube.sb b
        (P.eval ((k₂ * (x₀ + u.toNat) : ℕ) : ℤ)) : ℝ))) u
      = Spec.e (Psi0 b P γ K η k₁ k₂ x₀ t u.toNat) := by
  set a := (P.coeff 1).toNat with ha_def
  set y := u.toNat with hy
  have hut : (u + t).toNat = y + t := by omega
  have hdig : ∀ k, 1 ≤ k → ¬ Vtop b a K η ≤ rlow b P K η k x₀ y + a * k * Jη b η →
      (PureDigitCube.sb b (P.eval ((k * (x₀ + (y + t)) : ℕ) : ℤ)) : ℝ)
        - PureDigitCube.sb b (P.eval ((k * (x₀ + y) : ℕ) : ℤ))
        = (CA.sd b (rlow b P K η k x₀ y + a * k * t) : ℝ) - CA.sd b (rlow b P K η k x₀ y) := by
    intro k hk hgd
    rw [sb_eq_spec b _ (hpos k hk _), sb_eq_spec b _ (hpos k hk _)]
    have e1 : Spec.sb b (P.eval ((k * (x₀ + (y + t)) : ℕ) : ℤ))
        = CA.sd b ((P.eval ((k * (x₀ + y) : ℕ) : ℤ)).toNat + a * k * t) := by
      show CA.sd b (P.eval ((k * (x₀ + (y + t)) : ℕ) : ℤ)).toNat = _
      rw [n_shift P hd hlead k x₀ y t (hpos k hk y)]
    have e2 : Spec.sb b (P.eval ((k * (x₀ + y) : ℕ) : ℤ))
        = CA.sd b ((P.eval ((k * (x₀ + y) : ℕ) : ℤ)).toNat) := rfl
    rw [e1, e2]
    have hT : a * k * t ≤ a * k * Jη b η := Nat.mul_le_mul_left _ ht.le
    simp only [not_le] at hgd
    have hy' : (P.eval ((k * (x₀ + y) : ℕ) : ℤ)).toNat % b ^ (Nat.clog b (4 * a * K * b ^ (22 * η / 100 + 1)))
        + a * k * Jη b η < b ^ (Nat.clog b (4 * a * K * b ^ (22 * η / 100 + 1))) := hgd
    exact sd_shift_guard b hb (Nat.clog b (4 * a * K * b ^ (22 * η / 100 + 1))) _ _ (by omega)
  have d1 := hdig k₁ hk₁ hg1
  have d2 := hdig k₂ hk₂ hg2
  simp only [H4.Int.claim_block_deletion_dstep]
  rw [hut, ← hy, ← PureDigitCube.e_sub, e_eq_spec]
  congr 1
  unfold Psi0
  rw [← ha_def]
  linear_combination γ * d1 - γ * d2

/-- **one shift**: placement, truncation and replacement. -/
theorem run_t_generic (H J n K' i₀ q' : ℕ) (hJ : 1 ≤ J) (hn : n < H) (hq : i₀ + q' ≤ K')
    (G g : ℤ → ℂ) (hG : ∀ u, ‖G u‖ ≤ 1) (hg : ∀ u, ‖g u‖ ≤ 1)
    (T : Fin K' → Finset ℤ) (π : Fin K' → ℤ → ℝ) (h0 : ∀ i t, 0 ≤ π i t)
    (h1 : ∀ i, ∑ t ∈ T i, π i t = 1) (hT : ∀ i, ∀ t ∈ T i, |t| ≤ (J : ℤ))
    (hfree : ∀ i : Fin K', i₀ ≤ (i : ℕ) → T i = Ico (0 : ℤ) J ∧ π i = fun _ => (J : ℝ)⁻¹)
    (Bad : ℕ → Prop) [DecidablePred Bad]
    (hag : ∀ u : ℤ, 0 ≤ u → ¬ Bad u.toNat → dstep (n : ℤ) G u = g u) :
    (EE (fun _ : Fin q' => Ico (0 : ℤ) J) (fun _ _ => (J : ℝ)⁻¹)
        (fun h => ‖avg H (cubeK q' h (dstep (n : ℤ) G))‖)) ^ (2 ^ (K' - q')) ≤
      EE T π (fun h => ‖avg (H - n) (cubeK K' h g)‖) + (2 ^ (K' - q') * errS J H + (n / H +
        2 * 2 ^ K' * (((K' * (2 * J) : ℕ) : ℝ) +
          (((range (H - n + K' * (2 * J))).filter Bad).card : ℝ)) / (H - n : ℕ))) := by
  have hH : 1 ≤ H := by omega
  have hGd : ∀ u, ‖dstep (n : ℤ) G u‖ ≤ 1 := H4.Int.claim_block_deletion_norm_dstep G hG _
  have hpl := fejer_to_laws H hH J (dstep (n : ℤ) G) hGd K' i₀ q' J hJ hq T π h0 h1 hT hfree
  refine hpl.trans ?_
  have hpt : ∀ τ ∈ Fintype.piFinset T, ∀ τ' ∈ Fintype.piFinset T,
      ‖avg H (cubeK K' (τ - τ') (dstep (n : ℤ) G))‖ ≤ ‖avg (H - n) (cubeK K' (τ - τ') g)‖ +
        (n / H + 2 * 2 ^ K' * (((K' * (2 * J) : ℕ) : ℝ) +
          (((range (H - n + K' * (2 * J))).filter Bad).card : ℝ)) / (H - n : ℕ)) := by
    intro τ hτ τ' hτ'
    rw [Fintype.mem_piFinset] at hτ hτ'
    have hh : ∀ i, |(τ - τ') i| ≤ ((2 * J : ℕ) : ℤ) := by
      intro i
      have a1 := hT i _ (hτ i); have a2 := hT i _ (hτ' i)
      rw [abs_le] at a1 a2
      rw [Pi.sub_apply, abs_le]; push_cast; constructor <;> linarith
    have hR := vertex_le K' (τ - τ') (2 * J) hh
    have h1' := avg_trunc H n hn _ (cube_norm_le K' (τ - τ') _ hGd)
    have h2' := cube_replace (H - n) (by omega) K' (τ - τ') (K' * (2 * J)) hR
      (dstep (n : ℤ) G) g hGd hg Bad hag
    linarith
  have hE := H4.Int.claim_block_deletion_E_mono T π h0
    (fun h => ‖avg H (cubeK K' h (dstep (n : ℤ) G))‖)
    (fun h => ‖avg (H - n) (cubeK K' h g)‖ + (n / H + 2 * 2 ^ K' * (((K' * (2 * J) : ℕ) : ℝ) +
          (((range (H - n + K' * (2 * J))).filter Bad).card : ℝ)) / (H - n : ℕ))) hpt
  rw [H4.Int.claim_block_deletion_E_const T π h1] at hE
  linarith

lemma sum_Ico_int_eq_range (J : ℕ) (f : ℤ → ℝ) :
    ∑ t ∈ Ico (0 : ℤ) J, f t = ∑ n ∈ range J, f (n : ℤ) := by
  have : Ico (0 : ℤ) J = (range J).image (fun i : ℕ => (i : ℤ)) := by
    ext x; simp only [mem_Ico, mem_image, mem_range]
    constructor
    · intro h; exact ⟨x.toNat, by omega, by omega⟩
    · rintro ⟨i, hi, rfl⟩; omega
  rw [this, Finset.sum_image]
  intro a _ b _ h
  have h' : (a : ℤ) = b := h
  exact_mod_cast h'

/-- **fold and power mean** (real numbers only). -/
theorem fold_power (J M : ℕ) (hJ : 1 ≤ J) (hM : 1 ≤ M) (L : ℝ) (x : ℕ → ℝ)
    (hx : ∀ n, 0 ≤ x n) (y : ℕ → ℝ) (E₁ Z W R : ℝ)
    (hL : L ≤ 2 / J * ∑ n ∈ range J, x n + R)
    (hxy : ∀ n ∈ range J, x n ^ M ≤ y n + E₁)
    (hy : ∑ n ∈ range J, y n ≤ J * Z) (hW : Z + E₁ ≤ W) :
    L ≤ 2 * W ^ ((1 : ℝ) / M) + R := by
  have hJr : (0 : ℝ) < J := by exact_mod_cast hJ
  set m : ℝ := (J : ℝ)⁻¹ * ∑ n ∈ range J, x n with hm
  have hm0 : 0 ≤ m := by rw [hm]; exact mul_nonneg (by positivity) (sum_nonneg (fun n _ => hx n))
  have hpm := Real.pow_arith_mean_le_arith_mean_pow (range J) (fun _ => (J : ℝ)⁻¹) x
    (fun _ _ => by positivity) (by rw [sum_const, card_range, nsmul_eq_mul]; field_simp)
    (fun n _ => hx n) M
  have e1 : ∑ n ∈ range J, (J : ℝ)⁻¹ * x n = m := by rw [hm, mul_sum]
  rw [e1] at hpm
  have h2 : ∑ n ∈ range J, (J : ℝ)⁻¹ * x n ^ M ≤ Z + E₁ := by
    rw [← mul_sum]
    have h3 : ∑ n ∈ range J, x n ^ M ≤ J * Z + J * E₁ := by
      refine (sum_le_sum hxy).trans ?_
      rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
      linarith
    calc (J : ℝ)⁻¹ * ∑ n ∈ range J, x n ^ M ≤ (J : ℝ)⁻¹ * (J * Z + J * E₁) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = Z + E₁ := by field_simp
  have hmW : m ^ M ≤ W := (hpm.trans h2).trans hW
  have hW0 : 0 ≤ W := le_trans (by positivity) hmW
  have hroot : m ≤ W ^ ((1 : ℝ) / M) := by
    have h4 := Real.rpow_le_rpow (by positivity) hmW (by positivity : (0 : ℝ) ≤ 1 / M)
    rwa [one_div, Real.pow_rpow_inv_natCast hm0 (by omega), ← one_div] at h4
  have e2 : 2 / (J : ℝ) * ∑ n ∈ range J, x n = 2 * m := by rw [hm]; ring
  rw [e2] at hL
  linarith

end H4P.HL.UR.DC.NR1

#print axioms H4P.HL.UR.DC.NR1.guard_count2
#print axioms H4P.HL.UR.DC.NR1.dstep_off_guard
#print axioms H4P.HL.UR.DC.NR1.run_t_generic
#print axioms H4P.HL.UR.DC.NR1.fold_power
