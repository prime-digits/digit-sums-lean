import Mathlib
import DigitSums.H4.PLUniformSched
import DigitSums.H4.IntPUniform

/-!
# PLUniform: Paper 4's PAIR estimate for linear `P` with the saving chosen before `P`

Thread plin (20 Dec 2026). `H4.PLU.pair_linear_uniform`: for `b ≥ 2`, `(b-1)γ ∉ ℤ`, `u > 0`, `D`,
`∃ c > 0, ∀ P (natDegree P = 1, leadingCoeff > 0), H4.IntPU.PairEstC b P γ u D c`.
The proof is the public `H4.pair_linear` chain (`PairLinear.lean`) with every saving moved above
`intro P` (`PLUniformSched.lean` for the schedule chain through `cube_core`; here `run_low_digits`,
`run_bound_of_good`, the density part A with saving `1/1000` before `a`, `pair_linear_runs`).
The final saving is `c²`, `c = min(1/(2q₁), c_B, 1/(2000 q₁))`, `q₁ = ⌈2/u⌉+2`, `q₂ = max 10⁶ q₂₁`,
`c_B = min(c₀/2^{K'}, 1/25)/2`, all functions of `b, γ, u, D`.
-/

open Finset Classical

namespace H4

namespace PL

theorem run_low_digitsU (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ)
    (q₁ : ℕ) (hq₁ : 1 ≤ q₁) :
    ∃ q₂₁ : ℕ, ∀ q₂, q₂₁ ≤ q₂ → ∃ c : ℝ, 0 < c ∧
      ∀ P : Polynomial ℤ, P.natDegree = 1 → 0 < P.leadingCoeff → ∃ C : ℝ, ∃ η₀ : ℕ, ∀ η, η₀ ≤ η →
      ∀ X K : ℕ, Hr b η ^ 2 ≤ K → K ≤ X → K ≤ b ^ (q₁ * (η + 1)) →
        ∀ k₁ ∈ Ico K (2 * K), ∀ k₂ ∈ Ico K (2 * K),
        Good b (P.coeff 1).toNat η (η / q₂) K k₁ k₂ → ∀ x₀ : ℕ, X ≤ x₀ →
        ∀ Q : Polynomial ℝ, Q.natDegree ≤ D →
        ∑ t ∈ range (Jη b η), ‖∑ y ∈ range (b ^ η - t), Spec.e (
            γ * ((CA.sd b (rlow b P K η k₁ x₀ y + (P.coeff 1).toNat * k₁ * t) : ℝ)
              - CA.sd b (rlow b P K η k₁ x₀ y))
            - γ * ((CA.sd b (rlow b P K η k₂ x₀ y + (P.coeff 1).toNat * k₂ * t) : ℝ)
              - CA.sd b (rlow b P K η k₂ x₀ y))
            + (Q.eval ((y + t : ℕ) : ℝ) - Q.eval (y : ℝ)))‖
          ≤ C * (Jη b η : ℝ) * ((b ^ η : ℕ) : ℝ) ^ (1 - c) := by
  obtain ⟨q₂₁, hcore⟩ := cube_coreU b hb γ hγ D q₁ hq₁
  refine ⟨q₂₁, fun q₂ hq₂ => ?_⟩
  obtain ⟨K', hK', c, hc, hGc⟩ := hcore q₂ hq₂
  set pr : ℝ := ((2 ^ K' : ℕ) : ℝ) with hpr
  have hpr0 : 0 < pr := by rw [hpr]; positivity
  set c₀ : ℝ := min c (1 / 2) with hc₀
  have hc₀0 : 0 < c₀ := lt_min hc (by norm_num)
  have hc₀c : c₀ ≤ c := min_le_left _ _
  have hc₀h : c₀ ≤ 1 / 2 := min_le_right _ _
  refine ⟨c₀ * pr⁻¹, by positivity, fun P hd hlead => ?_⟩
  obtain ⟨C, η₀, hG⟩ := hGc P hd hlead
  set M : ℝ := |C| + 28 * 2 ^ K' with hM
  have hM0 : 0 ≤ M := by positivity
  refine ⟨M ^ (pr⁻¹), max η₀ 1, ?_⟩
  intro η hη X K hK hKX hKq k₁ hk₁ k₂ hk₂ hgood x₀ hx₀ Q hQ
  obtain ⟨T, π, h0, h1, hT, hsum⟩ := hG η (le_trans (le_max_left _ _) hη) X K hK hKX hKq k₁ hk₁
    k₂ hk₂ hgood x₀ hx₀
  have hη1 : 1 ≤ η := le_trans (le_max_right _ _) hη
  set H := b ^ η with hH
  set J := Jη b η with hJ
  have hJ1 : 1 ≤ J := Nat.one_le_pow _ _ (by omega)
  have h2JH : 2 * J ≤ H := by
    have hm : 18 * η / 100 + 1 ≤ η := by omega
    calc 2 * J ≤ b * J := Nat.mul_le_mul_right _ hb
      _ = b ^ (18 * η / 100 + 1) := by rw [hJ, Jη, pow_succ, mul_comm]
      _ ≤ H := Nat.pow_le_pow_right (by omega) hm
  have hJ2 : J ^ 2 ≤ H := by
    rw [hJ, Jη, ← pow_mul]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  set Hh : ℝ := ((H : ℕ) : ℝ) with hHh
  have hH1n : 1 ≤ H := Nat.one_le_pow _ _ (by omega)
  have hH1 : (1 : ℝ) ≤ Hh := by rw [hHh]; exact_mod_cast hH1n
  have hHpos : (0 : ℝ) < Hh := by linarith
  set g : ℕ → ℤ → ℂ := fun t u => Spec.e (Psi0 b P γ K η k₁ k₂ x₀ t u.toNat) with hg
  set Qt : ℕ → Polynomial ℝ := fun t => Q.comp (Polynomial.X + Polynomial.C (t : ℝ)) - Q with hQt
  have hQdeg : ∀ t, (Qt t).degree < K' := by
    intro t
    have h1' : (Q.comp (Polynomial.X + Polynomial.C (t:ℝ))).natDegree ≤ D := by
      rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_add_C, mul_one]; exact hQ
    have h2' := Polynomial.natDegree_sub_le (Q.comp (Polynomial.X + Polynomial.C (t:ℝ))) Q
    have h3 : (Qt t).natDegree < K' := by simp only [hQt]; omega
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree (by exact_mod_cast h3)
  have hgn : ∀ t u, ‖g t u‖ ≤ 1 := fun t u => (PA.e_norm _).le
  have hB : ∑ t ∈ range J, Int.claim_block_deletion_E (T t) (π t)
      (fun h => ‖avg (H - t) (Int.claim_block_deletion_cube K' h (g t))‖) ≤ J * (|C| * Hh ^ (-c)) := by
    refine hsum.trans ?_
    have : C * (J : ℝ) * Hh ^ (-c) ≤ |C| * (J : ℝ) * Hh ^ (-c) := by
      have := le_abs_self C
      have h0' : (0 : ℝ) ≤ (J : ℝ) * Hh ^ (-c) := by positivity
      nlinarith
    linarith
  have hmain := runs_of_cubes J H J K' hJ1 h2JH g hgn Qt hQdeg T π h0 h1 hT _ hB
  -- the summands agree
  have hLHS : ∑ t ∈ range J, ‖∑ y ∈ range (H - t), Spec.e (
            γ * ((CA.sd b (rlow b P K η k₁ x₀ y + (P.coeff 1).toNat * k₁ * t) : ℝ)
              - CA.sd b (rlow b P K η k₁ x₀ y))
            - γ * ((CA.sd b (rlow b P K η k₂ x₀ y + (P.coeff 1).toNat * k₂ * t) : ℝ)
              - CA.sd b (rlow b P K η k₂ x₀ y))
            + (Q.eval ((y + t : ℕ) : ℝ) - Q.eval (y : ℝ)))‖
      = ∑ t ∈ range J, ‖∑ y ∈ range (H - t), Spec.e ((Qt t).eval (y : ℝ)) * g t y‖ := by
    refine sum_congr rfl (fun t _ => ?_)
    congr 1
    refine sum_congr rfl (fun y _ => ?_)
    rw [← CA.e_add]
    congr 1
    simp only [hQt, Psi0, Int.toNat_natCast, Polynomial.eval_sub, Polynomial.eval_comp,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    push_cast; ring
  rw [hLHS]
  refine hmain.trans ?_
  -- bound the error term
  have hJr : ((J : ℕ) : ℝ) ≤ Hh ^ ((1 : ℝ) / 2) := by
    have h1' : ((J : ℝ) ^ 2) ^ ((1 : ℝ) / 2) ≤ Hh ^ ((1 : ℝ) / 2) :=
      Real.rpow_le_rpow (by positivity) (by rw [hHh]; exact_mod_cast hJ2) (by norm_num)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), show ((2 : ℕ) : ℝ) * (1 / 2) = 1 by
      norm_num, Real.rpow_one] at h1'
  have hJH : (J : ℝ) / Hh ≤ Hh ^ (-c₀) := by
    have e1 : (J : ℝ) / Hh ≤ Hh ^ ((1 : ℝ) / 2) / Hh := div_le_div_of_nonneg_right hJr hHpos.le
    have e2 : Hh ^ ((1 : ℝ) / 2) / Hh = Hh ^ (-(1 / 2 : ℝ)) := by
      rw [div_eq_iff hHpos.ne', ← Real.rpow_add_one hHpos.ne']; norm_num
    rw [e2] at e1
    exact e1.trans (Real.rpow_le_rpow_of_exponent_le hH1 (by linarith))
  have hJH0 : 0 ≤ (J : ℝ) / Hh := by positivity
  have hJH1 : (J : ℝ) / Hh ≤ 1 := by
    rw [div_le_one hHpos, hHh]; exact_mod_cast (le_trans (by omega : J ≤ 2 * J) h2JH)
  have hsq : ((J : ℝ) / Hh) ^ 2 ≤ (J : ℝ) / Hh := by nlinarith
  have hHc : Hh ^ (-c) ≤ Hh ^ (-c₀) := Real.rpow_le_rpow_of_exponent_le hH1 (by linarith)
  have hX : |C| * Hh ^ (-c) + 2 ^ K' * (12 * (J : ℝ) / Hh + 16 * ((J : ℝ) / Hh) ^ 2)
      ≤ M * Hh ^ (-c₀) := by
    have e12 : 12 * (J : ℝ) / Hh = 12 * ((J : ℝ) / Hh) := by ring
    rw [e12, hM]
    have hC0 : 0 ≤ |C| := abs_nonneg C
    have h2 : (0 : ℝ) ≤ 2 ^ K' := by positivity
    have hc0' : 0 ≤ Hh ^ (-c₀) := by positivity
    have a1 : |C| * Hh ^ (-c) ≤ |C| * Hh ^ (-c₀) := mul_le_mul_of_nonneg_left hHc hC0
    have a2 : 12 * ((J : ℝ) / Hh) + 16 * ((J : ℝ) / Hh) ^ 2 ≤ 28 * Hh ^ (-c₀) := by nlinarith
    have a3 := mul_le_mul_of_nonneg_left a2 h2
    nlinarith
  have hX0 : 0 ≤ |C| * Hh ^ (-c) + 2 ^ K' * (12 * (J : ℝ) / Hh + 16 * ((J : ℝ) / Hh) ^ 2) := by
    positivity
  have hroot := Real.rpow_le_rpow hX0 hX (by positivity : (0 : ℝ) ≤ pr⁻¹)
  rw [Real.mul_rpow hM0 (by positivity), ← Real.rpow_mul hHpos.le] at hroot
  have hJ0 : (0 : ℝ) ≤ J := by positivity
  have hHJ : (0 : ℝ) ≤ Hh * J := by positivity
  calc Hh * (J : ℝ) * (|C| * Hh ^ (-c) + 2 ^ K' * (12 * (J : ℝ) / Hh
          + 16 * ((J : ℝ) / Hh) ^ 2)) ^ pr⁻¹
      ≤ Hh * (J : ℝ) * (M ^ pr⁻¹ * Hh ^ (-c₀ * pr⁻¹)) := mul_le_mul_of_nonneg_left hroot hHJ
    _ = M ^ pr⁻¹ * (J : ℝ) * (Hh * Hh ^ (-c₀ * pr⁻¹)) := by ring
    _ = M ^ pr⁻¹ * (J : ℝ) * Hh ^ (1 - c₀ * pr⁻¹) := by
        rw [sub_eq_add_neg, Real.rpow_add hHpos, Real.rpow_one, neg_mul]

set_option maxHeartbeats 2000000 in
theorem run_bound_of_goodU (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ)
    (q₁ : ℕ) (hq₁ : 1 ≤ q₁) :
    ∃ q₂₁ : ℕ, ∀ q₂, q₂₁ ≤ q₂ → ∃ c : ℝ, 0 < c ∧
      ∀ P : Polynomial ℤ, P.natDegree = 1 → 0 < P.leadingCoeff → ∃ C : ℝ, ∃ η₀ : ℕ, ∀ η, η₀ ≤ η →
      ∀ X K : ℕ, Hr b η ^ 2 ≤ K → K ≤ X → K ≤ b ^ (q₁ * (η + 1)) →
        ∀ k₁ ∈ Ico K (2 * K), ∀ k₂ ∈ Ico K (2 * K),
        Good b (P.coeff 1).toNat η (η / q₂) K k₁ k₂ →
        RunBound b P γ D X (b ^ η) k₁ k₂ (C * ((b ^ η : ℕ) : ℝ) ^ (1 - c)) := by
  obtain ⟨q₂₁, hlow⟩ := run_low_digitsU b hb γ hγ D q₁ hq₁
  refine ⟨q₂₁, fun q₂ hq₂ => ?_⟩
  obtain ⟨c, hc, hLc⟩ := hlow q₂ hq₂
  set c' : ℝ := min c (1 / 25) / 2 with hc'
  have hc'0 : 0 < c' := by have := lt_min hc (by norm_num : (0:ℝ) < 1 / 25); positivity
  have hc'c : 2 * c' ≤ c := by have := min_le_left c (1 / 25); rw [hc']; linarith
  have hc'25 : 2 * c' ≤ 1 / 25 := by have := min_le_right c (1 / 25); rw [hc']; linarith
  refine ⟨c', hc'0, fun P hd hlead => ?_⟩
  obtain ⟨C, η₀, hL⟩ := hLc P hd hlead
  refine ⟨2 * Real.sqrt (|C| + 24 * b), η₀ + (P.coeff 0).natAbs, ?_⟩
  intro η hη X K hK hKX hKq k₁ hk₁ k₂ hk₂ hgood x₀ hx₀ _hx₀2 Q hQ
  set a := (P.coeff 1).toNat with ha_def
  have hlc : P.leadingCoeff = P.coeff 1 := by rw [Polynomial.leadingCoeff, hd]
  have ha1 : 1 ≤ a := by have := hlead; rw [hlc] at this; rw [ha_def]; omega
  set H := b ^ η with hH
  set J := Jη b η with hJ
  set V := Vtop b a K η with hV
  have hb1 : 1 < b := by omega
  have hJ1 : 1 ≤ J := Nat.one_le_pow _ _ (by omega)
  have hJH : J ≤ H := Nat.pow_le_pow_right (by omega) (by omega)
  have hH1 : 1 ≤ H := Nat.one_le_pow _ _ (by omega)
  -- K ≥ H and positivity of the linear values
  have hKH : H ≤ K := by
    have h1 := Hr_one_le b η hb
    have : Hr b η ≤ K := by nlinarith
    have : ((b ^ η : ℕ) : ℝ) ≤ K := by rw [Hr] at this; push_cast; exact this
    exact_mod_cast this
  have hc0 : (P.coeff 0).natAbs < H := by
    have := Nat.lt_pow_self (n := η) hb1
    omega
  have hpos : ∀ k, 1 ≤ k → ∀ y, 0 ≤ P.eval ((k * (x₀ + y) : ℕ) : ℤ) := by
    intro k hk y
    rw [lin_eval P hd]
    have hc1 : 1 ≤ P.coeff 1 := by have := hlead; rw [hlc] at this; omega
    have hn : x₀ ≤ k * (x₀ + y) := by nlinarith
    have : ((x₀ : ℕ) : ℤ) ≤ ((k * (x₀ + y) : ℕ) : ℤ) := by exact_mod_cast hn
    have hx : (H : ℤ) ≤ x₀ := by exact_mod_cast (le_trans hKH (le_trans hKX hx₀))
    have : -((P.coeff 0).natAbs : ℤ) ≤ P.coeff 0 := by omega
    have : ((P.coeff 0).natAbs : ℤ) < H := by exact_mod_cast hc0
    nlinarith
  have hk₁1 : 1 ≤ k₁ := by rw [mem_Ico] at hk₁; have : 1 ≤ K := le_trans hH1 hKH; omega
  have hk₂1 : 1 ≤ k₂ := by rw [mem_Ico] at hk₂; have : 1 ≤ K := le_trans hH1 hKH; omega
  set Φ : ℕ → ℝ := fun y => γ * (Spec.sb b (P.eval ((k₁ * (x₀ + y) : ℕ) : ℤ)) : ℝ)
      - γ * (Spec.sb b (P.eval ((k₂ * (x₀ + y) : ℕ) : ℤ)) : ℝ) + Q.eval (y : ℝ) with hΦ
  show ‖∑ y ∈ range H, Spec.e (Φ y)‖ ≤ 2 * Real.sqrt (|C| + 24 * b) * ((b ^ η : ℕ) : ℝ) ^ (1 - c')
  set Bad : ℕ → ℕ → Prop := fun k y => V ≤ rlow b P K η k x₀ y + a * k * J with hBad
  set Ψ : ℕ → ℕ → ℝ := fun t y =>
    γ * ((CA.sd b (rlow b P K η k₁ x₀ y + a * k₁ * t) : ℝ) - CA.sd b (rlow b P K η k₁ x₀ y))
      - γ * ((CA.sd b (rlow b P K η k₂ x₀ y + a * k₂ * t) : ℝ) - CA.sd b (rlow b P K η k₂ x₀ y))
      + (Q.eval ((y + t : ℕ) : ℝ) - Q.eval (y : ℝ)) with hΨ
  -- off the guard the high digits cancel
  have hdig : ∀ k, 1 ≤ k → ∀ t, t < J → ∀ y, ¬ Bad k y →
      (Spec.sb b (P.eval ((k * (x₀ + (y + t)) : ℕ) : ℤ)) : ℝ) - Spec.sb b (P.eval ((k * (x₀ + y) : ℕ) : ℤ))
        = (CA.sd b (rlow b P K η k x₀ y + a * k * t) : ℝ) - CA.sd b (rlow b P K η k x₀ y) := by
    intro k hk t ht y hy
    have e1 : Spec.sb b (P.eval ((k * (x₀ + (y + t)) : ℕ) : ℤ))
        = CA.sd b ((P.eval ((k * (x₀ + y) : ℕ) : ℤ)).toNat + a * k * t) := by
      show CA.sd b (P.eval ((k * (x₀ + (y + t)) : ℕ) : ℤ)).toNat = _
      rw [n_shift P hd hlead k x₀ y t (hpos k hk y)]
    have e2 : Spec.sb b (P.eval ((k * (x₀ + y) : ℕ) : ℤ))
        = CA.sd b ((P.eval ((k * (x₀ + y) : ℕ) : ℤ)).toNat) := rfl
    rw [e1, e2]
    have hT : a * k * t ≤ a * k * J := Nat.mul_le_mul_left _ ht.le
    simp only [hBad, not_le] at hy
    have hy' : (P.eval ((k * (x₀ + y) : ℕ) : ℤ)).toNat % b ^ (Nat.clog b (4 * a * K * b ^ (22 * η / 100 + 1)))
        + a * k * J < b ^ (Nat.clog b (4 * a * K * b ^ (22 * η / 100 + 1))) := hy
    exact sd_shift_guard b hb (Nat.clog b (4 * a * K * b ^ (22 * η / 100 + 1))) _ _ (by omega)
  have hoff : ∀ t, t < J → ∀ y, ¬ Bad k₁ y → ¬ Bad k₂ y → Φ (y + t) - Φ y = Ψ t y := by
    intro t ht y h1 h2
    have d1 := hdig k₁ hk₁1 t ht y h1
    have d2 := hdig k₂ hk₂1 t ht y h2
    simp only [hΦ, hΨ]
    linear_combination γ * d1 - γ * d2
  set G : ℕ → ℝ := fun k => (((range H).filter (Bad k)).card : ℝ) with hG
  have hrep : ∀ t ∈ range J, ‖∑ y ∈ range (H - t), Spec.e (Φ (y + t) - Φ y)‖
      ≤ ‖∑ y ∈ range (H - t), Spec.e (Ψ t y)‖ + 2 * (G k₁ + G k₂) := by
    intro t ht
    rw [mem_range] at ht
    have r := replace_off_guard (H - t) (fun y => Φ (y + t) - Φ y) (Ψ t)
      (fun y => Bad k₁ y ∨ Bad k₂ y) ((range H).filter (Bad k₁) ∪ (range H).filter (Bad k₂))
      (fun y _ hb => hoff t ht y (fun h => hb (Or.inl h)) (fun h => hb (Or.inr h)))
      (by
        intro y hy hb
        rw [mem_union, mem_filter, mem_filter, mem_range]
        rcases hb with h | h
        · exact Or.inl ⟨by omega, h⟩
        · exact Or.inr ⟨by omega, h⟩)
    refine r.trans (add_le_add le_rfl ?_)
    have h1 := card_union_le ((range H).filter (Bad k₁)) ((range H).filter (Bad k₂))
    have : ((((range H).filter (Bad k₁) ∪ (range H).filter (Bad k₂)).card : ℕ) : ℝ)
        ≤ G k₁ + G k₂ := by simp only [hG]; exact_mod_cast h1
    linarith
  -- guard sets are small
  have hb0 : (0:ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hb1r : (1:ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
  have hV1 : 1 ≤ V := Nat.one_le_pow _ _ (by omega)
  set e := 22 * η / 100 with he
  set f := 18 * η / 100 with hf
  have hGb : ∀ k, 1 ≤ k → k < 2 * K → G k ≤ 6 * b * ((H:ℕ):ℝ) ^ ((96:ℝ) / 100) := by
    intro k hk hk2
    set m := a * k with hm
    have hm1 : 1 ≤ m := by rw [hm]; nlinarith
    set A := (P.eval ((k * (x₀ + 0) : ℕ) : ℤ)).toNat with hA
    have hr : ∀ y, rlow b P K η k x₀ y = (m * y + A) % V := by
      intro y
      have := n_shift P hd hlead k x₀ 0 y (hpos k hk 0)
      simp only [zero_add] at this
      show (P.eval ((k * (x₀ + y) : ℕ) : ℤ)).toNat % Vtop b (P.coeff 1).toNat K η = _
      rw [this, ← ha_def, ← hV, ← hA, ← hm, add_comm]
    have hfil : (range H).filter (Bad k)
        = (range H).filter (fun y => V ≤ (m * y + A) % V + m * J) := by
      refine filter_congr (fun y _ => ?_)
      simp only [hBad, hr y, hm]
    have hgc := guard_count m A V (m * J) H hm1 hV1
    rw [Nat.mul_div_cancel_left J (by omega : 0 < m)] at hgc
    have hVge : m * b ^ e ≤ V := by
      have h1 : 4 * a * K * b ^ (e + 1) ≤ V := Nat.le_pow_clog hb1 _
      have h2 : m ≤ 4 * a * K := by rw [hm]; nlinarith
      have h3 : b ^ e ≤ b ^ (e + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      calc m * b ^ e ≤ (4 * a * K) * b ^ (e + 1) := Nat.mul_le_mul h2 h3
        _ ≤ V := h1
    have heη : e ≤ η := by omega
    have hdiv : m * H / V ≤ b ^ (η - e) := by
      calc m * H / V ≤ m * H / (m * b ^ e) := Nat.div_le_div_left hVge (by positivity)
        _ = H / b ^ e := Nat.mul_div_mul_left _ _ (by omega)
        _ = b ^ (η - e) := Nat.pow_div heη (by omega)
    have hnat : (m * H / V + 2) * (J + 1) ≤ 6 * b ^ (η - e + f) := by
      have p1 : 1 ≤ b ^ (η - e) := Nat.one_le_pow _ _ (by omega)
      have p2 : 1 ≤ b ^ f := Nat.one_le_pow _ _ (by omega)
      have hJf : J = b ^ f := rfl
      have e3 : b ^ (η - e + f) = b ^ (η - e) * b ^ f := pow_add _ _ _
      rw [hJf, e3]
      calc (m * H / V + 2) * (b ^ f + 1) ≤ (b ^ (η - e) + 2) * (b ^ f + 1) :=
            Nat.mul_le_mul (by omega) le_rfl
        _ ≤ (3 * b ^ (η - e)) * (2 * b ^ f) := Nat.mul_le_mul (by omega) (by omega)
        _ = 6 * (b ^ (η - e) * b ^ f) := by ring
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
    have hG' : G k ≤ (((m * H / V + 2) * (J + 1) : ℕ) : ℝ) := by
      simp only [hG]; rw [hfil]; push_cast at hgc ⊢; exact hgc
    calc G k ≤ (((m * H / V + 2) * (J + 1) : ℕ) : ℝ) := hG'
      _ ≤ ((6 * b ^ (η - e + f) : ℕ) : ℝ) := by exact_mod_cast hnat
      _ = 6 * ((b ^ (η - e + f) : ℕ) : ℝ) := by push_cast; ring
      _ ≤ 6 * (b * ((H:ℕ):ℝ) ^ ((96:ℝ) / 100)) := by gcongr
      _ = _ := by ring
  have hG1 := hGb k₁ hk₁1 (by rw [mem_Ico] at hk₁; omega)
  have hG2 := hGb k₂ hk₂1 (by rw [mem_Ico] at hk₂; omega)
  -- assemble
  have hsumL := hL η (by omega) X K hK hKX hKq k₁ hk₁ k₂ hk₂ hgood x₀ hx₀ Q hQ
  have hv := vdc_run H J hJ1 hJH Φ
  set hh : ℝ := ((H:ℕ):ℝ) with hhh
  have hhpos : (0:ℝ) < hh := by rw [hhh]; exact_mod_cast (by omega : 0 < H)
  have hh1 : (1:ℝ) ≤ hh := by rw [hhh]; exact_mod_cast hH1
  have hJr : (0:ℝ) < J := by exact_mod_cast hJ1
  have hinner : ∑ t ∈ range J, ‖∑ y ∈ range (H - t), Spec.e (Φ (y + t) - Φ y)‖
      ≤ C * J * hh ^ (1 - c) + J * (2 * (12 * b * hh ^ ((96:ℝ) / 100))) := by
    calc ∑ t ∈ range J, ‖∑ y ∈ range (H - t), Spec.e (Φ (y + t) - Φ y)‖
        ≤ ∑ t ∈ range J, (‖∑ y ∈ range (H - t), Spec.e (Ψ t y)‖ + 2 * (G k₁ + G k₂)) :=
          sum_le_sum hrep
      _ = ∑ t ∈ range J, ‖∑ y ∈ range (H - t), Spec.e (Ψ t y)‖ + J * (2 * (G k₁ + G k₂)) := by
          rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
      _ ≤ C * J * hh ^ (1 - c) + J * (2 * (12 * b * hh ^ ((96:ℝ) / 100))) := by
          gcongr
          all_goals linarith
  have hfinal : ‖∑ y ∈ range H, Spec.e (Φ y)‖ ^ 2 ≤ 4 * (|C| + 24 * b) * hh ^ (2 - 2 * c') := by
    have e1 : hh * hh ^ (1 - c) = hh ^ (2 - c) := by
      rw [show (2:ℝ) - c = 1 + (1 - c) by ring, Real.rpow_add hhpos, Real.rpow_one]
    have e2 : hh * hh ^ ((96:ℝ) / 100) = hh ^ (1 + (96:ℝ) / 100) := by
      rw [Real.rpow_add hhpos, Real.rpow_one]
    have m1 : hh ^ (2 - c) ≤ hh ^ (2 - 2 * c') := Real.rpow_le_rpow_of_exponent_le hh1 (by linarith)
    have m2 : hh ^ (1 + (96:ℝ) / 100) ≤ hh ^ (2 - 2 * c') :=
      Real.rpow_le_rpow_of_exponent_le hh1 (by linarith)
    have hp0 : 0 ≤ hh ^ (2 - 2 * c') := by positivity
    have hq0 : 0 ≤ hh ^ (2 - c) := by positivity
    have hC : C * hh ^ (2 - c) ≤ |C| * hh ^ (2 - 2 * c') := by
      calc C * hh ^ (2 - c) ≤ |C| * hh ^ (2 - c) := by
            exact mul_le_mul_of_nonneg_right (le_abs_self C) hq0
        _ ≤ |C| * hh ^ (2 - 2 * c') := mul_le_mul_of_nonneg_left m1 (abs_nonneg C)
    have hv' : ‖∑ y ∈ range H, Spec.e (Φ y)‖ ^ 2
        ≤ 4 * hh / J * (C * J * hh ^ (1 - c) + J * (2 * (12 * b * hh ^ ((96:ℝ) / 100)))) := by
      refine hv.trans ?_
      have : (0:ℝ) ≤ 4 * (H:ℝ) / J := by positivity
      exact mul_le_mul_of_nonneg_left hinner this
    have hsimp : 4 * hh / J * (C * J * hh ^ (1 - c) + J * (2 * (12 * b * hh ^ ((96:ℝ) / 100))))
        = 4 * (C * (hh * hh ^ (1 - c)) + 24 * b * (hh * hh ^ ((96:ℝ) / 100))) := by
      field_simp; ring
    rw [hsimp, e1, e2] at hv'
    have hb24 : 24 * (b:ℝ) * hh ^ (1 + (96:ℝ) / 100) ≤ 24 * b * hh ^ (2 - 2 * c') := by gcongr
    nlinarith
  have hR0 : 0 ≤ 2 * Real.sqrt (|C| + 24 * b) * hh ^ (1 - c') := by positivity
  have hsq : (2 * Real.sqrt (|C| + 24 * b) * hh ^ (1 - c')) ^ 2 = 4 * (|C| + 24 * b) * hh ^ (2 - 2 * c') := by
    have hp : (hh ^ (1 - c')) ^ 2 = hh ^ (2 - 2 * c') := by
      rw [← Real.rpow_mul_natCast hhpos.le]; congr 1; push_cast; ring
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), hp]; ring
  have hS0 : 0 ≤ ‖∑ y ∈ range H, Spec.e (Φ y)‖ := norm_nonneg _
  have : ‖∑ y ∈ range H, Spec.e (Φ y)‖ ≤ 2 * Real.sqrt (|C| + 24 * b) * hh ^ (1 - c') := by
    nlinarith [hfinal, hsq]
  exact this

/-! ## A: good pairs are dense, with the saving `1/1000` fixed before `a` -/

/-- `Dense` with the saving `c` given (the body of `PL.Dense`). -/
def DenseC (b q₁ q₂ : ℕ) (c : ℝ) (G : ℕ → ℕ → ℕ → ℕ → ℕ → Prop) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ η K : ℕ, Hr b η ^ 2 ≤ K → K ≤ b ^ (q₁ * (η + 1)) →
    (((Ico K (2 * K) ×ˢ Ico K (2 * K)).filter
        (fun p : ℕ × ℕ => ¬ G η (η / q₂) K p.1 p.2)).card : ℝ) ≤ C * (K : ℝ) ^ 2 * Hr b η ^ (-c)

lemma denseC_dense (b q₁ q₂ : ℕ) (c : ℝ) (hc : 0 < c) (G : ℕ → ℕ → ℕ → ℕ → ℕ → Prop)
    (h : DenseC b q₁ q₂ c G) : Dense b q₁ q₂ G := ⟨c, hc, h⟩

lemma denseC_and (b q₁ q₂ : ℕ) (hb : 2 ≤ b) (c : ℝ) (G₁ G₂ : ℕ → ℕ → ℕ → ℕ → ℕ → Prop)
    (h₁ : DenseC b q₁ q₂ c G₁) (h₂ : DenseC b q₁ q₂ c G₂) :
    DenseC b q₁ q₂ c (fun η lv K k₁ k₂ => G₁ η lv K k₁ k₂ ∧ G₂ η lv K k₁ k₂) := by
  obtain ⟨C₁, hC₁, h1⟩ := h₁
  obtain ⟨C₂, hC₂, h2⟩ := h₂
  refine ⟨C₁ + C₂, by positivity, ?_⟩
  intro η K hK1 hK2
  have e1 := h1 η K hK1 hK2
  have e2 := h2 η K hK1 hK2
  have hsub : (Ico K (2 * K) ×ˢ Ico K (2 * K)).filter
        (fun p : ℕ × ℕ => ¬ (G₁ η (η / q₂) K p.1 p.2 ∧ G₂ η (η / q₂) K p.1 p.2))
      ⊆ (Ico K (2 * K) ×ˢ Ico K (2 * K)).filter (fun p : ℕ × ℕ => ¬ G₁ η (η / q₂) K p.1 p.2)
        ∪ (Ico K (2 * K) ×ˢ Ico K (2 * K)).filter (fun p : ℕ × ℕ => ¬ G₂ η (η / q₂) K p.1 p.2) := by
    intro p hp
    rw [mem_filter] at hp
    rw [mem_union, mem_filter, mem_filter]
    by_cases g : G₁ η (η / q₂) K p.1 p.2
    · exact Or.inr ⟨hp.1, fun g2 => hp.2 ⟨g, g2⟩⟩
    · exact Or.inl ⟨hp.1, g⟩
  have hc := (card_le_card hsub).trans (card_union_le _ _)
  have hc' : (((Ico K (2 * K) ×ˢ Ico K (2 * K)).filter
        (fun p : ℕ × ℕ => ¬ (G₁ η (η / q₂) K p.1 p.2 ∧ G₂ η (η / q₂) K p.1 p.2))).card : ℝ)
      ≤ (((Ico K (2 * K) ×ˢ Ico K (2 * K)).filter
          (fun p : ℕ × ℕ => ¬ G₁ η (η / q₂) K p.1 p.2)).card : ℝ)
        + (((Ico K (2 * K) ×ˢ Ico K (2 * K)).filter
          (fun p : ℕ × ℕ => ¬ G₂ η (η / q₂) K p.1 p.2)).card : ℝ) := by exact_mod_cast hc
  have fin : (((Ico K (2 * K) ×ˢ Ico K (2 * K)).filter
        (fun p : ℕ × ℕ => ¬ (G₁ η (η / q₂) K p.1 p.2 ∧ G₂ η (η / q₂) K p.1 p.2))).card : ℝ)
      ≤ (C₁ + C₂) * (K : ℝ) ^ 2 * Hr b η ^ (-c) := by
    nlinarith [hc', e1, e2]
  convert fin

lemma denseC_mono (b q₁ q₂ : ℕ) (c : ℝ) (G G' : ℕ → ℕ → ℕ → ℕ → ℕ → Prop)
    (hGG : ∀ η lv K k₁ k₂, G η lv K k₁ k₂ → G' η lv K k₁ k₂) (h : DenseC b q₁ q₂ c G) :
    DenseC b q₁ q₂ c G' := by
  obtain ⟨C, hC, h1⟩ := h
  refine ⟨C, hC, fun η K hK1 hK2 => le_trans ?_ (h1 η K hK1 hK2)⟩
  have hsub : (Ico K (2 * K) ×ˢ Ico K (2 * K)).filter (fun p : ℕ × ℕ => ¬ G' η (η / q₂) K p.1 p.2)
      ⊆ (Ico K (2 * K) ×ˢ Ico K (2 * K)).filter (fun p : ℕ × ℕ => ¬ G η (η / q₂) K p.1 p.2) := by
    intro p hp
    rw [mem_filter] at hp ⊢
    exact ⟨hp.1, fun hG => hp.2 (hGG _ _ _ _ _ hG)⟩
  exact_mod_cast card_le_card hsub

lemma denseC_of_kbad (b q₁ q₂ : ℕ) (hb : 2 ≤ b) (hq₂ : 1000000 ≤ q₂) (A0 : ℝ) (hA0 : 0 ≤ A0)
    (Q : ℕ → ℕ → ℕ → ℕ → Prop)
    (hk : ∀ η K : ℕ, Hr b η ^ 2 ≤ K →
      (((Ico K (2 * K)).filter (fun k => ¬ Q η (η / q₂) K k)).card : ℝ)
        ≤ (VB b K : ℝ) * (2 * (Nb b (η / q₂) : ℝ) + 1)
          * (A0 * (Nb b (η / q₂) : ℝ) * K * Hr b η ^ (-(1:ℝ) / 200))) :
    DenseC b q₁ q₂ (1 / 1000) (fun η lv K k₁ _ => Q η lv K k₁) ∧
      DenseC b q₁ q₂ (1 / 1000) (fun η lv K _ k₂ => Q η lv K k₂) := by
  obtain ⟨C, hC, hfin⟩ := fin_helper b q₁ q₂ hb hq₂ A0 hA0
  have main : ∀ η K : ℕ, Hr b η ^ 2 ≤ K → K ≤ b ^ (q₁ * (η + 1)) →
      (((Ico K (2 * K)).filter (fun k => ¬ Q η (η / q₂) K k)).card : ℝ) * K
        ≤ C * (K:ℝ) ^ 2 * Hr b η ^ (-(1:ℝ) / 1000) := by
    intro η K hK1 hK2
    have h1 := hk η K hK1
    have h2 := hfin η K hK1 hK2
    obtain ⟨hN1, -⟩ := Nb_le b η q₂ hb (by omega)
    have hVB1 : (1:ℝ) ≤ VB b K := by
      have : 1 ≤ VB b K := by rw [VB]; omega
      exact_mod_cast this
    have h2N : (1:ℝ) ≤ 2 * (Nb b (η / q₂) : ℝ) + 1 := by linarith
    have hK0 : (0:ℝ) ≤ K := Nat.cast_nonneg _
    have hT0 : 0 ≤ A0 * (Nb b (η / q₂) : ℝ) * K * Hr b η ^ (-(1:ℝ) / 200) := by
      have := Hr_pos b η hb; positivity
    have hsq : (VB b K : ℝ) * (2 * (Nb b (η / q₂) : ℝ) + 1)
        ≤ (VB b K : ℝ) ^ 2 * (2 * (Nb b (η / q₂) : ℝ) + 1) ^ 2 := by
      have hxy := one_le_mul_of_one_le_of_one_le hVB1 h2N
      calc (VB b K : ℝ) * (2 * (Nb b (η / q₂) : ℝ) + 1)
          ≤ ((VB b K : ℝ) * (2 * (Nb b (η / q₂) : ℝ) + 1)) ^ 2 := by nlinarith
        _ = _ := by ring
    calc (((Ico K (2 * K)).filter (fun k => ¬ Q η (η / q₂) K k)).card : ℝ) * K
        ≤ (VB b K : ℝ) * (2 * (Nb b (η / q₂) : ℝ) + 1)
          * (A0 * (Nb b (η / q₂) : ℝ) * K * Hr b η ^ (-(1:ℝ) / 200)) * K := by gcongr
      _ ≤ (VB b K : ℝ) ^ 2 * (2 * (Nb b (η / q₂) : ℝ) + 1) ^ 2
          * (A0 * (Nb b (η / q₂) : ℝ) * K * Hr b η ^ (-(1:ℝ) / 200)) * K := by gcongr
      _ ≤ _ := h2
  refine ⟨⟨C, hC, fun η K hK1 hK2 => ?_⟩,
    ⟨C, hC, fun η K hK1 hK2 => ?_⟩⟩
  · have e := card_pairs_fst K (fun k => Q η (η / q₂) K k)
    have m := main η K hK1 hK2
    have : -(1:ℝ) / 1000 = -(1 / 1000) := by ring
    rw [this] at m
    convert (le_of_eq e).trans m using 1
  · have e := card_pairs_snd K (fun k => Q η (η / q₂) K k)
    have m := main η K hK1 hK2
    have : -(1:ℝ) / 1000 = -(1 / 1000) := by ring
    rw [this] at m
    convert (le_of_eq e).trans m using 1



lemma denseC_of_kbad2 (b q₁ q₂ : ℕ) (hb : 2 ≤ b) (hq₂ : 1000000 ≤ q₂) (A0 : ℝ) (hA0 : 0 ≤ A0)
    (Q : ℕ → ℕ → ℕ → ℕ → ℕ → Prop)
    (hk : ∀ η K : ℕ, Hr b η ^ 2 ≤ K → ∀ k₂ ∈ Ico K (2 * K),
      (((Ico K (2 * K)).filter (fun k => ¬ Q η (η / q₂) K k k₂)).card : ℝ)
        ≤ (VB b K : ℝ) ^ 2 * (2 * (Nb b (η / q₂) : ℝ) + 1) ^ 2
          * (A0 * (Nb b (η / q₂) : ℝ) * K * Hr b η ^ (-(1:ℝ) / 200))) :
    DenseC b q₁ q₂ (1 / 1000) Q := by
  obtain ⟨C, hC, hfin⟩ := fin_helper b q₁ q₂ hb hq₂ A0 hA0
  refine ⟨C, hC, fun η K hK1 hK2 => ?_⟩
  set I := Ico K (2 * K)
  set T := (VB b K : ℝ) ^ 2 * (2 * (Nb b (η / q₂) : ℝ) + 1) ^ 2
          * (A0 * (Nb b (η / q₂) : ℝ) * K * Hr b η ^ (-(1:ℝ) / 200)) with hT
  have hsplit : (I ×ˢ I).filter (fun p : ℕ × ℕ => ¬ Q η (η / q₂) K p.1 p.2)
      ⊆ I.biUnion (fun k₂ => ((I.filter (fun k => ¬ Q η (η / q₂) K k k₂)).image (fun k => (k, k₂)))) := by
    intro p hp
    rw [mem_filter, mem_product] at hp
    rw [mem_biUnion]
    refine ⟨p.2, hp.1.2, ?_⟩
    rw [mem_image]
    exact ⟨p.1, by rw [mem_filter]; exact ⟨hp.1.1, hp.2⟩, rfl⟩
  have h1 := (card_le_card hsplit).trans card_biUnion_le
  have h2 : ∀ k₂ ∈ I, ((((I.filter (fun k => ¬ Q η (η / q₂) K k k₂)).image (fun k => (k, k₂))).card : ℕ) : ℝ) ≤ T := by
    intro k₂ hk₂
    exact (Nat.cast_le.mpr card_image_le).trans (hk η K hK1 k₂ hk₂)
  have h3 : ((((I ×ˢ I).filter (fun p : ℕ × ℕ => ¬ Q η (η / q₂) K p.1 p.2)).card : ℕ) : ℝ)
      ≤ (I.card : ℝ) * T := by
    refine (Nat.cast_le.mpr h1).trans ?_
    push_cast
    refine (sum_le_sum h2).trans ?_
    rw [sum_const, nsmul_eq_mul]
  have hI : (I.card : ℝ) = K := by
    simp only [I, Nat.card_Ico]
    have : 2 * K - K = K := by omega
    rw [this]
  rw [hI] at h3
  have h4 := hfin η K hK1 hK2
  have : -(1:ℝ) / 1000 = -(1 / 1000) := by ring
  rw [this] at h4
  have h5 : (K:ℝ) * T = T * K := by ring
  rw [h5] at h3
  exact h3.trans h4


/-- A with the saving fixed: for `q₂ ≥ 10⁶` and every `a ≥ 1`, the good pairs are dense with
saving `1/1000` (`a` enters only the constant, through `A0 = 5 + a`, `5 + 2a`). -/
theorem denseC_good (b : ℕ) (hb : 2 ≤ b) (q₁ : ℕ) (q₂ : ℕ) (hq₂ : 1000000 ≤ q₂) (a : ℕ)
    (ha : 1 ≤ a) :
    DenseC b q₁ q₂ (1 / 1000) (fun η lv K k₁ k₂ => Good b a η lv K k₁ k₂) := by
  have g1 := (denseC_of_kbad b q₁ q₂ hb hq₂ (5 + a) (by positivity) (fun η lv K k => T1 b a η lv K k)
    (fun η K hK => kbad_T1 b a η q₂ K hb ha (by omega) hK)).1
  have g1' := (denseC_of_kbad b q₁ q₂ hb hq₂ (5 + a) (by positivity) (fun η lv K k => T1 b a η lv K k)
    (fun η K hK => kbad_T1 b a η q₂ K hb ha (by omega) hK)).2
  have g2 := denseC_of_kbad2 b q₁ q₂ hb hq₂ (5 + a) (by positivity)
    (fun η lv _ k₁ _ => T2 b a η lv k₁)
    (fun η K hK _ _ => kbad_T2 b a η q₂ K hb ha hq₂ hK)
  have g3 := denseC_of_kbad2 b q₁ q₂ hb hq₂ (5 + a) (by positivity)
    (fun η lv K k₁ k₂ => T3 b a η lv K k₁ k₂)
    (fun η K hK k₂ _ => kbad_T3 b a η q₂ K k₂ hb ha hq₂ hK)
  have g4 := denseC_of_kbad2 b q₁ q₂ hb hq₂ (5 + 2 * a) (by positivity)
    (fun η lv K k₁ _ => T4 b a η lv K k₁)
    (fun η K hK _ _ => kbad_T4 b a η q₂ K hb ha hq₂ hK)
  have g5 := denseC_of_kbad2 b q₁ q₂ hb hq₂ (5 + a) (by positivity)
    (fun η lv _ k₁ _ => T5 b a η lv k₁)
    (fun η K hK _ _ => kbad_T5 b a η q₂ K hb ha hq₂ hK)
  have := denseC_and b q₁ q₂ hb _ _ _ g1
    (denseC_and b q₁ q₂ hb _ _ _ g1' (denseC_and b q₁ q₂ hb _ _ _ g2
      (denseC_and b q₁ q₂ hb _ _ _ g3 (denseC_and b q₁ q₂ hb _ _ _ g4 g5))))
  exact denseC_mono b q₁ q₂ _ _ _ (fun η lv K k₁ k₂ h => h) this

theorem pair_linear_runsU (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z)
    (u : ℝ) (hu : 0 < u) (D : ℕ) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ P : Polynomial ℤ, P.natDegree = 1 → 0 < P.leadingCoeff →
      ∃ C : ℝ, 0 ≤ C ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      ∀ K : ℕ, (X : ℝ) ^ u ≤ K → K ≤ X →
      ∃ H : ℕ, (X : ℝ) ^ c ≤ H ∧ (H : ℝ) ≤ (X : ℝ) ^ (1 - c) ∧
        (((Ico K (2 * K) ×ˢ Ico K (2 * K)).filter
            (fun p : ℕ × ℕ => ¬ RunBound b P γ D X H p.1 p.2 (C * (H : ℝ) ^ (1 - c)))).card : ℝ)
          ≤ C * (K : ℝ) ^ 2 * (X : ℝ) ^ (-c) := by
  set q₁ : ℕ := ⌈2 / u⌉₊ + 2 with hq₁
  have hq₁2 : 2 ≤ q₁ := by omega
  have hq₁r : (2:ℝ) ≤ q₁ := by exact_mod_cast hq₁2
  have hq₁u : 2 / (q₁:ℝ) ≤ u := by
    have h1 : 2 / u ≤ (⌈2/u⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈2/u⌉₊ : ℝ) ≤ q₁ := by rw [hq₁]; push_cast; linarith
    have hq : (0:ℝ) < q₁ := by positivity
    rw [div_le_iff₀ hq]; rw [div_le_iff₀ hu] at h1; nlinarith
  obtain ⟨q₂₁, hB⟩ := run_bound_of_goodU b hb γ hγ D q₁ (by omega)
  set q₂ := max 1000000 q₂₁ with hq₂
  set cA : ℝ := 1 / 1000 with hcA_def
  have hcA : 0 < cA := by norm_num
  have hA := fun a ha => denseC_good b hb q₁ q₂ (le_max_left _ _) a ha
  obtain ⟨cB, hcB, hBc⟩ := hB q₂ (le_max_right _ _)
  have hq₁pos : (0:ℝ) < q₁ := by linarith
  set c : ℝ := min (1 / (2 * q₁)) (min cB (cA / (2 * q₁))) with hc
  have hc0 : 0 < c := lt_min (by positivity) (lt_min hcB (by positivity))
  have hc1 : c ≤ 1 / (2 * q₁) := min_le_left _ _
  have hcB' : c ≤ cB := le_trans (min_le_right _ _) (min_le_left _ _)
  have hcA' : c ≤ cA / (2 * q₁) := le_trans (min_le_right _ _) (min_le_right _ _)
  have hq₁inv : 1 / (2 * (q₁:ℝ)) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  refine ⟨c, hc0, by linarith, fun P hd hlead => ?_⟩
  set a : ℕ := (P.coeff 1).toNat with ha_def
  have hlc : P.leadingCoeff = P.coeff 1 := by rw [Polynomial.leadingCoeff, hd]
  have ha : 1 ≤ a := by
    have := hlead; rw [hlc] at this; rw [ha_def]; omega
  obtain ⟨CA, hCA, hAd⟩ := hA a ha
  obtain ⟨CB, η₀, hBr⟩ := hBc P hd hlead
  set C' : ℝ := max CA (max CB 0) with hC'
  have hC'0 : 0 ≤ C' := le_trans (le_max_right _ _) (le_max_right _ _)
  have hC'A : CA ≤ C' := le_max_left _ _
  have hC'B : CB ≤ C' := le_trans (le_max_left _ _) (le_max_right _ _)
  refine ⟨C', hC'0, b ^ (q₁ * η₀ + 2 * q₁), ?_⟩
  intro X hX K hKl hKu
  have hb1 : 1 < b := by omega
  have hbpos : 0 < b := by omega
  have hX0 : X ≠ 0 := by
    have : 0 < b ^ (q₁ * η₀ + 2 * q₁) := by positivity
    omega
  set n := Nat.log b X with hn_def
  have hn : q₁ * η₀ + 2 * q₁ ≤ n := Nat.le_log_of_pow_le hb1 hX
  have hbn : b ^ n ≤ X := Nat.pow_log_le_self b hX0
  have hXn : X < b ^ (n + 1) := Nat.lt_pow_succ_log_self hb1 X
  set η := n / q₁ with hη
  obtain ⟨t, ht⟩ : ∃ t, t = q₁ * η := ⟨_, rfl⟩
  have htn : t ≤ n ∧ n < t + q₁ := by
    have e1 := Nat.div_add_mod n q₁
    have e2 := Nat.mod_lt n (by omega : 0 < q₁)
    rw [← hη, ← ht] at e1
    omega
  have hηη₀ : η₀ ≤ η := by
    have : q₁ * η₀ ≤ q₁ * η := by rw [← ht]; omega
    exact Nat.le_of_mul_le_mul_left this (by omega)
  set H : ℕ := b ^ η with hH
  have F1 : X ≤ H ^ (2 * q₁) := by
    rw [hH, ← pow_mul]
    have : n + 1 ≤ η * (2 * q₁) := by
      have : η * (2 * q₁) = 2 * t := by rw [ht]; ring
      omega
    exact le_trans hXn.le (Nat.pow_le_pow_right hbpos this)
  have F2 : H ^ q₁ ≤ X := by
    rw [hH, ← pow_mul]
    have : η * q₁ ≤ n := by rw [mul_comm, ← ht]; exact htn.1
    exact le_trans (Nat.pow_le_pow_right hbpos this) hbn
  have F3 : K ≤ b ^ (q₁ * (η + 1)) := by
    have : n + 1 ≤ q₁ * (η + 1) := by rw [mul_add, ← ht]; omega
    exact le_trans hKu (le_trans hXn.le (Nat.pow_le_pow_right hbpos this))
  have hXr : (1:ℝ) ≤ X := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hX0
  have hX0r : (0:ℝ) < X := by linarith
  have hHr : (H : ℝ) = Hr b η := by rw [hH, Hr]; push_cast; ring
  have hH1 : (1:ℝ) ≤ H := by rw [hHr]; exact Hr_one_le b η hb
  have hH0 : (0:ℝ) ≤ H := by linarith
  have R1 : (X:ℝ) ^ ((1:ℝ) / (2 * q₁ : ℕ)) ≤ H :=
    rpow_inv_le_of_le_pow _ _ hX0r.le hH0 _ (by omega) (by exact_mod_cast F1)
  have R1' : (X:ℝ) ^ (1 / (2 * (q₁:ℝ))) ≤ H := by
    have : ((2 * q₁ : ℕ) : ℝ) = 2 * (q₁:ℝ) := by push_cast; ring
    rw [this] at R1; exact R1
  have R2 : (H:ℝ) ≤ (X:ℝ) ^ ((1:ℝ) / q₁) := by
    have h1 : ((H:ℝ) ^ q₁) ^ ((1:ℝ) / q₁) ≤ (X:ℝ) ^ ((1:ℝ) / q₁) :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast F2) (by positivity)
    rwa [one_div, Real.pow_rpow_inv_natCast hH0 (by omega), ← one_div] at h1
  have hHK : Hr b η ^ 2 ≤ K := by
    rw [← hHr]
    have h1 : (H:ℝ) ^ 2 ≤ ((X:ℝ) ^ ((1:ℝ) / q₁)) ^ 2 := by gcongr
    rw [← Real.rpow_natCast ((X:ℝ) ^ ((1:ℝ) / q₁)), ← Real.rpow_mul hX0r.le] at h1
    refine h1.trans (le_trans ?_ hKl)
    refine Real.rpow_le_rpow_of_exponent_le hXr ?_
    have : (1:ℝ) / q₁ * ((2:ℕ):ℝ) = 2 / q₁ := by push_cast; ring
    rw [this]; exact hq₁u
  refine ⟨H, ?_, ?_, ?_⟩
  · calc (X:ℝ) ^ c ≤ (X:ℝ) ^ (1 / (2 * (q₁:ℝ))) := Real.rpow_le_rpow_of_exponent_le hXr hc1
      _ ≤ H := R1'
  · refine R2.trans (Real.rpow_le_rpow_of_exponent_le hXr ?_)
    have : (1:ℝ) / q₁ ≤ 1 / 2 := by rw [div_le_div_iff₀ hq₁pos (by norm_num)]; linarith
    linarith
  · have hsub : (Ico K (2 * K) ×ˢ Ico K (2 * K)).filter
          (fun p : ℕ × ℕ => ¬ RunBound b P γ D X H p.1 p.2 (C' * (H : ℝ) ^ (1 - c)))
        ⊆ (Ico K (2 * K) ×ˢ Ico K (2 * K)).filter
          (fun p : ℕ × ℕ => ¬ Good b a η (η / q₂) K p.1 p.2) := by
      intro p hp
      rw [mem_filter] at hp ⊢
      refine ⟨hp.1, fun hg => hp.2 ?_⟩
      rw [mem_product] at hp
      have hrb := hBr η hηη₀ X K hHK hKu F3 p.1 hp.1.1 p.2 hp.1.2 hg
      refine runBound_mono b P γ D X H p.1 p.2 _ _ ?_ hrb
      have e1 : (H : ℝ) ^ (1 - cB) ≤ (H : ℝ) ^ (1 - c) :=
        Real.rpow_le_rpow_of_exponent_le hH1 (by linarith)
      have e0 : (0:ℝ) ≤ (H : ℝ) ^ (1 - cB) := by positivity
      have : ((b ^ η : ℕ) : ℝ) = H := by rw [hH]
      rw [this]
      calc CB * (H:ℝ) ^ (1 - cB) ≤ C' * (H:ℝ) ^ (1 - cB) := by gcongr
        _ ≤ C' * (H:ℝ) ^ (1 - c) := by gcongr
    have hcard := hAd η K hHK F3
    have hc2 : (((Ico K (2 * K) ×ˢ Ico K (2 * K)).filter
          (fun p : ℕ × ℕ => ¬ RunBound b P γ D X H p.1 p.2 (C' * (H : ℝ) ^ (1 - c)))).card : ℝ)
        ≤ (((Ico K (2 * K) ×ˢ Ico K (2 * K)).filter
          (fun p : ℕ × ℕ => ¬ Good b a η (η / q₂) K p.1 p.2)).card : ℝ) := by
      exact_mod_cast card_le_card hsub
    have hc3 : (((Ico K (2 * K) ×ˢ Ico K (2 * K)).filter
          (fun p : ℕ × ℕ => ¬ Good b a η (η / q₂) K p.1 p.2)).card : ℝ)
        ≤ CA * (K : ℝ) ^ 2 * Hr b η ^ (-cA) := by convert hcard
    have hpow : Hr b η ^ (-cA) ≤ (X : ℝ) ^ (-c) := by
      rw [← hHr]
      have h1 := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hX0r (1 / (2 * (q₁:ℝ)))) R1'
        (by linarith : -cA ≤ 0)
      rw [← Real.rpow_mul hX0r.le] at h1
      refine h1.trans (Real.rpow_le_rpow_of_exponent_le hXr ?_)
      have : 1 / (2 * (q₁:ℝ)) * -cA = -(cA / (2 * q₁)) := by ring
      rw [this]; linarith
    have hK2 : (0:ℝ) ≤ (K:ℝ) ^ 2 := by positivity
    calc _ ≤ _ := hc2
      _ ≤ CA * (K : ℝ) ^ 2 * Hr b η ^ (-cA) := hc3
      _ ≤ C' * (K : ℝ) ^ 2 * (X : ℝ) ^ (-c) := by
          have hA0 : (0:ℝ) ≤ Hr b η ^ (-cA) := by unfold Hr; positivity
          have s1 : CA * (K : ℝ) ^ 2 * Hr b η ^ (-cA) ≤ C' * (K : ℝ) ^ 2 * Hr b η ^ (-cA) := by
            have := mul_le_mul_of_nonneg_right hC'A (mul_nonneg hK2 hA0)
            linarith [this]
          have s2 : C' * (K : ℝ) ^ 2 * Hr b η ^ (-cA) ≤ C' * (K : ℝ) ^ 2 * (X : ℝ) ^ (-c) :=
            mul_le_mul_of_nonneg_left hpow (mul_nonneg hC'0 hK2)
          linarith


end PL

namespace PLU

open PL

/-- **PROVED**: Paper 4's pair estimate for linear `P` (one `D`), with the saving `c` chosen before
`P`: for `b ≥ 2`, `(b-1)γ ∉ ℤ`, `u > 0`, `D`, one `c > 0` serves every `P` with `natDegree P = 1`
and positive leading coefficient (the proof of `H4.pair_linear` with the saving moved above `P`). -/
theorem pair_linear_uniform (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z)
    (u : ℝ) (hu : 0 < u) (D : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ P : Polynomial ℤ, P.natDegree = 1 → 0 < P.leadingCoeff →
      H4.IntPU.PairEstC b P γ u D c := by
  obtain ⟨c, hc, hc1, Hrun⟩ := pair_linear_runsU b hb γ hγ u hu D
  refine ⟨c * c, by positivity, fun P hd hlead => ?_⟩
  obtain ⟨C, hC, X₀, hmain⟩ := Hrun P hd hlead
  refine ⟨2 * C + 1, max X₀ 1, ?_⟩
  intro X hX K hKl hKu a a' haa R hR
  have hX1 : 1 ≤ X := le_trans (le_max_right _ _) hX
  have hXr : (1 : ℝ) ≤ X := by exact_mod_cast hX1
  have hX0 : (0 : ℝ) < X := by linarith
  obtain ⟨H, hHl, hHu, hbad⟩ := hmain X (le_trans (le_max_left _ _) hX) K hKl hKu
  have hH1r : (1 : ℝ) ≤ H := le_trans (Real.one_le_rpow hXr hc.le) hHl
  have hH1 : 1 ≤ H := by exact_mod_cast hH1r
  have hH0 : (0 : ℝ) < H := by linarith
  have hcc : c * c ≤ c := by nlinarith
  set E : ℝ := (X : ℝ) ^ (1 - c * c) with hE
  have hE0 : 0 ≤ E := by positivity
  -- exponent facts
  have hXc : (X : ℝ) ^ (1 - c) ≤ E := Real.rpow_le_rpow_of_exponent_le hXr (by linarith)
  have hHneg : (H : ℝ) ^ (-c) ≤ (X : ℝ) ^ (-(c * c)) := by
    have h := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hX0 c) hHl
      (by linarith : -c ≤ 0)
    rw [← Real.rpow_mul hX0.le] at h
    convert h using 2; ring
  -- bound for a good pair
  have hgoodB : (X : ℝ) / H * (C * (H : ℝ) ^ (1 - c)) + H ≤ (C + 1) * E := by
    have h1 : (X : ℝ) / H * (C * (H : ℝ) ^ (1 - c)) = C * ((X : ℝ) * (H : ℝ) ^ (-c)) := by
      rw [Real.rpow_sub hH0, Real.rpow_one, Real.rpow_neg hH0.le]
      field_simp
    have h2 : (X : ℝ) * (X : ℝ) ^ (-(c * c)) = E := by
      rw [hE, Real.rpow_sub hX0, Real.rpow_one, Real.rpow_neg hX0.le]
      field_simp
    have h3 : C * ((X : ℝ) * (H : ℝ) ^ (-c)) ≤ C * E := by
      rw [← h2]; gcongr
    rw [h1]
    nlinarith [hHu, hXc]
  -- termwise
  set T : ℕ × ℕ → ℝ := fun p => ‖∑ x ∈ Ico (a p.1 p.2) (a' p.1 p.2),
      Spec.e (γ * (Spec.sb b (P.eval ((p.1 * x : ℕ) : ℤ)) : ℝ)
        - γ * (Spec.sb b (P.eval ((p.2 * x : ℕ) : ℤ)) : ℝ) + (R p.1 p.2).eval (x : ℝ))‖ with hT
  have htriv : ∀ p : ℕ × ℕ, T p ≤ X := by
    intro p
    refine (norm_sum_e_le _ _).trans ?_
    rw [Nat.card_Ico]
    have := haa p.1 p.2
    have : a' p.1 p.2 - a p.1 p.2 ≤ X := by omega
    exact_mod_cast this
  set S := Ico K (2 * K) ×ˢ Ico K (2 * K) with hS
  set G := fun p : ℕ × ℕ => RunBound b P γ D X H p.1 p.2 (C * (H : ℝ) ^ (1 - c)) with hG
  have hsum : ∑ k₁ ∈ Ico K (2 * K), ∑ k₂ ∈ Ico K (2 * K),
        ‖∑ x ∈ Ico (a k₁ k₂) (a' k₁ k₂),
          Spec.e (γ * (Spec.sb b (P.eval ((k₁ * x : ℕ) : ℤ)) : ℝ)
            - γ * (Spec.sb b (P.eval ((k₂ * x : ℕ) : ℤ)) : ℝ) + (R k₁ k₂).eval (x : ℝ))‖
      = ∑ p ∈ S, T p := by
    rw [hS, sum_product]
  rw [hsum, ← sum_filter_add_sum_filter_not S G]
  have hcardS : (S.card : ℝ) = (K : ℝ) ^ 2 := by
    rw [hS, card_product, Nat.card_Ico]
    have : 2 * K - K = K := by omega
    rw [this]; push_cast; ring
  have hgoodsum : ∑ p ∈ S.filter G, T p ≤ (K : ℝ) ^ 2 * ((C + 1) * E) := by
    calc ∑ p ∈ S.filter G, T p ≤ ∑ p ∈ S.filter G, (C + 1) * E := by
          refine sum_le_sum (fun p hp => ?_)
          rw [mem_filter] at hp
          have hpB := interval_of_runs b P γ D X H p.1 p.2 _ (by positivity) hH1 hp.2
            (a p.1 p.2) (a' p.1 p.2) (haa p.1 p.2).1 (haa p.1 p.2).2 (R p.1 p.2) (hR p.1 p.2)
          exact hpB.trans hgoodB
      _ = ((S.filter G).card : ℝ) * ((C + 1) * E) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (S.card : ℝ) * ((C + 1) * E) := by
          gcongr
          exact filter_subset _ _
      _ = _ := by rw [hcardS]
  have hbadsum : ∑ p ∈ S.filter (fun p => ¬ G p), T p ≤ C * (K : ℝ) ^ 2 * E := by
    calc ∑ p ∈ S.filter (fun p => ¬ G p), T p ≤ ∑ p ∈ S.filter (fun p => ¬ G p), (X : ℝ) :=
          sum_le_sum (fun p _ => htriv p)
      _ = ((S.filter (fun p => ¬ G p)).card : ℝ) * X := by rw [sum_const, nsmul_eq_mul]
      _ ≤ C * (K : ℝ) ^ 2 * (X : ℝ) ^ (-c) * X := by gcongr
      _ = C * (K : ℝ) ^ 2 * (X : ℝ) ^ (1 - c) := by
          rw [Real.rpow_sub hX0, Real.rpow_one, Real.rpow_neg hX0.le]
          field_simp
      _ ≤ C * (K : ℝ) ^ 2 * E := by gcongr
  have hK2 : (0 : ℝ) ≤ (K : ℝ) ^ 2 := by positivity
  nlinarith [hgoodsum, hbadsum]


/-- check: the uniform statement gives back the public `H4.pair_linear` form. -/
theorem pair_linear_of_uniform (b : ℕ) (hb : 2 ≤ b) (P : Polynomial ℤ) (hd : P.natDegree = 1)
    (hlead : 0 < P.leadingCoeff) (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z)
    (u : ℝ) (hu : 0 < u) : PairEst b P γ u :=
  H4.IntPU.pairEst_of_uniform b 1 γ u (fun D => pair_linear_uniform b hb γ hγ u hu D) P hd hlead

end PLU

end H4

#print axioms H4.PL.run_low_digitsU
#print axioms H4.PL.run_bound_of_goodU
#print axioms H4.PL.denseC_good
#print axioms H4.PL.pair_linear_runsU
#print axioms H4.PLU.pair_linear_uniform
#print axioms H4.PLU.pair_linear_of_uniform
