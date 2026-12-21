import DigitSums.H1.D1220.Q12912.Linked7

/-!
# Q12912: composite-modulus assembly for `prop:struct-decomp` (d = 3), NEXT-ATTACK B of Q12409

Only proved Lean pieces of Q12409 (`Linked7`) are assembled; no new mathematics.
-/

open Finset

namespace Q12409
open Classical

section Pushed

variable {r p : ℕ}

/-- Nested push-forward of the `(h,k)` sum along `castHom : ZMod r → ZMod p`. -/
theorem nested_pushforward {n : ℕ} [NeZero r] [NeZero p] (φ : ZMod r → ZMod p)
    (ν1 : ZMod r → ℝ) (cw : ZMod r → ZMod r → ℝ) (G : (Fin n → ZMod p) → (Fin n → ZMod p) → ℝ) :
    ∑ h : Fin n → ZMod r, (∏ v, ν1 (h v)) * ∑ k : Fin n → ZMod r, (∏ v, cw (h v) (k v)) *
        G (fun v => φ (h v)) (fun v => φ (k v)) =
      ∑ k' : Fin n → ZMod p, ∑ h' : Fin n → ZMod p,
        (∏ v, ∑ a ∈ Finset.univ.filter (fun a => φ a = h' v),
            ν1 a * ∑ t ∈ Finset.univ.filter (fun t => φ t = k' v), cw a t) * G h' k' := by
  -- push `k`
  have h1 : ∀ h : Fin n → ZMod r,
      ∑ k : Fin n → ZMod r, (∏ v, cw (h v) (k v)) * G (fun v => φ (h v)) (fun v => φ (k v)) =
        ∑ k' : Fin n → ZMod p, (∏ v, ∑ t ∈ Finset.univ.filter (fun t => φ t = k' v), cw (h v) t) *
          G (fun v => φ (h v)) k' := by
    intro h
    exact weighted_pushforward φ (fun v t => cw (h v) t) (fun k' => G (fun v => φ (h v)) k')
  have h2 : ∀ h : Fin n → ZMod r, (∏ v, ν1 (h v)) * ∑ k : Fin n → ZMod r, (∏ v, cw (h v) (k v)) *
        G (fun v => φ (h v)) (fun v => φ (k v)) =
      ∑ k' : Fin n → ZMod p, (∏ v, ν1 (h v) * ∑ t ∈ Finset.univ.filter (fun t => φ t = k' v),
          cw (h v) t) * G (fun v => φ (h v)) k' := by
    intro h
    rw [h1 h, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k' _ => ?_
    rw [Finset.prod_mul_distrib]; ring
  simp_rw [h2]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k' _ => ?_
  exact weighted_pushforward φ
    (fun v a => ν1 a * ∑ t ∈ Finset.univ.filter (fun t => φ t = k' v), cw a t)
    (fun h' => G h' k')

end Pushed

open Classical in
/-- **Composite modulus, digit law with full support (b ≥ r).** `μ` a law on `ZMod r`,
`p ∣ r` prime, `Q` a cubic over `ZMod r` with full symmetric form `a3`; its reduction mod `p`
is `castHom a3`. If `‖E_W ψ_r(Q)‖ ≥ δ`, then the uniform analytic slice rank of the reduced
cubic form over `𝔽_p` is bounded below by `(δ⁴/4) p^{-R-R'}`, for `R, R'` with
`((1 - r μmin⁴) + r μmin⁴ (1 - μmin⁴))^{R+1} ≤ δ⁴/2`, `(1 - μmin²)^{R'+1} ≤ δ⁴ p^{-R}/4`.
(Composite Step 1 + Step 2 of Q12409 `PROOF_v1.md`.) -/
theorem composite_bias_to_uniform_rank {p r n : ℕ} [Fact p.Prime] [NeZero r] (hpr : p ∣ r)
    (μ : ZMod r → ℝ)
    (μmin : ℝ) (hmin0 : 0 < μmin) (hmin : ∀ t, μmin ≤ μ t) (hμ1 : ∑ t, μ t = 1)
    (a3 : Fin n → Fin n → Fin n → ZMod r) (a2 : Fin n → Fin n → ZMod r) (a1 : Fin n → ZMod r)
    (a0 : ZMod r) (δ : ℝ) (hδ : 0 ≤ δ)
    (hbias : δ ≤ ‖∑ y : Fin n → ZMod r, ((∏ s, μ (y s) : ℝ) : ℂ) *
      ZMod.stdAddChar (cubQ a3 a2 a1 a0 y)‖)
    (R R' : ℕ)
    (hR : ((1 - (r : ℝ) * μmin ^ 4) + (r : ℝ) * μmin ^ 4 * (1 - μmin ^ 4)) ^ (R + 1) ≤ δ ^ 4 / 2)
    (hR' : (1 - μmin ^ 2) ^ (R' + 1) ≤ δ ^ 4 / 2 * ((p : ℝ) ^ R)⁻¹ / 2) :
    δ ^ 4 / 2 * ((p : ℝ) ^ R)⁻¹ / 2 * ((p : ℝ) ^ R')⁻¹ ≤
      ∑ k : Fin n → ZMod p, ((p : ℝ) ^ n)⁻¹ *
        ((p : ℝ) ^ Module.finrank (ZMod p)
          (LinearMap.range ((TL (fun s t u => ZMod.castHom hpr (ZMod p) (a3 s t u))).flip k)))⁻¹ := by
  have hp := (Fact.out : p.Prime)
  haveI : NeZero p := ⟨hp.ne_zero⟩
  have hrpos : 0 < r := Nat.pos_of_ne_zero (NeZero.ne r)
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hrpos
  have hcard : (Fintype.card (ZMod r) : ℝ) = r := by rw [ZMod.card]
  have hμ0 : ∀ t, 0 ≤ μ t := fun t => le_trans hmin0.le (hmin t)
  have hμle : ∀ t, μ t ≤ 1 := fun t => by
    rw [← hμ1]; exact Finset.single_le_sum (fun t _ => hμ0 t) (Finset.mem_univ t)
  have hrmin : (r : ℝ) * μmin ≤ 1 := by
    rw [← hμ1]
    calc (r : ℝ) * μmin = ∑ _t : ZMod r, μmin := by
          rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      _ ≤ ∑ t, μ t := Finset.sum_le_sum fun t _ => hmin t
  have hmin1 : μmin ≤ 1 := by nlinarith
  have hm4 : 0 ≤ μmin ^ 4 := by positivity
  have hm4le : μmin ^ 4 ≤ μmin := by
    calc μmin ^ 4 = μmin * μmin ^ 3 := by ring
      _ ≤ μmin * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hmin0.le hmin1) hmin0.le
      _ = μmin := mul_one _
  have hrm4 : (r : ℝ) * μmin ^ 4 ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_left hm4le (by positivity)) hrmin
  have hm2 : μmin ^ 2 ≤ 1 := pow_le_one₀ hmin0.le hmin1
  have hm4m2 : μmin ^ 4 ≤ μmin ^ 2 := pow_le_pow_of_le_one hmin0.le hmin1 (by norm_num)
  have hm4le1 : μmin ^ 4 ≤ 1 := by linarith
  -- laws over ZMod r
  set ν1 : ZMod r → ℝ := fun a => ∑ t, μ t * μ (t + a)
  set π1 : ZMod r → ZMod r → ℝ := fun a c => ∑ t, μ (t + c + a) * μ (t + c) * (μ (t + a) * μ t)
  have hshift : ∀ (g : ZMod r → ℝ) (a : ZMod r), ∑ t, g (t + a) = ∑ t, g t := fun g a =>
    Fintype.sum_equiv (Equiv.addRight a) _ _ (fun t => rfl)
  have hν1_sum : ∑ a, ν1 a = 1 := by
    show ∑ a, ∑ t, μ t * μ (t + a) = 1
    rw [Finset.sum_comm]
    have h1 : ∀ t, ∑ a, μ t * μ (t + a) = μ t := fun t => by
      rw [← Finset.mul_sum]
      have := hshift (fun s => μ s) t
      rw [show (∑ a, μ (t + a)) = ∑ a, μ (a + t) from
        Finset.sum_congr rfl (fun a _ => by rw [add_comm]), this, hμ1, mul_one]
    simp_rw [h1]; exact hμ1
  have hν1_lb : ∀ a, (r : ℝ) * μmin ^ 2 ≤ ν1 a := by
    intro a
    calc (r : ℝ) * μmin ^ 2 = ∑ _t : ZMod r, μmin * μmin := by
          rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]; ring
      _ ≤ ν1 a := Finset.sum_le_sum fun t _ => mul_le_mul (hmin _) (hmin _) hmin0.le (hμ0 _)
  have hν1_pos : ∀ a, 0 < ν1 a := fun a =>
    lt_of_lt_of_le (mul_pos (by linarith) (by positivity)) (hν1_lb a)
  have hν1_le1 : ∀ a, ν1 a ≤ 1 := fun a => by
    rw [← hν1_sum]; exact Finset.single_le_sum (fun a _ => (hν1_pos a).le) (Finset.mem_univ a)
  have hπ1_sum : ∀ a, ∑ c, π1 a c = ν1 a ^ 2 := by
    intro a
    simp only [π1, ν1]
    rw [Finset.sum_comm]
    have : ∀ t : ZMod r, ∑ c, μ (t + c + a) * μ (t + c) * (μ (t + a) * μ t) =
        (μ t * μ (t + a)) * ∑ s, μ s * μ (s + a) := by
      intro t
      rw [Finset.mul_sum, ← hshift (fun s => μ t * μ (t + a) * (μ s * μ (s + a))) t]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [show t + c + a = c + t + a by ring, show t + c = c + t by ring]; ring
    simp_rw [this, ← Finset.sum_mul]; ring
  have hπ1_lb : ∀ a c, (r : ℝ) * μmin ^ 4 ≤ π1 a c := by
    intro a c
    calc (r : ℝ) * μmin ^ 4 = ∑ _t : ZMod r, μmin * μmin * (μmin * μmin) := by
          rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]; ring
      _ ≤ π1 a c := Finset.sum_le_sum fun t _ =>
          mul_le_mul (mul_le_mul (hmin _) (hmin _) hmin0.le (hμ0 _))
            (mul_le_mul (hmin _) (hmin _) hmin0.le (hμ0 _)) (by positivity)
            (mul_nonneg (hμ0 _) (hμ0 _))
  have hπ1_le1 : ∀ a c, π1 a c ≤ 1 := by
    intro a c
    rw [← hμ1]
    refine Finset.sum_le_sum fun t _ => ?_
    have h1 := hμle (t + c + a); have h2 := hμle (t + c); have h3 := hμle (t + a)
    have := hμ0 (t + c + a); have := hμ0 (t + c); have := hμ0 (t + a); have := hμ0 t
    calc μ (t + c + a) * μ (t + c) * (μ (t + a) * μ t) ≤ 1 * 1 * (1 * μ t) := by gcongr
      _ = μ t := by ring
  set cw : ZMod r → ZMod r → ℝ := fun a t => π1 a t / ν1 a ^ 2
  have hcw0 : ∀ a t, 0 ≤ cw a t := fun a t =>
    div_nonneg (le_trans (by positivity) (hπ1_lb a t)) (by positivity)
  have hcw1 : ∀ a, ∑ t, cw a t = 1 := fun a => by
    simp only [cw]; rw [← Finset.sum_div, hπ1_sum, div_self (pow_pos (hν1_pos a) 2).ne']
  have hcw_lb : ∀ a t, μmin ^ 4 ≤ cw a t := by
    intro a t
    simp only [cw]
    rw [le_div_iff₀ (by have := hν1_pos a; positivity)]
    have hν2 : ν1 a ^ 2 ≤ 1 := by
      have := hν1_le1 a; have := (hν1_pos a).le; nlinarith
    have hl := hπ1_lb a t
    have : μmin ^ 4 ≤ (r : ℝ) * μmin ^ 4 := by nlinarith
    nlinarith
  -- Step 1 (analytic, over ZMod r)
  set a3' : Fin n → Fin n → Fin n → ZMod p := fun s t u => ZMod.castHom hpr (ZMod p) (a3 s t u)
  set ρ : ℝ := 1 - (r : ℝ) * μmin ^ 4
  have hρ0 : 0 ≤ ρ := by simp only [ρ]; linarith
  have hρ1 : ρ ≤ 1 := by simp only [ρ]; nlinarith
  set φ : (Fin n → ZMod r) → (Fin n → ZMod r) → Fin n → ℝ := fun h k v =>
    if Tsym a3' (fun s => ZMod.castHom hpr (ZMod p) (k s))
      (fun s => ZMod.castHom hpr (ZMod p) (h s)) v = 0 then (1 : ℝ) else ρ
  have hW3 := weighted_weyl_cubic_N μ hμ0 hμ1 (fun _ _ => μmin ^ 4)
    (fun a c t => mul_le_mul (mul_le_mul (hmin _) (hmin _) hmin0.le (hμ0 _))
      (mul_le_mul (hmin _) (hmin _) hmin0.le (hμ0 _)) (by positivity)
      (mul_nonneg (hμ0 _) (hμ0 _)) |>.trans_eq' (by ring)) a3 a2 a1 a0
  have hνfac : ∀ h : Fin n → ZMod r,
      (∑ y : Fin n → ZMod r, (∏ s, μ (y s)) * ∏ s, μ ((y + h) s)) = ∏ v, ν1 (h v) := by
    intro h
    simp only [ν1, Pi.add_apply, ← Finset.prod_mul_distrib]
    rw [Fintype.prod_sum (fun v t => μ t * μ (t + h v))]
  have hE : δ ^ 4 ≤ ∑ h : Fin n → ZMod r, (∏ v, ν1 (h v)) *
      ∑ k : Fin n → ZMod r, (∏ v, cw (h v) (k v)) * ∏ v, φ h k v := by
    have h4 : δ ^ 4 ≤ ‖∑ y : Fin n → ZMod r, ((∏ s, μ (y s) : ℝ) : ℂ) *
        ZMod.stdAddChar (cubQ a3 a2 a1 a0 y)‖ ^ 4 := pow_le_pow_left₀ hδ hbias 4
    refine le_trans h4 (le_trans hW3 (Finset.sum_le_sum fun h _ => ?_))
    rw [hνfac h, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have hfac : ∀ v, (∑ t, μ (t + k v + h v) * μ (t + k v) * (μ (t + h v) * μ t)) -
        (if Tsym a3 k h v = 0 then 0 else (r : ℝ) * μmin ^ 4) ≤ π1 (h v) (k v) * φ h k v := by
      intro v
      change π1 (h v) (k v) - _ ≤ _
      have h1 := hπ1_le1 (h v) (k v)
      have h0 : 0 ≤ (r : ℝ) * μmin ^ 4 := by positivity
      by_cases hT : Tsym a3' (fun s => ZMod.castHom hpr (ZMod p) (k s))
          (fun s => ZMod.castHom hpr (ZMod p) (h s)) v = 0
      · have hφ : φ h k v = 1 := by simp only [φ, hT, ite_true]
        rw [hφ]
        split_ifs <;> linarith
      · have hφ : φ h k v = ρ := by simp only [φ, hT, ite_false]
        have hne : Tsym a3 k h v ≠ 0 := Tsym_ne_zero_of_castHom hpr a3 k h v hT
        rw [hφ, if_neg hne]
        simp only [ρ]; nlinarith
    have hfac0 : ∀ v, 0 ≤ (∑ t, μ (t + k v + h v) * μ (t + k v) * (μ (t + h v) * μ t)) -
        (if Tsym a3 k h v = 0 then 0 else (r : ℝ) * μmin ^ 4) := by
      intro v
      have := hπ1_lb (h v) (k v)
      simp only [π1] at this
      split_ifs <;> linarith
    have hprod := Finset.prod_le_prod₀ (s := Finset.univ) (fun v _ => hfac0 v) (fun v _ => hfac v)
    have hinv : (∏ v, ν1 (h v))⁻¹ * ∏ v, π1 (h v) (k v) * φ h k v =
        (∏ v, ν1 (h v)) * ((∏ v, cw (h v) (k v)) * ∏ v, φ h k v) := by
      rw [← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib,
        ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun v _ => ?_
      simp only [cw]
      have := (hν1_pos (h v)).ne'
      field_simp
    rw [← hinv]
    exact mul_le_mul_of_nonneg_left hprod (inv_nonneg.mpr
      (Finset.prod_nonneg fun v _ => (hν1_pos _).le))
  -- Step 2 (push to 𝔽_p)
  set q : ZMod r → ZMod p := fun x => ZMod.castHom hpr (ZMod p) x with hq
  have hq_surj : Function.Surjective q := ZMod.castHom_surjective hpr
  have hne1 : ∀ x : ZMod p, x + 1 ≠ x := by
    intro x h; have : (1 : ZMod p) = 0 := by linear_combination h
    exact one_ne_zero this
  set G : (Fin n → ZMod p) → (Fin n → ZMod p) → ℝ := fun h' k' =>
    ∏ v, (if TL a3' h' k' v = 0 then (1 : ℝ) else ρ) with hG
  have hGφ : ∀ h k : Fin n → ZMod r, ∏ v, φ h k v = G (fun v => q (h v)) (fun v => q (k v)) := by
    intro h k
    rfl
  have hE' : δ ^ 4 ≤ ∑ h : Fin n → ZMod r, (∏ v, ν1 (h v)) *
      ∑ k : Fin n → ZMod r, (∏ v, cw (h v) (k v)) * G (fun v => q (h v)) (fun v => q (k v)) := by
    simpa only [hGφ] using hE
  rw [nested_pushforward q ν1 cw G] at hE'
  set wb : ZMod p → ZMod p → ℝ := fun xb tb => ∑ a ∈ Finset.univ.filter (fun a => q a = xb),
    ν1 a * ∑ t ∈ Finset.univ.filter (fun t => q t = tb), cw a t with hwb
  set nub : ZMod p → ℝ := fun xb => ∑ a ∈ Finset.univ.filter (fun a => q a = xb), ν1 a with hnub
  set cwb : ZMod p → ZMod p → ℝ := fun xb tb => wb xb tb / nub xb with hcwb
  have hnub_pos : ∀ xb, 0 < nub xb := by
    intro xb
    obtain ⟨a0, ha0⟩ := hq_surj xb
    refine lt_of_lt_of_le (hν1_pos a0) ?_
    exact Finset.single_le_sum (f := ν1) (fun a _ => (hν1_pos a).le)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha0⟩)
  have hnub_sum : ∑ xb, nub xb = 1 := by
    simp only [hnub]
    rw [Finset.sum_fiberwise (Finset.univ) q ν1, hν1_sum]
  have hnub_le : ∀ xb, nub xb ≤ 1 - μmin ^ 2 := by
    intro xb
    obtain ⟨a1, ha1⟩ := hq_surj (xb + 1)
    refine pushed_le_one_sub q ν1 (fun a => (hν1_pos a).le) hν1_sum (μmin ^ 2) xb (xb + 1)
      (hne1 xb) ?_
    refine le_trans ?_ (Finset.single_le_sum (f := ν1) (fun a _ => (hν1_pos a).le)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ a1, ha1⟩))
    have := hν1_lb a1
    nlinarith [sq_nonneg μmin]
  have hwb_sum : ∀ xb, ∑ tb, wb xb tb = nub xb := by
    intro xb
    simp only [hwb, hnub]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.mul_sum, Finset.sum_fiberwise (Finset.univ) q (cw a), hcw1 a, mul_one]
  have hwb_le : ∀ xb tb, wb xb tb ≤ (1 - μmin ^ 4) * nub xb := by
    intro xb tb
    simp only [hwb, hnub]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    obtain ⟨t1, ht1⟩ := hq_surj (tb + 1)
    have hfib := pushed_le_one_sub q (cw a) (hcw0 a) (hcw1 a) (μmin ^ 4) tb (tb + 1) (hne1 tb)
      (le_trans (hcw_lb a t1) (Finset.single_le_sum (f := cw a) (fun t _ => hcw0 a t)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ t1, ht1⟩)))
    rw [mul_comm (1 - μmin ^ 4)]
    exact mul_le_mul_of_nonneg_left hfib (hν1_pos a).le
  have hcwb0 : ∀ xb tb, 0 ≤ cwb xb tb := by
    intro xb tb
    refine div_nonneg (Finset.sum_nonneg fun a _ => mul_nonneg (hν1_pos a).le
      (Finset.sum_nonneg fun t _ => hcw0 a t)) (hnub_pos xb).le
  have hcwb1 : ∀ xb, ∑ tb, cwb xb tb = 1 := by
    intro xb
    simp only [hcwb]
    rw [← Finset.sum_div, hwb_sum, div_self (hnub_pos xb).ne']
  have hcwb_le : ∀ xb tb, cwb xb tb ≤ 1 - μmin ^ 4 := by
    intro xb tb
    simp only [hcwb]
    rw [div_le_iff₀ (hnub_pos xb)]
    exact hwb_le xb tb
  have hwfac : ∀ xb tb, wb xb tb = nub xb * cwb xb tb := by
    intro xb tb
    simp only [hcwb]
    rw [mul_div_cancel₀ _ (hnub_pos xb).ne']
  have hE'' : δ ^ 4 ≤ ∑ h' : Fin n → ZMod p, (∏ v, nub (h' v)) *
      ∑ k' : Fin n → ZMod p, (∏ v, cwb (h' v) (k' v)) *
        ∏ v, (if TL a3' h' k' v = 0 then (1 : ℝ) else ρ) := by
    refine le_trans hE' (le_of_eq ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h' _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k' _ => ?_
    show (∏ v, wb (h' v) (k' v)) * G h' k' = _
    simp_rw [hwfac]
    rw [Finset.prod_mul_distrib]; ring
  have hθν1 : 1 - μmin ^ 2 ≤ 1 := by nlinarith [sq_nonneg μmin]
  have hθc1 : 1 - μmin ^ 4 ≤ 1 := by linarith
  refine comparison_tail a3' nub cwb (1 - μmin ^ 2) (1 - μmin ^ 4) ρ
    (fun a => (hnub_pos a).le) hnub_sum hnub_le (by linarith) hθν1
    hcwb0 hcwb1 hcwb_le (by linarith) hθc1 hρ0 hρ1 (δ ^ 4) R R' hE'' ?_ hR'
  have : ρ + (1 - ρ) * (1 - μmin ^ 4) =
      (1 - (r : ℝ) * μmin ^ 4) + (r : ℝ) * μmin ^ 4 * (1 - μmin ^ 4) := by simp only [ρ]; ring
  rw [this]; exact hR


/-- Same as `composite_bias_to_uniform_rank` with the reduced cubic tensor named. -/
theorem composite_bias_to_uniform_rank' {p r n : ℕ} [Fact p.Prime] [NeZero r] (hpr : p ∣ r)
    (a3p : Fin n → Fin n → Fin n → ZMod p) (μ : ZMod r → ℝ)
    (μmin : ℝ) (hmin0 : 0 < μmin) (hmin : ∀ t, μmin ≤ μ t) (hμ1 : ∑ t, μ t = 1)
    (a3 : Fin n → Fin n → Fin n → ZMod r) (a2 : Fin n → Fin n → ZMod r) (a1 : Fin n → ZMod r)
    (a0 : ZMod r) (ha3 : ∀ s t u, ZMod.castHom hpr (ZMod p) (a3 s t u) = a3p s t u)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hbias : δ ≤ ‖∑ y : Fin n → ZMod r, ((∏ s, μ (y s) : ℝ) : ℂ) *
      ZMod.stdAddChar (cubQ a3 a2 a1 a0 y)‖)
    (R R' : ℕ)
    (hR : ((1 - (r : ℝ) * μmin ^ 4) + (r : ℝ) * μmin ^ 4 * (1 - μmin ^ 4)) ^ (R + 1) ≤ δ ^ 4 / 2)
    (hR' : (1 - μmin ^ 2) ^ (R' + 1) ≤ δ ^ 4 / 2 * ((p : ℝ) ^ R)⁻¹ / 2) :
    δ ^ 4 / 2 * ((p : ℝ) ^ R)⁻¹ / 2 * ((p : ℝ) ^ R')⁻¹ ≤
      ∑ k : Fin n → ZMod p, ((p : ℝ) ^ n)⁻¹ *
        ((p : ℝ) ^ Module.finrank (ZMod p) (LinearMap.range ((TL a3p).flip k)))⁻¹ := by
  have : a3p = fun s t u => ZMod.castHom hpr (ZMod p) (a3 s t u) := by
    funext s t u; exact (ha3 s t u).symm
  subst this
  exact composite_bias_to_uniform_rank hpr μ μmin hmin0 hmin hμ1 a3 a2 a1 a0 δ hδ hbias R R' hR hR'

open Classical in
/-- **Composite modulus `r ≥ 2`, prime `p ∣ r`, `r ≤ b` (digit form).** For a cubic digit
polynomial with integer coefficients and `|E_{x<b^n} e(Q(x)/r)| ≥ δ`, the full symmetric cubic
form of `Q mod p` has uniform analytic slice average `≥ (δ⁴/4) p^{-R-R'}` for `R, R'` with
`((1 - r/b⁴) + (r/b⁴)(1 - 1/b⁴))^{R+1} ≤ δ⁴/2` and `(1 - 1/b²)^{R'+1} ≤ δ⁴ p^{-R}/4`. -/
theorem digit_cubic_bias_to_uniform_rank_comp {p r n b : ℕ} [Fact p.Prime] [NeZero r] (hpr : p ∣ r)
    (hrb : r ≤ b)
    (A3 : Fin n → Fin n → Fin n → ℤ) (A2 : Fin n → Fin n → ℤ) (A1 : Fin n → ℤ) (A0 : ℤ)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hbias : δ * (b : ℝ) ^ n ≤
      ‖∑ x : Fin n → Fin b, ee (((cubQ A3 A2 A1 A0 (dv x) : ℤ) : ℝ) / r)‖)
    (R R' : ℕ)
    (hR : ((1 - (r : ℝ) * (1 / (b : ℝ)) ^ 4) +
      (r : ℝ) * (1 / (b : ℝ)) ^ 4 * (1 - (1 / (b : ℝ)) ^ 4)) ^ (R + 1) ≤ δ ^ 4 / 2)
    (hR' : (1 - (1 / (b : ℝ)) ^ 2) ^ (R' + 1) ≤ δ ^ 4 / 2 * ((p : ℝ) ^ R)⁻¹ / 2) :
    δ ^ 4 / 2 * ((p : ℝ) ^ R)⁻¹ / 2 * ((p : ℝ) ^ R')⁻¹ ≤
      ∑ k : Fin n → ZMod p, ((p : ℝ) ^ n)⁻¹ * ((p : ℝ) ^ Module.finrank (ZMod p)
        (LinearMap.range ((TL (fun s t u => (A3 s t u : ZMod p))).flip k)))⁻¹ := by
  have hp := (Fact.out : p.Prime)
  have hr0 : r ≠ 0 := NeZero.ne r
  have hb1 : 1 ≤ b := le_trans (Nat.pos_of_ne_zero hr0) hrb
  have hbpos : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hcast : ∀ x : Fin n → Fin b, ee (((cubQ A3 A2 A1 A0 (dv x) : ℤ) : ℝ) / r) =
      (ZMod.stdAddChar (cubQ (fun s t u => (A3 s t u : ZMod r)) (fun s t => (A2 s t : ZMod r))
        (fun s => (A1 s : ZMod r)) (A0 : ZMod r) (fun s => ((x s : ℕ) : ZMod r))) : ℂ) := by
    intro x
    rw [ee_intCast_div]
    congr 1
    simp only [cubQ, dv]
    push_cast
    rfl
  simp_rw [hcast] at hbias
  rw [digit_avg_to_law r b n (fun y => (ZMod.stdAddChar (cubQ (fun s t u => (A3 s t u : ZMod r))
    (fun s t => (A2 s t : ZMod r)) (fun s => (A1 s : ZMod r)) (A0 : ZMod r) y) : ℂ)), norm_mul,
    norm_pow, Complex.norm_natCast] at hbias
  have hbias' : δ ≤ ‖∑ y : Fin n → ZMod r, ((∏ s, dlaw b r (y s) : ℝ) : ℂ) *
      ZMod.stdAddChar (cubQ (fun s t u => (A3 s t u : ZMod r)) (fun s t => (A2 s t : ZMod r))
        (fun s => (A1 s : ZMod r)) (A0 : ZMod r) y)‖ := by
    have hbn : (0 : ℝ) < (b : ℝ) ^ n := by positivity
    rw [mul_comm] at hbias
    exact le_of_mul_le_mul_left hbias hbn
  have key := composite_bias_to_uniform_rank' hpr (fun s t u => (A3 s t u : ZMod p)) (dlaw b r) (1 / (b : ℝ)) (by positivity)
    (dlaw_ge hrb) (dlaw_sum hb1) (fun s t u => (A3 s t u : ZMod r)) (fun s t => (A2 s t : ZMod r))
    (fun s => (A1 s : ZMod r)) (A0 : ZMod r) (fun s t u => map_intCast _ _) δ hδ hbias' R R' hR hR'
  exact key

end Q12409

