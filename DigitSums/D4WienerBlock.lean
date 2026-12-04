/-
Copyright (c) 2026 Martin. All rights reserved.
Formalization of Task L015 (Paper D4 `goldbach_almost_all.tex`, Lemma `lem:e2-wiener-block`):
- Full unconditional proof of the discrete block Wiener-norm bound on `ℤ / 2^L ℤ`:
  1. `cos_prod_telescoping`: `2^B * sin(π x) * ∏_{j < B} cos(π 2^j x) = sin(π 2^B x)`.
  2. `S_B_zero_le`: `S_B(0, β) ≤ B + 2` for all `B ≥ 1` and `β ∈ [0, 1)`.
  3. `S_B_le`: `S_B(α, β) ≤ B + 2 + 2^B ((1 + π |α|)^B - 1)` for all `B ≥ 1`, `α ∈ ℝ`, `β ∈ [0, 1)`.
  4. `lem_e2_wiener_block`: `F_L(α) ≤ (B + 2 + 2^B ((1 + π |α|)^B - 1))^{⌈L / B⌉}` for all `L, B ≥ 1`,
     and `F_L(α) ≤ (B + 3) * 2^{ε L}` whenever `(B + 3)^{1 / B} ≤ 2^ε` and `|α| ≤ (2 π B 2^B)^{-1}`.
-/
import Mathlib

set_option autoImplicit false

namespace DigitSums.D4WienerBlock

open Finset Real

/-- Product-of-cosines form of the discrete Wiener norm `F_L(α)` on `ℤ / 2^L ℤ`:
`F_L(α) = ∑_{h < 2^L} ∏_{j < L} |cos(π (α - 2^j h / 2^L))|`. -/
noncomputable def FL (L : ℕ) (α : ℝ) : ℝ :=
  ∑ h ∈ Finset.range (2 ^ L), ∏ j ∈ Finset.range L,
    |Real.cos (Real.pi * (α - (2 : ℝ) ^ j * (h : ℝ) / (2 : ℝ) ^ L))|

/-- Shifted `B`-bit block sum `S_B(α, β)` for `β ∈ [0, 1)`. -/
noncomputable def SB (B : ℕ) (α β : ℝ) : ℝ :=
  ∑ r ∈ Finset.range (2 ^ B), ∏ j ∈ Finset.range B,
    |Real.cos (Real.pi * (α - (2 : ℝ) ^ j * ((r : ℝ) + β) / (2 : ℝ) ^ B))|

/-- Block bound constant `M_B(α) = B + 2 + 2^B ((1 + π |α|)^B - 1)`. -/
noncomputable def MB (B : ℕ) (α : ℝ) : ℝ :=
  (B : ℝ) + 2 + (2 : ℝ) ^ B * ((1 + Real.pi * |α|) ^ B - 1)

/-! ## 1. Telescoping cosine product and `sin(π u) ≥ 2 min(u, 1 - u)` -/

lemma cos_prod_telescoping (B : ℕ) (x : ℝ) :
    (2 : ℝ) ^ B * Real.sin (Real.pi * x) * ∏ j ∈ Finset.range B, Real.cos (Real.pi * (2 : ℝ) ^ j * x) =
      Real.sin (Real.pi * (2 : ℝ) ^ B * x) := by
  induction B with
  | zero => simp
  | succ B ih =>
    rw [Finset.prod_range_succ, pow_succ]
    have hstep : (2 : ℝ) ^ B * 2 * Real.sin (Real.pi * x) *
        ((∏ j ∈ Finset.range B, Real.cos (Real.pi * (2 : ℝ) ^ j * x)) *
          Real.cos (Real.pi * (2 : ℝ) ^ B * x)) =
        2 * ((2 : ℝ) ^ B * Real.sin (Real.pi * x) *
          ∏ j ∈ Finset.range B, Real.cos (Real.pi * (2 : ℝ) ^ j * x)) *
          Real.cos (Real.pi * (2 : ℝ) ^ B * x) := by ring
    rw [hstep, ih]
    have h2sin := Real.sin_two_mul (Real.pi * (2 : ℝ) ^ B * x)
    have harg : 2 * (Real.pi * (2 : ℝ) ^ B * x) = Real.pi * ((2 : ℝ) ^ B * 2) * x := by ring
    rw [harg] at h2sin
    linarith

lemma two_mul_le_sin_pi {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    2 * u ≤ Real.sin (Real.pi * u) := by
  have ht0 : 0 ≤ Real.pi * u := by positivity
  have ht1 : Real.pi * u ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
  have hj := Real.mul_le_sin ht0 ht1
  have heq : 2 / Real.pi * (Real.pi * u) = 2 * u := by field_simp [Real.pi_ne_zero]
  linarith

lemma two_mul_one_sub_le_sin_pi {u : ℝ} (hu0 : 1 / 2 ≤ u) (hu1 : u ≤ 1) :
    2 * (1 - u) ≤ Real.sin (Real.pi * u) := by
  have hsym : Real.sin (Real.pi * u) = Real.sin (Real.pi * (1 - u)) := by
    rw [show Real.pi * (1 - u) = Real.pi - Real.pi * u by ring, Real.sin_pi_sub]
  rw [hsym]
  exact two_mul_le_sin_pi (by linarith) (by linarith)

lemma harmonic_le_one_add_log (n : ℕ) (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ) ≤ 1 + Real.log (n : ℝ) := by
  induction n with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
      rw [hIcc, Finset.sum_insert hnot]
      have hih := ih hm
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
      have hstep : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
        have h1 : Real.log ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) ≤ (m : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 :=
          Real.log_le_sub_one_of_pos (by positivity)
        rw [Real.log_div hm_pos.ne' (by positivity)] at h1
        have hsub : (m : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 = -((1 : ℝ) / ((m + 1 : ℕ) : ℝ)) := by
          push_cast; field_simp [show (m : ℝ) + 1 ≠ 0 by linarith]; ring
        linarith
      linarith

private lemma prod_le_one_of_bounds (n : ℕ) (f : ℕ → ℝ)
    (h0 : ∀ j < n, 0 ≤ f j) (h1 : ∀ j < n, f j ≤ 1) :
    ∏ j ∈ Finset.range n, f j ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ]
    have hih := ih (fun j hj => h0 j (by omega)) (fun j hj => h1 j (by omega))
    have hnn : 0 ≤ ∏ j ∈ Finset.range n, f j :=
      Finset.prod_nonneg (fun j hj => h0 j (by have := Finset.mem_range.mp hj; omega))
    nlinarith [h0 n (Nat.lt_succ_self n), h1 n (Nat.lt_succ_self n)]

private lemma prod_abs_cos_le_one (B : ℕ) (g : ℕ → ℝ) :
    ∏ j ∈ Finset.range B, |Real.cos (g j)| ≤ 1 :=
  prod_le_one_of_bounds B _ (fun _ _ => abs_nonneg _) (fun _ _ => Real.abs_cos_le_one _)

/-! ## 2. Bound on `S_B(0, β)` for `β ∈ [0, 1)` -/

theorem S_B_zero_le {B : ℕ} (hB : 1 ≤ B) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    SB B 0 β ≤ (B : ℝ) + 2 := by
  unfold SB
  have hcos_eq : ∀ r : ℕ, ∏ j ∈ Finset.range B,
      |Real.cos (Real.pi * (0 - (2 : ℝ) ^ j * ((r : ℝ) + β) / (2 : ℝ) ^ B))| =
      ∏ j ∈ Finset.range B, |Real.cos (Real.pi * (2 : ℝ) ^ j * (((r : ℝ) + β) / (2 : ℝ) ^ B))| := by
    intro r
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [zero_sub, mul_neg, Real.cos_neg]
    congr 2; ring
  simp_rw [hcos_eq]
  rcases eq_or_lt_of_le hβ0 with rfl | hβ_pos
  · have hzero : ∀ r ∈ Finset.range (2 ^ B), r ≠ 0 →
        ∏ j ∈ Finset.range B, |Real.cos (Real.pi * (2 : ℝ) ^ j * (((r : ℝ) + 0) / (2 : ℝ) ^ B))| = 0 := by
      intro r hr hr0
      have hr_lt : r < 2 ^ B := Finset.mem_range.mp hr
      have htel := cos_prod_telescoping B ((r : ℝ) / (2 : ℝ) ^ B)
      have hrhs : Real.sin (Real.pi * (2 : ℝ) ^ B * ((r : ℝ) / (2 : ℝ) ^ B)) = 0 := by
        have : Real.pi * (2 : ℝ) ^ B * ((r : ℝ) / (2 : ℝ) ^ B) = (r : ℝ) * Real.pi := by
          field_simp [show (2 : ℝ) ^ B ≠ 0 by positivity]
        rw [this, Real.sin_nat_mul_pi]
      rw [hrhs] at htel
      have hsin_ne : Real.sin (Real.pi * ((r : ℝ) / (2 : ℝ) ^ B)) ≠ 0 := by
        have hpos : 0 < Real.pi * ((r : ℝ) / (2 : ℝ) ^ B) := by
          have : (0 : ℝ) < (r : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hr0
          positivity
        have hlt : Real.pi * ((r : ℝ) / (2 : ℝ) ^ B) < Real.pi := by
          have : (r : ℝ) < (2 : ℝ) ^ B := by exact_mod_cast hr_lt
          have hdiv : (r : ℝ) / (2 : ℝ) ^ B < 1 := (div_lt_one (by positivity)).mpr this
          nlinarith [Real.pi_pos]
        exact (Real.sin_pos_of_pos_of_lt_pi hpos hlt).ne'
      have hprod0 : ∏ j ∈ Finset.range B, Real.cos (Real.pi * (2 : ℝ) ^ j * ((r : ℝ) / (2 : ℝ) ^ B)) = 0 := by
        have hne : (2 : ℝ) ^ B * Real.sin (Real.pi * ((r : ℝ) / (2 : ℝ) ^ B)) ≠ 0 :=
          mul_ne_zero (by positivity) hsin_ne
        exact (mul_eq_zero.mp htel).resolve_left hne
      rw [← Finset.abs_prod]
      have harg : ∀ j, Real.pi * (2 : ℝ) ^ j * (((r : ℝ) + 0) / (2 : ℝ) ^ B) =
          Real.pi * (2 : ℝ) ^ j * ((r : ℝ) / (2 : ℝ) ^ B) := fun j => by ring
      simp_rw [harg, hprod0, abs_zero]
    rw [Finset.sum_eq_single 0]
    · simp; linarith
    · intro r hr hr0; exact hzero r hr hr0
    · intro h0; exact absurd (Finset.mem_range.mpr (pow_pos (by norm_num) B)) h0
  · rcases eq_or_lt_of_le hB with rfl | hB2
    · have hle1 : ∀ r ∈ Finset.range (2 ^ 1),
          ∏ j ∈ Finset.range 1, |Real.cos (Real.pi * (2 : ℝ) ^ j * (((r : ℝ) + β) / (2 : ℝ) ^ 1))| ≤ 1 := by
        intro r _; exact prod_abs_cos_le_one 1 _
      calc ∑ r ∈ Finset.range (2 ^ 1), ∏ j ∈ Finset.range 1,
              |Real.cos (Real.pi * (2 : ℝ) ^ j * (((r : ℝ) + β) / (2 : ℝ) ^ 1))|
          ≤ ∑ _r ∈ Finset.range (2 ^ 1), (1 : ℝ) := Finset.sum_le_sum hle1
        _ = 2 := by simp
        _ ≤ (1 : ℕ) + 2 := by norm_num
    · have hterm_le1 : ∀ r : ℕ, ∏ j ∈ Finset.range B,
          |Real.cos (Real.pi * (2 : ℝ) ^ j * (((r : ℝ) + β) / (2 : ℝ) ^ B))| ≤ 1 :=
        fun r => prod_abs_cos_le_one B _
      have hterm_tel : ∀ r : ℕ, r < 2 ^ B →
          ∏ j ∈ Finset.range B, |Real.cos (Real.pi * (2 : ℝ) ^ j * (((r : ℝ) + β) / (2 : ℝ) ^ B))| ≤
            1 / ((2 : ℝ) ^ B * Real.sin (Real.pi * (((r : ℝ) + β) / (2 : ℝ) ^ B))) := by
        intro r hr
        set t : ℝ := ((r : ℝ) + β) / (2 : ℝ) ^ B
        have ht0 : 0 < t := by positivity
        have ht1 : t < 1 := by
          rw [div_lt_one (by positivity)]
          have : (r : ℝ) + 1 ≤ (2 : ℝ) ^ B := by exact_mod_cast hr
          linarith
        have hsin_pos : 0 < Real.sin (Real.pi * t) :=
          Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
        rw [← Finset.abs_prod]
        have htel := cos_prod_telescoping B t
        have hprod_eq : ∏ j ∈ Finset.range B, Real.cos (Real.pi * (2 : ℝ) ^ j * t) =
            Real.sin (Real.pi * (2 : ℝ) ^ B * t) / ((2 : ℝ) ^ B * Real.sin (Real.pi * t)) := by
          rw [eq_div_iff (mul_ne_zero (by positivity) hsin_pos.ne')]
          linarith
        rw [hprod_eq, abs_div, abs_of_pos (mul_pos (by positivity) hsin_pos)]
        exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by positivity)
      set H : ℕ := 2 ^ (B - 1)
      have h2B : 2 ^ B = 2 * H := by
        dsimp [H]; rw [← pow_succ']; congr 1; omega
      have hH2 : 2 ≤ H := by
        have : 2 ^ 1 ≤ 2 ^ (B - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        simpa [H] using this
      let f : ℕ → ℝ := fun r =>
        ∏ j ∈ Finset.range B, |Real.cos (Real.pi * (2 : ℝ) ^ j * (((r : ℝ) + β) / (2 : ℝ) ^ B))|
      change ∑ r ∈ Finset.range (2 ^ B), f r ≤ (B : ℝ) + 2
      have hsplit : ∑ r ∈ Finset.range (2 ^ B), f r =
          f 0 + (∑ r ∈ Finset.Icc 1 (H - 1), f r) +
          (∑ r ∈ Finset.Icc H (2 ^ B - 2), f r) + f (2 ^ B - 1) := by
        have h0 : Finset.range (2 ^ B) = insert 0 (insert (2 ^ B - 1)
            (Finset.Icc 1 (H - 1) ∪ Finset.Icc H (2 ^ B - 2))) := by
          ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_union, Finset.mem_Icc]
          omega
        rw [h0, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
          Finset.sum_union (by rw [Finset.disjoint_left]; intro r hr1 hr2; simp only [Finset.mem_Icc] at hr1 hr2; omega)]
        ring
      rw [hsplit]
      have hlow : ∑ r ∈ Finset.Icc 1 (H - 1), f r ≤ ∑ k ∈ Finset.Icc 1 (H - 1), (1 / 2 : ℝ) / (k : ℝ) := by
        refine Finset.sum_le_sum fun r hr => ?_
        obtain ⟨hr1, hrH⟩ := Finset.mem_Icc.mp hr
        have ht_le : ((r : ℝ) + β) / (2 : ℝ) ^ B ≤ 1 / 2 := by
          rw [div_le_iff₀ (by positivity)]
          have h1 : (r : ℝ) + 1 ≤ (H : ℝ) := by exact_mod_cast (show r + 1 ≤ H by omega)
          have h2 : (2 : ℝ) ^ B = 2 * (H : ℝ) := by exact_mod_cast h2B
          linarith
        have hsin := two_mul_le_sin_pi (by positivity) ht_le
        have h2Bsin : 2 * (r : ℝ) ≤ (2 : ℝ) ^ B * Real.sin (Real.pi * (((r : ℝ) + β) / (2 : ℝ) ^ B)) := by
          have h1 := mul_le_mul_of_nonneg_left hsin (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ B)
          have h2 : (2 : ℝ) ^ B * (2 * (((r : ℝ) + β) / (2 : ℝ) ^ B)) = 2 * ((r : ℝ) + β) := by
            field_simp [show (2 : ℝ) ^ B ≠ 0 by positivity]
          linarith
        calc f r ≤ 1 / ((2 : ℝ) ^ B * Real.sin (Real.pi * (((r : ℝ) + β) / (2 : ℝ) ^ B))) :=
              hterm_tel r (by omega)
          _ ≤ 1 / (2 * (r : ℝ)) :=
              div_le_div_of_nonneg_left (by norm_num) (by exact_mod_cast (show 0 < 2 * r by omega)) h2Bsin
          _ = (1 / 2 : ℝ) / (r : ℝ) := by ring
      have hhigh : ∑ r ∈ Finset.Icc H (2 ^ B - 2), f r ≤ ∑ k ∈ Finset.Icc 1 (H - 1), (1 / 2 : ℝ) / (k : ℝ) := by
        have hbij : ∑ r ∈ Finset.Icc H (2 ^ B - 2), f r =
            ∑ k ∈ Finset.Icc 1 (H - 1), f (2 ^ B - 1 - k) := by
          refine Finset.sum_bij (fun r _ => 2 ^ B - 1 - r) ?_ ?_ ?_ ?_
          · intro r hr; simp only [Finset.mem_Icc] at hr ⊢; omega
          · intro r₁ hr₁ r₂ hr₂ heq; simp only [Finset.mem_Icc] at hr₁ hr₂; omega
          · intro k hk; refine ⟨2 ^ B - 1 - k, ?_, ?_⟩ <;> (simp only [Finset.mem_Icc] at hk ⊢; omega)
          · intro r hr; simp only [Finset.mem_Icc] at hr; congr 1; omega
        rw [hbij]
        refine Finset.sum_le_sum fun k hk => ?_
        obtain ⟨hk1, hkH⟩ := Finset.mem_Icc.mp hk
        set r := 2 ^ B - 1 - k
        have hr_lt : r < 2 ^ B := by omega
        have ht_ge : 1 / 2 ≤ ((r : ℝ) + β) / (2 : ℝ) ^ B := by
          rw [le_div_iff₀ (by positivity)]
          have h1 : (H : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show H ≤ r by omega)
          have h2 : (2 : ℝ) ^ B = 2 * (H : ℝ) := by exact_mod_cast h2B
          linarith
        have ht_le : ((r : ℝ) + β) / (2 : ℝ) ^ B ≤ 1 := by
          rw [div_le_one (by positivity)]
          have : (r : ℝ) + 1 ≤ (2 : ℝ) ^ B := by exact_mod_cast hr_lt
          linarith
        have hsin := two_mul_one_sub_le_sin_pi ht_ge ht_le
        have h2Bsin : 2 * (k : ℝ) ≤ (2 : ℝ) ^ B * Real.sin (Real.pi * (((r : ℝ) + β) / (2 : ℝ) ^ B)) := by
          have h1 := mul_le_mul_of_nonneg_left hsin (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ B)
          have h2 : (2 : ℝ) ^ B * (2 * (1 - ((r : ℝ) + β) / (2 : ℝ) ^ B)) =
              2 * ((2 : ℝ) ^ B - (r : ℝ) - β) := by
            field_simp [show (2 : ℝ) ^ B ≠ 0 by positivity]; ring
          have hrk : (2 : ℝ) ^ B - (r : ℝ) = (k : ℝ) + 1 := by
            have : r + k + 1 = 2 ^ B := by omega
            have : (r : ℝ) + (k : ℝ) + 1 = (2 : ℝ) ^ B := by exact_mod_cast this
            linarith
          linarith
        calc f r ≤ 1 / ((2 : ℝ) ^ B * Real.sin (Real.pi * (((r : ℝ) + β) / (2 : ℝ) ^ B))) :=
              hterm_tel r hr_lt
          _ ≤ 1 / (2 * (k : ℝ)) :=
              div_le_div_of_nonneg_left (by norm_num) (by exact_mod_cast (show 0 < 2 * k by omega)) h2Bsin
          _ = (1 / 2 : ℝ) / (k : ℝ) := by ring
      have hharm := harmonic_le_one_add_log (H - 1) (by omega)
      have hsum_combine : ∑ k ∈ Finset.Icc 1 (H - 1), (1 / 2 : ℝ) / (k : ℝ) +
          ∑ k ∈ Finset.Icc 1 (H - 1), (1 / 2 : ℝ) / (k : ℝ) =
          ∑ k ∈ Finset.Icc 1 (H - 1), (1 : ℝ) / (k : ℝ) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => by ring
      have hlogH : Real.log ((H - 1 : ℕ) : ℝ) ≤ ((B - 1 : ℕ) : ℝ) * Real.log 2 := by
        have hle : ((H - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (B - 1) := by
          have : H - 1 ≤ 2 ^ (B - 1) := by dsimp [H]; omega
          exact_mod_cast this
        calc Real.log ((H - 1 : ℕ) : ℝ) ≤ Real.log ((2 : ℝ) ^ (B - 1)) :=
              Real.log_le_log (by exact_mod_cast (show 0 < H - 1 by omega)) hle
          _ = ((B - 1 : ℕ) : ℝ) * Real.log 2 := Real.log_pow 2 (B - 1)
      have hlog2 : Real.log 2 ≤ 1 := le_of_lt (lt_trans Real.log_two_lt_d9 (by norm_num))
      have hB1 : ((B - 1 : ℕ) : ℝ) = (B : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ B), Nat.cast_one]
      have hf0 : f 0 ≤ 1 := hterm_le1 0
      have hflast : f (2 ^ B - 1) ≤ 1 := hterm_le1 (2 ^ B - 1)
      nlinarith [show (0 : ℝ) ≤ (B : ℝ) - 1 by exact_mod_cast (show 0 ≤ B - 1 by omega)]

/-! ## 3. Perturbation in `α` and `S_B(α, β) ≤ M_B(α)` -/

private lemma prod_perturb_le (B : ℕ) (a b : ℕ → ℝ) (δ : ℝ) (hδ : 0 ≤ δ)
    (ha0 : ∀ j < B, 0 ≤ a j) (ha1 : ∀ j < B, a j ≤ 1)
    (hb0 : ∀ j < B, 0 ≤ b j) (hb : ∀ j < B, b j ≤ a j + δ) :
    ∏ j ∈ Finset.range B, b j ≤ (∏ j ∈ Finset.range B, a j) + ((1 + δ) ^ B - 1) := by
  induction B with
  | zero => simp
  | succ B ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ, pow_succ]
    have hih := ih (fun j hj => ha0 j (by omega)) (fun j hj => ha1 j (by omega))
      (fun j hj => hb0 j (by omega)) (fun j hj => hb j (by omega))
    have hpa0 : 0 ≤ ∏ j ∈ Finset.range B, a j :=
      Finset.prod_nonneg (fun j hj => ha0 j (by have := Finset.mem_range.mp hj; omega))
    have hpa1 : ∏ j ∈ Finset.range B, a j ≤ 1 :=
      prod_le_one_of_bounds B a (fun j hj => ha0 j (by omega)) (fun j hj => ha1 j (by omega))
    have haB0 : 0 ≤ a B := ha0 B (Nat.lt_succ_self B)
    have haB1 : a B ≤ 1 := ha1 B (Nat.lt_succ_self B)
    have hbB : b B ≤ a B + δ := hb B (Nat.lt_succ_self B)
    have h1δ : (1 : ℝ) ≤ (1 + δ) ^ B := one_le_pow₀ (by linarith)
    calc (∏ j ∈ Finset.range B, b j) * b B
        ≤ ((∏ j ∈ Finset.range B, a j) + ((1 + δ) ^ B - 1)) * (a B + δ) :=
          mul_le_mul hih hbB (hb0 B (Nat.lt_succ_self B)) (by linarith)
      _ ≤ (∏ j ∈ Finset.range B, a j) * a B + ((1 + δ) ^ B * (1 + δ) - 1) := by
          nlinarith

theorem S_B_le {B : ℕ} (hB : 1 ≤ B) (α : ℝ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    SB B α β ≤ MB B α := by
  have h0 := S_B_zero_le hB hβ0 hβ1
  unfold SB at h0 ⊢; unfold MB
  have hterm : ∀ r ∈ Finset.range (2 ^ B),
      ∏ j ∈ Finset.range B, |Real.cos (Real.pi * (α - (2 : ℝ) ^ j * ((r : ℝ) + β) / (2 : ℝ) ^ B))| ≤
      (∏ j ∈ Finset.range B, |Real.cos (Real.pi * (0 - (2 : ℝ) ^ j * ((r : ℝ) + β) / (2 : ℝ) ^ B))|) +
        ((1 + Real.pi * |α|) ^ B - 1) := by
    intro r _
    apply prod_perturb_le B
      (fun j => |Real.cos (Real.pi * (0 - (2 : ℝ) ^ j * ((r : ℝ) + β) / (2 : ℝ) ^ B))|)
      (fun j => |Real.cos (Real.pi * (α - (2 : ℝ) ^ j * ((r : ℝ) + β) / (2 : ℝ) ^ B))|)
      (Real.pi * |α|) (by positivity)
      (fun _ _ => abs_nonneg _) (fun _ _ => Real.abs_cos_le_one _)
      (fun _ _ => abs_nonneg _)
    intro j _
    have hlip := Real.abs_cos_sub_cos_le
      (Real.pi * (α - (2 : ℝ) ^ j * ((r : ℝ) + β) / (2 : ℝ) ^ B))
      (Real.pi * (0 - (2 : ℝ) ^ j * ((r : ℝ) + β) / (2 : ℝ) ^ B))
    have hdiff : Real.pi * (α - (2 : ℝ) ^ j * ((r : ℝ) + β) / (2 : ℝ) ^ B) -
        Real.pi * (0 - (2 : ℝ) ^ j * ((r : ℝ) + β) / (2 : ℝ) ^ B) = Real.pi * α := by ring
    rw [hdiff, abs_mul, abs_of_pos Real.pi_pos] at hlip
    have htri := abs_sub_abs_le_abs_sub
      (Real.cos (Real.pi * (α - (2 : ℝ) ^ j * ((r : ℝ) + β) / (2 : ℝ) ^ B)))
      (Real.cos (Real.pi * (0 - (2 : ℝ) ^ j * ((r : ℝ) + β) / (2 : ℝ) ^ B)))
    linarith
  calc ∑ r ∈ Finset.range (2 ^ B), ∏ j ∈ Finset.range B,
          |Real.cos (Real.pi * (α - (2 : ℝ) ^ j * ((r : ℝ) + β) / (2 : ℝ) ^ B))|
      ≤ ∑ r ∈ Finset.range (2 ^ B),
          ((∏ j ∈ Finset.range B, |Real.cos (Real.pi * (0 - (2 : ℝ) ^ j * ((r : ℝ) + β) / (2 : ℝ) ^ B))|) +
            ((1 + Real.pi * |α|) ^ B - 1)) := Finset.sum_le_sum hterm
    _ = (∑ r ∈ Finset.range (2 ^ B), ∏ j ∈ Finset.range B,
          |Real.cos (Real.pi * (0 - (2 : ℝ) ^ j * ((r : ℝ) + β) / (2 : ℝ) ^ B))|) +
          (2 : ℝ) ^ B * ((1 + Real.pi * |α|) ^ B - 1) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
    _ ≤ (B : ℝ) + 2 + (2 : ℝ) ^ B * ((1 + Real.pi * |α|) ^ B - 1) := by linarith

/-! ## 4. Block induction and Lemma `lem:e2-wiener-block` -/

lemma MB_mono {r B : ℕ} (hr : r ≤ B) (α : ℝ) : MB r α ≤ MB B α := by
  unfold MB
  have h1 : (r : ℝ) ≤ (B : ℝ) := by exact_mod_cast hr
  have h2 : (2 : ℝ) ^ r ≤ (2 : ℝ) ^ B := pow_le_pow_right₀ (by norm_num) hr
  have h1le : (1 : ℝ) ≤ 1 + Real.pi * |α| := by linarith [mul_nonneg Real.pi_pos.le (abs_nonneg α)]
  have h3 : (1 + Real.pi * |α|) ^ r - 1 ≤ (1 + Real.pi * |α|) ^ B - 1 := by
    have := pow_le_pow_right₀ h1le hr; linarith
  have hnn : 0 ≤ (1 + Real.pi * |α|) ^ r - 1 := by
    have := one_le_pow₀ h1le (n := r); linarith
  have hmul : (2 : ℝ) ^ r * ((1 + Real.pi * |α|) ^ r - 1) ≤
      (2 : ℝ) ^ B * ((1 + Real.pi * |α|) ^ B - 1) :=
    mul_le_mul h2 h3 hnn (by positivity)
  linarith

private lemma abs_cos_sub_nat_mul_pi (x : ℝ) (m : ℕ) :
    |Real.cos (x - (m : ℝ) * Real.pi)| = |Real.cos x| := by
  induction m with
  | zero => simp
  | succ m ihm =>
    rw [Nat.cast_succ, show x - ((m : ℝ) + 1) * Real.pi = (x - (m : ℝ) * Real.pi) - Real.pi by ring,
      Real.cos_sub_pi, abs_neg, ihm]

private lemma block_prod_split (L B h : ℕ) (α : ℝ) :
    (∏ j ∈ Finset.range (L + B),
      |Real.cos (Real.pi * (α - (2 : ℝ) ^ j * (h : ℝ) / (2 : ℝ) ^ (L + B)))|) =
    (∏ j ∈ Finset.range L,
      |Real.cos (Real.pi * (α - (2 : ℝ) ^ j * ((h % 2 ^ L : ℕ) : ℝ) / (2 : ℝ) ^ L))|) *
    (∏ j ∈ Finset.range B,
      |Real.cos (Real.pi * (α - (2 : ℝ) ^ j * (((h / 2 ^ L : ℕ) : ℝ) + ((h % 2 ^ L : ℕ) : ℝ) / (2 : ℝ) ^ L) / (2 : ℝ) ^ B))|) := by
  have hLB : L + B = B + L := Nat.add_comm L B
  rw [hLB, Finset.prod_range_add, mul_comm]
  set r : ℕ := h / 2 ^ L
  set m : ℕ := h % 2 ^ L
  have hh_eq : (h : ℝ) = (m : ℝ) + (2 : ℝ) ^ L * (r : ℝ) := by
    have hcast : 2 ^ L * r + m = h := Nat.div_add_mod h (2 ^ L)
    have hR : ((2 ^ L * r + m : ℕ) : ℝ) = (h : ℝ) := by exact_mod_cast hcast
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hR
    linarith
  have h2Bne : (2 : ℝ) ^ B ≠ 0 := by positivity
  have h2Lne : (2 : ℝ) ^ L ≠ 0 := by positivity
  have hdivL : (h : ℝ) / (2 : ℝ) ^ L = (r : ℝ) + (m : ℝ) / (2 : ℝ) ^ L := by
    rw [hh_eq, add_div, mul_div_cancel_left₀ _ h2Lne, add_comm]
  have hpart1 : ∏ k ∈ Finset.range L,
      |Real.cos (Real.pi * (α - (2 : ℝ) ^ (B + k) * (h : ℝ) / (2 : ℝ) ^ (B + L)))| =
      ∏ k ∈ Finset.range L,
      |Real.cos (Real.pi * (α - (2 : ℝ) ^ k * (m : ℝ) / (2 : ℝ) ^ L))| := by
    refine Finset.prod_congr rfl fun k _ => ?_
    have hfrac : (2 : ℝ) ^ (B + k) * (h : ℝ) / (2 : ℝ) ^ (B + L) =
        (2 : ℝ) ^ k * (r : ℝ) + (2 : ℝ) ^ k * (m : ℝ) / (2 : ℝ) ^ L := by
      rw [pow_add, pow_add, mul_assoc, mul_div_mul_left _ _ h2Bne, mul_div_assoc, hdivL, mul_add, mul_div_assoc]
    have hcast_kr : ((2 ^ k * r : ℕ) : ℝ) = (2 : ℝ) ^ k * (r : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    have harg : Real.pi * (α - (2 : ℝ) ^ (B + k) * (h : ℝ) / (2 : ℝ) ^ (B + L)) =
        Real.pi * (α - (2 : ℝ) ^ k * (m : ℝ) / (2 : ℝ) ^ L) -
          ((2 ^ k * r : ℕ) : ℝ) * Real.pi := by
      rw [hfrac, hcast_kr]; linarith
    rw [harg, abs_cos_sub_nat_mul_pi]
  have hpart2 : ∏ j ∈ Finset.range B,
      |Real.cos (Real.pi * (α - (2 : ℝ) ^ j * (h : ℝ) / (2 : ℝ) ^ (B + L)))| =
      ∏ j ∈ Finset.range B,
      |Real.cos (Real.pi * (α - (2 : ℝ) ^ j * ((r : ℝ) + (m : ℝ) / (2 : ℝ) ^ L) / (2 : ℝ) ^ B))| := by
    refine Finset.prod_congr rfl fun j _ => ?_
    have hfrac : (2 : ℝ) ^ j * (h : ℝ) / (2 : ℝ) ^ (B + L) =
        (2 : ℝ) ^ j * ((r : ℝ) + (m : ℝ) / (2 : ℝ) ^ L) / (2 : ℝ) ^ B := by
      rw [pow_add, mul_comm ((2 : ℝ) ^ B), ← div_div, mul_div_assoc, hdivL]
    rw [hfrac]
  rw [hpart1, hpart2]

lemma FL_add_le (L : ℕ) {B : ℕ} (hB : 1 ≤ B) (α : ℝ) :
    FL (L + B) α ≤ MB B α * FL L α := by
  unfold FL
  have hbij : ∑ h ∈ Finset.range (2 ^ (L + B)),
      ∏ j ∈ Finset.range (L + B),
        |Real.cos (Real.pi * (α - (2 : ℝ) ^ j * (h : ℝ) / (2 : ℝ) ^ (L + B)))| =
      ∑ h_lo ∈ Finset.range (2 ^ L), ∑ r ∈ Finset.range (2 ^ B),
        (∏ j ∈ Finset.range L,
          |Real.cos (Real.pi * (α - (2 : ℝ) ^ j * (h_lo : ℝ) / (2 : ℝ) ^ L))|) *
        (∏ j ∈ Finset.range B,
          |Real.cos (Real.pi * (α - (2 : ℝ) ^ j * ((r : ℝ) + (h_lo : ℝ) / (2 : ℝ) ^ L) / (2 : ℝ) ^ B))|) := by
    rw [← Finset.sum_product']
    refine Finset.sum_bij (fun h _ => (h % 2 ^ L, h / 2 ^ L)) ?_ ?_ ?_ ?_
    · intro h hh
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
      have hlt : h < 2 ^ (L + B) := Finset.mem_range.mp hh
      refine ⟨Nat.mod_lt h (pow_pos (by norm_num) L), ?_⟩
      rw [Nat.div_lt_iff_lt_mul (pow_pos (by norm_num) L)]
      simpa [pow_add, mul_comm] using hlt
    · intro h₁ _ h₂ _ heq
      have hmod : h₁ % 2 ^ L = h₂ % 2 ^ L := congrArg Prod.fst heq
      have hdiv : h₁ / 2 ^ L = h₂ / 2 ^ L := congrArg Prod.snd heq
      have h1 := Nat.div_add_mod h₁ (2 ^ L)
      have h2 := Nat.div_add_mod h₂ (2 ^ L)
      rw [hmod, hdiv] at h1; linarith
    · intro p hp
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
      refine ⟨p.1 + 2 ^ L * p.2, ?_, ?_⟩
      · rw [Finset.mem_range, pow_add]
        have h1 : p.1 + 2 ^ L * p.2 < 2 ^ L + 2 ^ L * p.2 := by omega
        have h2 : 2 ^ L + 2 ^ L * p.2 = 2 ^ L * (p.2 + 1) := by ring
        have h3 : p.2 + 1 ≤ 2 ^ B := hp.2
        calc p.1 + 2 ^ L * p.2 < 2 ^ L * (p.2 + 1) := by omega
          _ ≤ 2 ^ L * 2 ^ B := Nat.mul_le_mul_left _ h3
      · ext
        · simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp.1]
        · dsimp only
          rw [Nat.add_mul_div_left _ _ (pow_pos (by norm_num : 0 < 2) L), Nat.div_eq_of_lt hp.1, zero_add]
    · intro h _; exact block_prod_split L B h α
  rw [hbij, Finset.mul_sum]
  refine Finset.sum_le_sum fun h_lo hh_lo => ?_
  rw [← Finset.mul_sum, mul_comm]
  have hprod_nn : 0 ≤ ∏ j ∈ Finset.range L,
      |Real.cos (Real.pi * (α - (2 : ℝ) ^ j * (h_lo : ℝ) / (2 : ℝ) ^ L))| :=
    Finset.prod_nonneg (fun _ _ => abs_nonneg _)
  have hβ0 : 0 ≤ (h_lo : ℝ) / (2 : ℝ) ^ L := by positivity
  have hβ1 : (h_lo : ℝ) / (2 : ℝ) ^ L < 1 := by
    rw [div_lt_one (by positivity)]
    exact_mod_cast Finset.mem_range.mp hh_lo
  exact mul_le_mul_of_nonneg_right (S_B_le hB α hβ0 hβ1) hprod_nn

theorem lem_e2_wiener_block {L B : ℕ} (hL : 1 ≤ L) (hB : 1 ≤ B) (α : ℝ) :
    FL L α ≤ MB B α ^ ((L + B - 1) / B) := by
  have hMB_ge1 : 1 ≤ MB B α := by
    unfold MB
    have h1 : (1 : ℝ) ≤ (1 + Real.pi * |α|) ^ B :=
      one_le_pow₀ (by linarith [mul_nonneg Real.pi_pos.le (abs_nonneg α)])
    have hB1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) B]
  induction L using Nat.strongRecOn with
  | ind L ih =>
    by_cases hLB : L ≤ B
    · have hceil : (L + B - 1) / B = 1 := by
        rw [Nat.div_eq_sub_div (by omega : 0 < B) (by omega : B ≤ L + B - 1),
          Nat.div_eq_of_lt (by omega : L + B - 1 - B < B)]
      rw [hceil, pow_one]
      have hFL_eq : FL L α = SB L α 0 := by unfold FL SB; simp
      rw [hFL_eq]
      exact le_trans (S_B_le hL α le_rfl zero_lt_one) (MB_mono hLB α)
    · push Not at hLB
      have hsub : L = (L - B) + B := by omega
      have hL' : 1 ≤ L - B := by omega
      have hlt : L - B < L := by omega
      have hceil_step : (L + B - 1) / B = ((L - B) + B - 1) / B + 1 := by
        have : L + B - 1 = ((L - B) + B - 1) + B := by omega
        rw [this, Nat.add_div_right _ (by omega : 0 < B)]
      rw [hceil_step, pow_succ']
      calc FL L α = FL ((L - B) + B) α := by rw [← hsub]
        _ ≤ MB B α * FL (L - B) α := FL_add_le (L - B) hB α
        _ ≤ MB B α * MB B α ^ (((L - B) + B - 1) / B) :=
            mul_le_mul_of_nonneg_left (ih (L - B) hlt hL') (by linarith)

theorem lem_e2_wiener_block_small_alpha {L B : ℕ} {ε α : ℝ}
    (hL : 1 ≤ L) (hB : 1 ≤ B) (hε : 0 < ε)
    (hB_eps : ((B : ℝ) + 3) ^ (1 / (B : ℝ)) ≤ (2 : ℝ) ^ ε)
    (hα : |α| ≤ (2 * Real.pi * (B : ℝ) * (2 : ℝ) ^ B)⁻¹) :
    FL L α ≤ ((B : ℝ) + 3) * (2 : ℝ) ^ (ε * (L : ℝ)) := by
  have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have hpiBα : Real.pi * (B : ℝ) * |α| ≤ 1 / (2 * (2 : ℝ) ^ B) := by
    have h1 := mul_le_mul_of_nonneg_left hα (by positivity : 0 ≤ Real.pi * (B : ℝ))
    have h2 : Real.pi * (B : ℝ) * (2 * Real.pi * (B : ℝ) * (2 : ℝ) ^ B)⁻¹ = 1 / (2 * (2 : ℝ) ^ B) := by
      field_simp [Real.pi_ne_zero, hB_pos.ne', show (2 : ℝ) ^ B ≠ 0 by positivity]
    linarith
  have h2B_ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ B := by
    calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
      _ ≤ (2 : ℝ) ^ B := pow_le_pow_right₀ (by norm_num) hB
  have ht_le : Real.pi * (B : ℝ) * |α| ≤ 1 / 4 := by
    have : 1 / (2 * (2 : ℝ) ^ B) ≤ 1 / 4 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    linarith
  have hexp_le : (1 + Real.pi * |α|) ^ B ≤ Real.exp (Real.pi * (B : ℝ) * |α|) := by
    have heq : (Real.exp (Real.pi * |α|)) ^ B = Real.exp (Real.pi * (B : ℝ) * |α|) := by
      rw [← Real.exp_natCast_mul]; congr 1; ring
    rw [← heq]
    exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (Real.pi * |α|)]) B
  have hexp_sub : Real.exp (Real.pi * (B : ℝ) * |α|) - 1 ≤ 2 * (Real.pi * (B : ℝ) * |α|) := by
    set t := Real.pi * (B : ℝ) * |α|
    have ht0 : 0 ≤ t := by positivity
    have h1 := Real.exp_bound (x := t) (n := 2) (by rw [abs_of_nonneg ht0]; linarith) (by norm_num)
    rw [abs_le] at h1
    have h2 := h1.2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h2
    norm_num at h2
    nlinarith
  have hMB_le : MB B α ≤ (B : ℝ) + 3 := by
    unfold MB
    have hmul : (2 : ℝ) ^ B * ((1 + Real.pi * |α|) ^ B - 1) ≤ 1 := by
      have h2mul : 2 * (1 / (2 * (2 : ℝ) ^ B)) = 1 / (2 : ℝ) ^ B := by ring
      have hle : (1 + Real.pi * |α|) ^ B - 1 ≤ 1 / (2 : ℝ) ^ B := by linarith
      have h1 := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ B)
      have h2 : (2 : ℝ) ^ B * (1 / (2 : ℝ) ^ B) = 1 := by
        field_simp [show (2 : ℝ) ^ B ≠ 0 by positivity]
      linarith
    linarith
  have hMB_nn : 0 ≤ MB B α := by
    unfold MB
    have : (1 : ℝ) ≤ (1 + Real.pi * |α|) ^ B :=
      one_le_pow₀ (by linarith [mul_nonneg Real.pi_pos.le (abs_nonneg α)])
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) B]
  have hmain := lem_e2_wiener_block hL hB α
  have hceil_le : (((L + B - 1) / B : ℕ) : ℝ) ≤ (L : ℝ) / (B : ℝ) + 1 := by
    have hnat : (L + B - 1) / B * B ≤ L + B - 1 := Nat.div_mul_le_self _ _
    have hR : (((L + B - 1) / B : ℕ) : ℝ) * (B : ℝ) ≤ (L : ℝ) + (B : ℝ) := by
      have h1 : ((L + B - 1) / B * B : ℕ) ≤ L + B := by omega
      exact_mod_cast h1
    have hdiv : (((L + B - 1) / B : ℕ) : ℝ) ≤ ((L : ℝ) + (B : ℝ)) / (B : ℝ) :=
      (le_div_iff₀ hB_pos).mpr hR
    have hadd : ((L : ℝ) + (B : ℝ)) / (B : ℝ) = (L : ℝ) / (B : ℝ) + 1 := by
      field_simp [hB_pos.ne']
    linarith
  calc FL L α ≤ MB B α ^ ((L + B - 1) / B) := hmain
    _ ≤ ((B : ℝ) + 3) ^ ((L + B - 1) / B) := pow_le_pow_left₀ hMB_nn hMB_le _
    _ = ((B : ℝ) + 3) ^ (((L + B - 1) / B : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
    _ ≤ ((B : ℝ) + 3) ^ ((L : ℝ) / (B : ℝ) + 1) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) hceil_le
    _ = ((B : ℝ) + 3) ^ ((L : ℝ) / (B : ℝ)) * ((B : ℝ) + 3) := by
        rw [Real.rpow_add (by positivity), Real.rpow_one]
    _ = (((B : ℝ) + 3) ^ (1 / (B : ℝ))) ^ (L : ℝ) * ((B : ℝ) + 3) := by
        rw [← Real.rpow_mul (by positivity)]
        congr 2; ring
    _ ≤ ((2 : ℝ) ^ ε) ^ (L : ℝ) * ((B : ℝ) + 3) := by
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (by positivity) hB_eps (Nat.cast_nonneg L)) (by positivity)
    _ = ((B : ℝ) + 3) * (2 : ℝ) ^ (ε * (L : ℝ)) := by
        rw [← Real.rpow_mul (by norm_num), mul_comm]

#print axioms S_B_zero_le
#print axioms S_B_le
#print axioms lem_e2_wiener_block
#print axioms lem_e2_wiener_block_small_alpha

end DigitSums.D4WienerBlock
