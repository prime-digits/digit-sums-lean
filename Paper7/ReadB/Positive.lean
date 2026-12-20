/-
  ReadB/Positive.lean — paper §6, lem:positive, as an abstract statement about a real sequence.

  Indices: `b = γk < a = (1-δ)k ≤ k`, `z_l = log(k/l)`, `z_* = z_a`, `Z₀ = z_b = log(1/γ)`.
  Hypotheses: `0 < g_l ≤ log 2` is not assumed beyond `g_l ≤ log 2` and `g_a ≥ 1/2`;
  the tail inequality (eq:tail) for `b < l ≤ a` and all integers `B ≥ 1`;
  the two conditions (eq:klarge) in the form used: `(3 + 8 M (1+Z₀)^32 / z_*) / b < 1/2` and
  `1/b ≤ z_*/2`.  Conclusion: `g_b ≥ K exp(-M (1+Z₀)^32)`, with `M = (log(2K)+6)/z_*^24`.
-/
import Mathlib

open Finset Real

namespace ReadB

/-- `1/j ≤ log(j/(j-1)) ≤ 1/(j-1)` for `j ≥ 2`. -/
theorem log_succ_bounds {j : ℕ} (hj : 2 ≤ j) :
    1 / (j : ℝ) ≤ Real.log (j / (j - 1 : ℝ)) ∧ Real.log (j / (j - 1 : ℝ)) ≤ 1 / (j - 1 : ℝ) := by
  have hj1 : (1 : ℝ) < j := by exact_mod_cast hj
  have hpos : (0 : ℝ) < j - 1 := by linarith
  have hx : 0 < (j : ℝ) / (j - 1) := by positivity
  constructor
  · have := Real.one_sub_inv_le_log_of_pos hx
    rw [inv_div] at this
    have e : 1 - (j - 1 : ℝ) / j = 1 / j := by field_simp; ring
    linarith
  · have := Real.log_le_sub_one_of_pos hx
    have e : (j : ℝ) / (j - 1) - 1 = 1 / (j - 1) := by field_simp; ring
    linarith

/-- Telescoping over `Ioc l a`. -/
theorem sum_Ioc_telescope (f : ℕ → ℝ) (l : ℕ) :
    ∀ a, l ≤ a → ∑ j ∈ Ioc l a, (f j - f (j - 1)) = f a - f l := by
  intro a hla
  induction a, hla using Nat.le_induction with
  | base => simp
  | succ a hla ih =>
    rw [Finset.sum_Ioc_succ_top hla, ih]
    simp

theorem Ioc_pred_left {l a : ℕ} (hl : 1 ≤ l) (hla : l ≤ a) :
    Ioc (l - 1) a = insert l (Ioc l a) := by
  ext j; simp only [mem_Ioc, mem_insert]; omega

set_option maxHeartbeats 4000000 in
/-- **lem:positive** (abstract form).  `z l = log k - log l` is the paper's `z_l = log(k/l)`;
`a = (1-δ)k`, `b = γk`; `zs = z a = z_*`, `Z₀ = z b = log(1/γ)`; `M = (log(2K)+6)/z_*^24`.
`htail` is (eq:tail); `hk1`, `hk2` are the two conditions (eq:klarge) in the form used. -/
theorem positive_of_tail {k a b : ℕ} (hb1 : 1 ≤ b) (hba : b < a) (hak : a ≤ k)
    (z : ℕ → ℝ) (hz : ∀ l, 1 ≤ l → z l = Real.log k - Real.log l)
    {K : ℝ} (hK : Real.exp 1 ≤ K) (g : ℕ → ℝ)
    (hgK : ∀ l, b ≤ l → l ≤ a → g l * Real.exp 1 ≤ K) (hga : 1 / 2 ≤ g a)
    (htail : ∀ l, b < l → l ≤ a → ∀ B : ℕ, 1 ≤ B →
      (l : ℝ) * (g l - g (l - 1)) ≤ 2 * B * g l + K * Real.exp (-(z l * B / 4)))
    (hk1 : (3 + 8 * ((Real.log (2 * K) + 6) / z a ^ 24 * (1 + z b) ^ 32) / z a) / b < 1 / 2)
    (hk2 : 1 / (b : ℝ) ≤ z a / 2) :
    K * Real.exp (-((Real.log (2 * K) + 6) / z a ^ 24 * (1 + z b) ^ 32)) ≤ g b := by
  set zs := z a with hzs
  set Z0 := z b with hZ0
  set M := (Real.log (2 * K) + 6) / zs ^ 24 with hM
  set Y := M * (1 + Z0) ^ 32 with hY
  have hbr : (1 : ℝ) ≤ b := by exact_mod_cast hb1
  have hKpos : 0 < K := lt_of_lt_of_le (Real.exp_pos 1) hK
  have he2 : (2 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
  have hlog2K : 0 ≤ Real.log (2 * K) := Real.log_nonneg (by linarith)
  have hzs_pos : 0 < zs := by
    have : 0 < 1 / (b : ℝ) := by positivity
    linarith
  have hzmono : ∀ l l', 1 ≤ l → l ≤ l' → z l' ≤ z l := by
    intro l l' hl hll'
    rw [hz l hl, hz l' (le_trans hl hll')]
    have : Real.log l ≤ Real.log l' :=
      Real.log_le_log (by exact_mod_cast hl) (by exact_mod_cast hll')
    linarith
  have hzge : ∀ l, b ≤ l → l ≤ a → zs ≤ z l := fun l hl hla => hzmono l a (by omega) hla
  have hzle : ∀ l, b ≤ l → l ≤ a → z l ≤ Z0 := fun l hl _ => hzmono b l hb1 hl
  have hzsZ0 : zs ≤ Z0 := hzmono b a hb1 hba.le
  have hZ0pos : 0 < Z0 := lt_of_lt_of_le hzs_pos hzsZ0
  have hMnn : 0 ≤ M := by positivity
  -- partial sums
  set S1 : ℕ → ℝ := fun l => ∑ j ∈ Ioc l a, 1 / (j : ℝ) with hS1
  set S2 : ℕ → ℝ := fun l => ∑ j ∈ Ioc l a, 1 / ((j : ℝ) * z j) with hS2
  have hS1nn : ∀ l, 0 ≤ S1 l := fun l => sum_nonneg fun j _ => by positivity
  have hS2nn : ∀ l, b ≤ l → 0 ≤ S2 l := fun l hl => sum_nonneg fun j hj => by
    have hj := mem_Ioc.1 hj
    have h1 := hzge j (by omega) hj.2
    have h2 : (0 : ℝ) ≤ j := by positivity
    apply div_nonneg zero_le_one
    exact mul_nonneg h2 (by linarith)
  have hcastsub : ∀ j : ℕ, 1 ≤ j → ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := fun j hj => by
    rw [Nat.cast_sub hj]; simp
  have hS1le : ∀ l, b ≤ l → l ≤ a → S1 l ≤ Z0 := by
    intro l hl hla
    have hterm : ∀ j ∈ Ioc l a,
        1 / (j : ℝ) ≤ Real.log (j : ℝ) - Real.log ((j - 1 : ℕ) : ℝ) := by
      intro j hj
      have hj := mem_Ioc.1 hj
      have h2 : 2 ≤ j := by omega
      have hb := (log_succ_bounds h2).1
      have hj1 : (1 : ℝ) < j := by exact_mod_cast (show 1 < j by omega)
      rw [hcastsub j (by omega), ← Real.log_div (by positivity) (by linarith)]
      exact hb
    have htel := sum_Ioc_telescope (fun j : ℕ => Real.log (j : ℝ)) l a hla
    calc S1 l ≤ ∑ j ∈ Ioc l a, (Real.log (j : ℝ) - Real.log ((j - 1 : ℕ) : ℝ)) :=
          sum_le_sum hterm
      _ = Real.log a - Real.log l := htel
      _ ≤ Z0 := by
          rw [hZ0, hz b hb1]
          have h1 : Real.log a ≤ Real.log k :=
            Real.log_le_log (by exact_mod_cast (show 0 < a by omega)) (by exact_mod_cast hak)
          have h2 : Real.log b ≤ Real.log l :=
            Real.log_le_log (by positivity) (by exact_mod_cast hl)
          linarith
  have hS2le : ∀ l, b ≤ l → l ≤ a → S2 l ≤ 3 / 2 * (Real.log Z0 - Real.log zs) := by
    intro l hl hla
    have hterm : ∀ j ∈ Ioc l a,
        1 / ((j : ℝ) * z j) ≤ 3 / 2 * (Real.log (z (j - 1)) - Real.log (z j)) := by
      intro j hj
      have hj := mem_Ioc.1 hj
      have h2 : 2 ≤ j := by omega
      have hzj := hzge j (by omega) hj.2
      have hzj1 := hzge (j - 1) (by omega) (by omega)
      have hzjpos : 0 < z j := lt_of_lt_of_le hzs_pos hzj
      have hzj1pos : 0 < z (j - 1) := lt_of_lt_of_le hzs_pos hzj1
      have hjr : (1 : ℝ) < j := by exact_mod_cast (show 1 < j by omega)
      have hd : z (j - 1) - z j = Real.log ((j : ℝ) / (j - 1)) := by
        rw [hz (j - 1) (by omega), hz j (by omega), hcastsub j (by omega),
          Real.log_div (by positivity) (by linarith)]
        ring
      obtain ⟨hlo, hhi⟩ := log_succ_bounds h2
      rw [← hd] at hlo hhi
      have hbj : (b : ℝ) ≤ (j : ℝ) - 1 := by
        have : b ≤ j - 1 := by omega
        rw [← hcastsub j (by omega)]; exact_mod_cast this
      have hhi' : z (j - 1) - z j ≤ zs / 2 := by
        have : 1 / ((j : ℝ) - 1) ≤ 1 / (b : ℝ) :=
          one_div_le_one_div_of_le (by positivity) hbj
        linarith
      have h32 : z (j - 1) ≤ 3 / 2 * z j := by linarith
      have hlogq : (z (j - 1) - z j) / z (j - 1) ≤ Real.log (z (j - 1)) - Real.log (z j) := by
        have := Real.one_sub_inv_le_log_of_pos (div_pos hzj1pos hzjpos)
        rw [inv_div, Real.log_div hzj1pos.ne' hzjpos.ne'] at this
        have e : 1 - z j / z (j - 1) = (z (j - 1) - z j) / z (j - 1) := by field_simp
        linarith
      have hd0 : 0 ≤ z (j - 1) - z j := le_trans (by positivity) hlo
      have A1 : 1 / ((j : ℝ) * z j) ≤ (z (j - 1) - z j) / z j := by
        rw [show 1 / ((j : ℝ) * z j) = (1 / (j : ℝ)) / z j by field_simp]
        exact div_le_div_of_nonneg_right hlo hzjpos.le
      have A2 : (z (j - 1) - z j) / z j ≤ 3 / 2 * ((z (j - 1) - z j) / z (j - 1)) := by
        rw [mul_div_assoc', div_le_div_iff₀ hzjpos hzj1pos]
        nlinarith
      linarith
    have htel := sum_Ioc_telescope (fun j : ℕ => -Real.log (z j)) l a hla
    have hl1 := hzle l hl hla
    have hlpos : 0 < z l := lt_of_lt_of_le hzs_pos (hzge l hl hla)
    have hlogl : Real.log (z l) ≤ Real.log Z0 := Real.log_le_log hlpos hl1
    calc S2 l ≤ ∑ j ∈ Ioc l a, 3 / 2 * (Real.log (z (j - 1)) - Real.log (z j)) :=
          sum_le_sum hterm
      _ = 3 / 2 * ∑ j ∈ Ioc l a, (-Real.log (z j) - -Real.log (z (j - 1))) := by
          rw [mul_sum]; apply sum_congr rfl; intro j _; ring
      _ = 3 / 2 * (-Real.log (z a) - -Real.log (z l)) := by rw [htel]
      _ ≤ 3 / 2 * (Real.log Z0 - Real.log zs) := by rw [← hzs]; linarith
  -- the bound Y
  have hYbound : ∀ l, b ≤ l → l ≤ a →
      (Real.log (2 * K) + 6 * S1 l) * Real.exp (16 * S2 l) ≤ Y := by
    intro l hl hla
    have h1 : Real.log (2 * K) + 6 * S1 l ≤ (Real.log (2 * K) + 6) * (1 + Z0) := by
      have := hS1le l hl hla; nlinarith
    have h2 : Real.exp (16 * S2 l) ≤ (Z0 / zs) ^ 24 := by
      have hs := hS2le l hl hla
      calc Real.exp (16 * S2 l) ≤ Real.exp (((24 : ℕ) : ℝ) * Real.log (Z0 / zs)) := by
            apply Real.exp_le_exp.2
            rw [Real.log_div hZ0pos.ne' hzs_pos.ne']
            push_cast; linarith
        _ = (Z0 / zs) ^ 24 := by rw [Real.exp_nat_mul, Real.exp_log (div_pos hZ0pos hzs_pos)]
    have h3 : (Z0 / zs) ^ 24 ≤ (1 + Z0) ^ 24 / zs ^ 24 := by
      rw [div_pow]
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact pow_le_pow_left₀ hZ0pos.le (by linarith) 24
    have hP0 : 0 ≤ Real.log (2 * K) + 6 * S1 l := by have := hS1nn l; linarith
    calc (Real.log (2 * K) + 6 * S1 l) * Real.exp (16 * S2 l)
        ≤ ((Real.log (2 * K) + 6) * (1 + Z0)) * ((1 + Z0) ^ 24 / zs ^ 24) :=
          mul_le_mul h1 (h2.trans h3) (Real.exp_pos _).le (by positivity)
      _ = M * (1 + Z0) ^ 25 := by rw [hM]; ring
      _ ≤ M * (1 + Z0) ^ 32 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by norm_num)) hMnn
  -- downward induction
  have key : ∀ m, m ≤ a - b → 0 < g (a - m) ∧
      Real.log (K / g (a - m)) ≤ (Real.log (2 * K) + 6 * S1 (a - m)) * Real.exp (16 * S2 (a - m)) := by
    intro m
    induction m with
    | zero =>
      intro _
      simp only [Nat.sub_zero]
      have hS1a : S1 a = 0 := by simp [hS1]
      have hS2a : S2 a = 0 := by simp [hS2]
      refine ⟨by linarith, ?_⟩
      rw [hS1a, hS2a, mul_zero, add_zero, mul_zero, Real.exp_zero, mul_one]
      apply Real.log_le_log (by positivity)
      rw [div_le_iff₀ (by linarith)]; nlinarith
    | succ m ih =>
      intro hm
      obtain ⟨hgpos, hy⟩ := ih (by omega)
      have hl1 : a - (m + 1) = a - m - 1 := by omega
      rw [hl1]
      set l := a - m with hl
      have hbl : b < l := by omega
      have hla : l ≤ a := by omega
      set y := Real.log (K / g l) with hydef
      have hglog' := hgK l hbl.le hla
      have hlog2 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
      have hy1 : 1 ≤ y := by
        rw [hydef, ← Real.log_exp 1]
        apply Real.log_le_log (Real.exp_pos 1)
        rw [le_div_iff₀ hgpos]; nlinarith
      have hyY : y ≤ Y := hy.trans (hYbound l hbl.le hla)
      have hzl0 : zs ≤ z l := hzge l hbl.le hla
      have hzlpos : 0 < z l := lt_of_lt_of_le hzs_pos hzl0
      have hlpos : (0 : ℝ) < l := by exact_mod_cast (show 0 < l by omega)
      have hlb : (b : ℝ) < l := by exact_mod_cast hbl
      set x := (3 + 8 * y / z l) / l with hx
      have hx0 : 0 ≤ x := by positivity
      have hx12 : x < 1 / 2 := by
        calc x ≤ (3 + 8 * Y / zs) / b := by
              rw [hx]
              apply div_le_div₀ (by positivity) _ (by positivity) hlb.le
              have : y / z l ≤ Y / zs := div_le_div₀ (by positivity) hyY hzs_pos hzl0
              have e1 : 8 * y / z l = 8 * (y / z l) := by ring
              have e2 : 8 * Y / zs = 8 * (Y / zs) := by ring
              rw [e1, e2]; linarith
          _ < 1 / 2 := hk1
      -- choice of B
      set B := ⌈4 * y / z l⌉₊ with hB
      have hpos4 : 0 < 4 * y / z l := by positivity
      have hB1 : 1 ≤ B := Nat.one_le_iff_ne_zero.2 (by
        rw [hB]; intro h; rw [Nat.ceil_eq_zero] at h; linarith)
      have hBlt : (B : ℝ) < 4 * y / z l + 1 := Nat.ceil_lt_add_one hpos4.le
      have hBge : 4 * y / z l ≤ B := Nat.le_ceil _
      have hexpB : K * Real.exp (-(z l * B / 4)) ≤ g l := by
        have h4 : y ≤ z l * B / 4 := by
          rw [div_le_iff₀ hzlpos] at hBge; linarith
        calc K * Real.exp (-(z l * B / 4)) ≤ K * Real.exp (-y) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) hKpos.le
          _ = g l := by
              rw [hydef, Real.exp_neg, Real.exp_log (by positivity)]; field_simp
      have ht := htail l hbl hla B hB1
      have hstep : g l * (1 - x) ≤ g (l - 1) := by
        have h2B : 2 * (B : ℝ) * g l ≤ (8 * y / z l + 2) * g l :=
          mul_le_mul_of_nonneg_right (by
            have e : 8 * y / z l = 2 * (4 * y / z l) := by ring
            rw [e]; linarith) hgpos.le
        have h1 : (l : ℝ) * (g l - g (l - 1)) ≤ (3 + 8 * y / z l) * g l :=
          calc (l : ℝ) * (g l - g (l - 1)) ≤ 2 * B * g l + K * Real.exp (-(z l * B / 4)) := ht
            _ ≤ (8 * y / z l + 2) * g l + g l := add_le_add h2B hexpB
            _ = (3 + 8 * y / z l) * g l := by ring
        have h2 : g l - g (l - 1) ≤ (3 + 8 * y / z l) * g l / l := by
          rw [le_div_iff₀ hlpos]; linarith
        have e : g l * (1 - x) = g l - (3 + 8 * y / z l) * g l / l := by rw [hx]; field_simp
        linarith
      have hgx : 0 < g l * (1 - x) := mul_pos hgpos (by linarith)
      have hg1pos : 0 < g (l - 1) := lt_of_lt_of_le hgx hstep
      refine ⟨hg1pos, ?_⟩
      have hy' : Real.log (K / g (l - 1)) ≤ y + 2 * x := by
        have h1 : Real.log (K / g (l - 1)) ≤ Real.log (K / (g l * (1 - x))) :=
          Real.log_le_log (by positivity)
            (div_le_div_of_nonneg_left hKpos.le hgx hstep)
        have h2 : Real.log (K / (g l * (1 - x))) = y - Real.log (1 - x) := by
          rw [hydef, ← div_div, Real.log_div (by positivity) (by linarith)]
        have h3 : -Real.log (1 - x) ≤ 2 * x := by
          have := Real.one_sub_inv_le_log_of_pos (show 0 < 1 - x by linarith)
          have hx1 : (1 : ℝ) - x ≠ 0 := (show (0 : ℝ) < 1 - x by linarith).ne'
          have e : 1 - (1 - x)⁻¹ = -(x / (1 - x)) := by field_simp; ring
          rw [e] at this
          have : x / (1 - x) ≤ 2 * x := by rw [div_le_iff₀ (by linarith)]; nlinarith
          linarith
        linarith
      have hlm1 : 1 ≤ l := by omega
      have hS1step : S1 (l - 1) = S1 l + 1 / l := by
        simp only [hS1]; rw [Ioc_pred_left hlm1 hla, sum_insert (by simp)]; ring
      have hS2step : S2 (l - 1) = S2 l + 1 / (l * z l) := by
        simp only [hS2]; rw [Ioc_pred_left hlm1 hla, sum_insert (by simp)]; ring
      rw [hS1step, hS2step]
      have hP0 : 0 ≤ Real.log (2 * K) + 6 * S1 l := by have := hS1nn l; linarith
      have hE1 : 1 ≤ Real.exp (16 * S2 l) := Real.one_le_exp (by
        have := hS2nn l hbl.le; linarith)
      have hv : 0 ≤ 1 / ((l : ℝ) * z l) := by positivity
      have hev : 1 + 16 * (1 / ((l : ℝ) * z l)) ≤ Real.exp (16 * (1 / ((l : ℝ) * z l))) := by
        have := Real.add_one_le_exp (16 * (1 / ((l : ℝ) * z l))); linarith
      have hEv : 1 ≤ Real.exp (16 * S2 l) * Real.exp (16 * (1 / ((l : ℝ) * z l))) := by
        have := Real.one_le_exp (show 0 ≤ 16 * (1 / ((l : ℝ) * z l)) by positivity)
        nlinarith
      calc Real.log (K / g (l - 1)) ≤ y + 2 * x := hy'
        _ = y * (1 + 16 * (1 / ((l : ℝ) * z l))) + 6 / l := by rw [hx]; field_simp; ring
        _ ≤ (Real.log (2 * K) + 6 * S1 l) * Real.exp (16 * S2 l)
              * (1 + 16 * (1 / ((l : ℝ) * z l))) + 6 / l := by
            have : 0 ≤ 1 + 16 * (1 / ((l : ℝ) * z l)) := by positivity
            nlinarith
        _ ≤ (Real.log (2 * K) + 6 * S1 l) * Real.exp (16 * S2 l)
              * Real.exp (16 * (1 / ((l : ℝ) * z l)))
            + 6 / l * (Real.exp (16 * S2 l) * Real.exp (16 * (1 / ((l : ℝ) * z l)))) := by
            have h6 : (0 : ℝ) ≤ 6 / l := by positivity
            have hPE : 0 ≤ (Real.log (2 * K) + 6 * S1 l) * Real.exp (16 * S2 l) := by positivity
            nlinarith
        _ = (Real.log (2 * K) + 6 * (S1 l + 1 / l)) * Real.exp (16 * (S2 l + 1 / (l * z l))) := by
            rw [mul_add 16 (S2 l), Real.exp_add]; ring
  obtain ⟨hgb, hyb⟩ := key (a - b) le_rfl
  rw [show a - (a - b) = b by omega] at hgb hyb
  have hyY := hyb.trans (hYbound b le_rfl hba.le)
  have h1 : K / g b ≤ Real.exp Y := by
    rw [← Real.log_le_iff_le_exp (by positivity)]; exact hyY
  rw [div_le_iff₀ hgb] at h1
  calc K * Real.exp (-Y) ≤ Real.exp Y * g b * Real.exp (-Y) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = g b := by
        rw [mul_comm (Real.exp Y), mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
          mul_one]

end ReadB
