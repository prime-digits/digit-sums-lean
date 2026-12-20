import DigitSums.H4P.SpecD5.AppM
import DigitSums.H4P.SpecD5.Joint

/-!
# H4P.SpecD5.WindowSup — `lem:appJ-sup` (Paper 4 v8, App. L, l.1467–1474)

`|ĝ_L(s)| ≤ (ρ_b^*)^{⌊L/2⌋}` for every `L ≥ 0` and integer `s`, where `ĝ_L` is the normalised
DFT of `g_L = e(γ s_b(·))` on `ℤ/b^Lℤ` (`H4P.SpecD5.ghat`). Proved here without `sorry`.
-/

open Finset

namespace H4P.SpecD5.WindowSup

open H4P.SpecHL H4P.SpecD5

/-- `G_L(x) = b^{-L} ∑_{w<b^L} e(γ s_b(w) - x w)`; `ĝ_L(s) = G_L(s/b^L)`. -/
noncomputable def Gfun (b : ℕ) (γ : ℝ) (L : ℕ) (x : ℝ) : ℂ :=
  (1 / ((b : ℂ) ^ L)) * ∑ w ∈ range (b ^ L), e (γ * (sb b w : ℝ) - x * w)

lemma e_add' (x y : ℝ) : e (x + y) = e x * e y := by
  unfold e; rw [← Complex.exp_add]; congr 1; push_cast; ring

lemma sb_add_mul (b : ℕ) (hb : 2 ≤ b) (d w : ℕ) (hd : d < b) :
    sb b ((d + b * w : ℕ) : ℤ) = d + sb b (w : ℤ) := by
  unfold sb
  simp only [Int.toNat_natCast]
  rcases Nat.eq_zero_or_pos d with rfl | hd0
  · rcases Nat.eq_zero_or_pos w with rfl | hw0
    · simp
    · rw [Nat.digits_add b (by omega) 0 w hd (Or.inr (by omega))]; simp
  · rw [Nat.digits_add b (by omega) d w hd (Or.inl (by omega))]; simp

lemma sum_range_pow_succ (b L : ℕ) (hb : 0 < b) (f : ℕ → ℂ) :
    ∑ n ∈ range (b ^ (L + 1)), f n = ∑ d ∈ range b, ∑ w ∈ range (b ^ L), f (d + b * w) := by
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_nbij' (fun p => p.1 + b * p.2) (fun n => (n % b, n / b)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    simp only [mem_product, mem_range] at hp ⊢
    rw [pow_succ]
    nlinarith [hp.1, hp.2]
  · intro n hn
    simp only [mem_product, mem_range] at hn ⊢
    refine ⟨Nat.mod_lt _ hb, ?_⟩
    rw [Nat.div_lt_iff_lt_mul hb]; rw [pow_succ] at hn; exact hn
  · intro p hp
    simp only [mem_product, mem_range] at hp
    ext
    · simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp.1]
    · simp only
      rw [Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt hp.1, zero_add]
  · intro n _
    simp only [Nat.mod_add_div]
  · intro p _; rfl

theorem Gfun_succ (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (L : ℕ) (x : ℝ) :
    Gfun b γ (L + 1) x = phiB b (γ - x) * Gfun b γ L ((b : ℝ) * x) := by
  unfold Gfun phiB
  rw [sum_range_pow_succ b L (by omega)]
  have hb0 : (b : ℂ) ≠ 0 := by exact_mod_cast (show b ≠ 0 by omega)
  have key : ∀ d ∈ range b, ∀ w ∈ range (b ^ L),
      e (γ * (sb b ((d + b * w : ℕ) : ℤ) : ℝ) - x * ((d + b * w : ℕ) : ℝ)) =
        e ((d : ℝ) * (γ - x)) * e (γ * (sb b (w : ℤ) : ℝ) - (b * x) * w) := by
    intro d hd w _
    rw [sb_add_mul b hb d w (mem_range.1 hd), ← e_add']
    congr 1; push_cast; ring
  rw [Finset.sum_congr rfl (fun d hd => Finset.sum_congr rfl (fun w hw => key d hd w hw))]
  rw [← Finset.sum_mul_sum, pow_succ]
  ring

/-- `G_L(x) = ∏_{i<L} φ_b(γ - b^i x)` (the digit product `ĉ_L(x)` of `def:Hpw`). -/
theorem Gfun_eq_prod (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (L : ℕ) (x : ℝ) :
    Gfun b γ L x = ∏ i ∈ range L, phiB b (γ - (b : ℝ) ^ i * x) := by
  induction L generalizing x with
  | zero => simp [Gfun, e, sb]
  | succ L ih =>
    have h : ∀ i : ℕ, phiB b (γ - (b : ℝ) ^ i * ((b : ℝ) * x)) =
        phiB b (γ - (b : ℝ) ^ (i + 1) * x) := fun i =>
      congrArg (phiB b) (by rw [pow_succ]; ring)
    rw [Gfun_succ b hb, ih, Finset.prod_range_succ', mul_comm]
    simp only [h, pow_zero, one_mul]

/-! ### One digit factor -/

lemma cos_pi_mul_le (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1 / 2) :
    Real.cos (Real.pi * t) ≤ 1 - 4 * t ^ 2 := by
  have hpi := Real.pi_pos
  have hconc := (strictConcaveOn_sin_Icc).concaveOn
  have hx : Real.pi / 4 ∈ Set.Icc 0 Real.pi := ⟨by positivity, by linarith⟩
  have hy : (0 : ℝ) ∈ Set.Icc 0 Real.pi := ⟨le_rfl, hpi.le⟩
  have hs := hconc.2 hx hy (show (0 : ℝ) ≤ 2 * t by linarith) (show (0 : ℝ) ≤ 1 - 2 * t by linarith)
    (by ring)
  simp only [smul_eq_mul, Real.sin_zero, mul_zero, add_zero, Real.sin_pi_div_four] at hs
  have harg : 2 * t * (Real.pi / 4) = Real.pi * t / 2 := by ring
  rw [harg] at hs
  have hsq : (2 * t * (√2 / 2)) ^ 2 = 2 * t ^ 2 := by
    have : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith [this]
  have hnn : 0 ≤ 2 * t * (√2 / 2) := by positivity
  have hsin2 : 2 * t ^ 2 ≤ Real.sin (Real.pi * t / 2) ^ 2 := by
    rw [← hsq]; nlinarith [hs, hnn]
  have hc : Real.cos (Real.pi * t) = 1 - 2 * Real.sin (Real.pi * t / 2) ^ 2 := by
    have h1 := Real.cos_sq_add_sin_sq (Real.pi * t / 2)
    have h2 := Real.cos_two_mul (Real.pi * t / 2)
    rw [show 2 * (Real.pi * t / 2) = Real.pi * t by ring] at h2
    linarith
  rw [hc]; linarith

lemma e_int_add (n : ℤ) (x : ℝ) : e ((n : ℝ) + x) = e x := by
  rw [e_add']
  have : e (n : ℝ) = 1 := by
    unfold e
    rw [show (2 * (Real.pi : ℂ) * Complex.I * ((n : ℝ) : ℂ)) = (n : ℂ) * (2 * Real.pi * Complex.I) by
      push_cast; ring]
    exact Complex.exp_int_mul_two_pi_mul_I n
  rw [this, one_mul]

lemma one_add_e (θ : ℝ) :
    (1 : ℂ) + e θ = Complex.exp (((Real.pi * θ : ℝ) : ℂ) * Complex.I) *
      (2 * Complex.cos ((Real.pi * θ : ℝ) : ℂ)) := by
  unfold e
  rw [Complex.cos, mul_div_cancel₀ _ (two_ne_zero), mul_add, ← Complex.exp_add, ← Complex.exp_add]
  have h0 : Complex.exp (((Real.pi * θ : ℝ) : ℂ) * Complex.I + -((Real.pi * θ : ℝ) : ℂ) * Complex.I)
      = 1 := by
    rw [← Complex.exp_zero]; congr 1; ring
  rw [h0, add_comm]
  congr 1
  push_cast
  ring_nf

lemma norm_one_add_e (θ : ℝ) : ‖(1 : ℂ) + e θ‖ = 2 * |Real.cos (Real.pi * θ)| := by
  rw [one_add_e, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul,
    show Complex.cos ((Real.pi * θ : ℝ) : ℂ) = ((Real.cos (Real.pi * θ) : ℝ) : ℂ) from
      (Complex.ofReal_cos _).symm, Complex.norm_real, Real.norm_eq_abs]
  norm_num

lemma norm_one_add_e_le (θ : ℝ) : ‖(1 : ℂ) + e θ‖ ≤ 2 - 8 * distZ θ ^ 2 := by
  have hs := abs_sub_round θ
  set s := θ - round θ with hsdef
  have hθ : θ = ((round θ : ℤ) : ℝ) + s := by rw [hsdef]; ring
  have he : e θ = e s := by rw [hθ, e_int_add]
  rw [he, norm_one_add_e]
  have hdist : distZ θ = |s| := rfl
  have habs : |Real.cos (Real.pi * s)| = Real.cos (Real.pi * |s|) := by
    rw [← Real.cos_abs (Real.pi * s), abs_mul, abs_of_pos Real.pi_pos]
    apply abs_of_nonneg
    apply Real.cos_nonneg_of_mem_Icc
    constructor
    · have := abs_nonneg s; nlinarith [Real.pi_pos]
    · have := Real.pi_pos; nlinarith
  rw [habs, hdist]
  have := cos_pi_mul_le |s| (abs_nonneg s) hs
  nlinarith

lemma norm_phiB_le (b : ℕ) (hb : 2 ≤ b) (θ : ℝ) : ‖phiB b θ‖ ≤ 1 - 8 * distZ θ ^ 2 / b := by
  obtain ⟨c, rfl⟩ : ∃ c, b = c + 2 := ⟨b - 2, by omega⟩
  unfold phiB
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  have hb0 : (0 : ℝ) < ((c + 2 : ℕ) : ℝ) := by positivity
  have hsum : ‖∑ a ∈ range c, e (((a + 1 + 1 : ℕ) : ℝ) * θ) + e (((0 + 1 : ℕ) : ℝ) * θ) +
      e (((0 : ℕ) : ℝ) * θ)‖ ≤ c + (2 - 8 * distZ θ ^ 2) := by
    have h1 : ‖∑ a ∈ range c, e (((a + 1 + 1 : ℕ) : ℝ) * θ)‖ ≤ c := by
      refine (norm_sum_le _ _).trans ?_
      have : ∀ a ∈ range c, ‖e (((a + 1 + 1 : ℕ) : ℝ) * θ)‖ = 1 := fun a _ => by
        unfold e; rw [show (2 * (Real.pi : ℂ) * Complex.I * (((((a + 1 + 1 : ℕ) : ℝ)) * θ : ℝ) : ℂ))
          = (((2 * Real.pi * (((a + 1 + 1 : ℕ) : ℝ) * θ)) : ℝ) : ℂ) * Complex.I by push_cast; ring]
        exact Complex.norm_exp_ofReal_mul_I _
      rw [Finset.sum_congr rfl this]; simp
    have h2 : e (((0 + 1 : ℕ) : ℝ) * θ) + e (((0 : ℕ) : ℝ) * θ) = 1 + e θ := by
      simp [e]; ring
    rw [add_assoc, h2]
    exact (norm_add_le _ _).trans (by linarith [norm_one_add_e_le θ])
  rw [norm_mul]
  have hinv : ‖(1 : ℂ) / ((c + 2 : ℕ) : ℂ)‖ = 1 / ((c + 2 : ℕ) : ℝ) := by
    rw [norm_div, norm_one, Complex.norm_natCast]
  rw [hinv]
  calc 1 / ((c + 2 : ℕ) : ℝ) * ‖_‖ ≤ 1 / ((c + 2 : ℕ) : ℝ) * (c + (2 - 8 * distZ θ ^ 2)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 1 - 8 * distZ θ ^ 2 / ((c + 2 : ℕ) : ℝ) := by
        field_simp; push_cast; ring

/-! ### `‖·‖` and the pairing step -/

lemma distZ_nonneg (x : ℝ) : 0 ≤ distZ x := abs_nonneg _

lemma distZ_le_half (x : ℝ) : distZ x ≤ 1 / 2 := abs_sub_round x

lemma distZ_sub_le (x y : ℝ) : distZ (x - y) ≤ distZ x + distZ y := by
  unfold distZ
  calc |x - y - round (x - y)| ≤ |x - y - ((round x - round y : ℤ) : ℝ)| := round_le _ _
    _ = |(x - round x) - (y - round y)| := by push_cast; ring_nf
    _ ≤ |x - round x| + |y - round y| := abs_sub _ _

lemma distZ_nat_mul_le (k : ℕ) (x : ℝ) : distZ ((k : ℝ) * x) ≤ k * distZ x := by
  unfold distZ
  calc |(k : ℝ) * x - round ((k : ℝ) * x)| ≤ |(k : ℝ) * x - ((k * round x : ℤ) : ℝ)| := round_le _ _
    _ = k * |x - round x| := by
        push_cast
        rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]

/-- `ρ_b^* ≥ 0` (indeed `≥ 8/9`). -/
lemma rhoStar_nonneg (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) : 0 ≤ rhoStar b γ := by
  unfold rhoStar
  have hd := distZ_le_half (((b : ℝ) - 1) * γ)
  have hd0 := distZ_nonneg (((b : ℝ) - 1) * γ)
  have hbr : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hden : 0 < (b : ℝ) * ((b : ℝ) + 1) ^ 2 := by positivity
  rw [sub_nonneg, div_le_one hden]
  nlinarith

/-- Pairing: two consecutive digit factors contribute at most `ρ_b^*`. -/
lemma pair_le (b : ℕ) (hb : 2 ≤ b) (γ θ : ℝ) :
    ‖phiB b θ‖ * ‖phiB b ((b : ℝ) * θ - ((b : ℝ) - 1) * γ)‖ ≤ rhoStar b γ := by
  set θ' := (b : ℝ) * θ - ((b : ℝ) - 1) * γ with hθ'
  have hbr : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hb0 : (0 : ℝ) < b := by linarith
  set D := distZ (((b : ℝ) - 1) * γ)
  have hkey : D ≤ (b : ℝ) * distZ θ + distZ θ' := by
    have : ((b : ℝ) - 1) * γ = (b : ℝ) * θ - θ' := by rw [hθ']; ring
    calc D = distZ ((b : ℝ) * θ - θ') := by rw [← this]
      _ ≤ distZ ((b : ℝ) * θ) + distZ θ' := distZ_sub_le _ _
      _ ≤ (b : ℝ) * distZ θ + distZ θ' := by linarith [distZ_nat_mul_le b θ]
  have h1 := norm_phiB_le b hb θ
  have h2 := norm_phiB_le b hb θ'
  have n1 := norm_nonneg (phiB b θ)
  have n2 := norm_nonneg (phiB b θ')
  have d1 := distZ_nonneg θ
  have d2 := distZ_nonneg θ'
  have hD0 : 0 ≤ D := distZ_nonneg _
  have hmax : D / ((b : ℝ) + 1) ≤ max (distZ θ) (distZ θ') := by
    rw [div_le_iff₀ (by linarith)]
    rcases le_total (distZ θ) (distZ θ') with h | h
    · rw [max_eq_right h]; nlinarith
    · rw [max_eq_left h]; nlinarith
  have hq : 8 * D ^ 2 / ((b : ℝ) * ((b : ℝ) + 1) ^ 2) ≤ 8 * (max (distZ θ) (distZ θ')) ^ 2 / b := by
    have hm0 : 0 ≤ D / ((b : ℝ) + 1) := by positivity
    have hsq : (D / ((b : ℝ) + 1)) ^ 2 ≤ (max (distZ θ) (distZ θ')) ^ 2 := by
      nlinarith [hmax, hm0]
    have : 8 * D ^ 2 / ((b : ℝ) * ((b : ℝ) + 1) ^ 2) = 8 * (D / ((b : ℝ) + 1)) ^ 2 / b := by
      field_simp
    rw [this]
    exact div_le_div_of_nonneg_right (by linarith) hb0.le
  have hle1 : ‖phiB b θ‖ ≤ 1 := by
    have : 0 ≤ 8 * distZ θ ^ 2 / b := by positivity
    linarith
  have hle2 : ‖phiB b θ'‖ ≤ 1 := by
    have : 0 ≤ 8 * distZ θ' ^ 2 / b := by positivity
    linarith
  have hprod : ‖phiB b θ‖ * ‖phiB b θ'‖ ≤ 1 - 8 * (max (distZ θ) (distZ θ')) ^ 2 / b := by
    rcases le_total (distZ θ) (distZ θ') with h | h
    · rw [max_eq_right h]
      calc ‖phiB b θ‖ * ‖phiB b θ'‖ ≤ 1 * ‖phiB b θ'‖ := mul_le_mul_of_nonneg_right hle1 n2
        _ ≤ _ := by linarith
    · rw [max_eq_left h]
      calc ‖phiB b θ‖ * ‖phiB b θ'‖ ≤ ‖phiB b θ‖ * 1 := mul_le_mul_of_nonneg_left hle2 n1
        _ ≤ _ := by linarith
  unfold rhoStar
  linarith

/-- `∏_{i<L} |φ_b(γ - b^i x)| ≤ (ρ_b^*)^{⌊L/2⌋}`. -/
lemma prod_le (b : ℕ) (hb : 2 ≤ b) (γ x : ℝ) (L : ℕ) :
    ∏ i ∈ range L, ‖phiB b (γ - (b : ℝ) ^ i * x)‖ ≤ rhoStar b γ ^ (L / 2) := by
  have hρ := rhoStar_nonneg b hb γ
  have hle1 : ∀ i, ‖phiB b (γ - (b : ℝ) ^ i * x)‖ ≤ 1 := fun i => by
    have := norm_phiB_le b hb (γ - (b : ℝ) ^ i * x)
    have : 0 ≤ 8 * distZ (γ - (b : ℝ) ^ i * x) ^ 2 / b := by positivity
    linarith
  induction L using Nat.strong_induction_on with
  | _ L ih =>
    match L with
    | 0 => simp
    | 1 =>
      simp only [Finset.prod_range_one, Nat.reduceDiv, pow_zero]
      exact hle1 0
    | L + 2 =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ, mul_assoc,
        show (L + 2) / 2 = L / 2 + 1 by omega, pow_succ]
      have hpair : ‖phiB b (γ - (b : ℝ) ^ L * x)‖ * ‖phiB b (γ - (b : ℝ) ^ (L + 1) * x)‖ ≤
          rhoStar b γ := by
        have h := pair_le b hb γ (γ - (b : ℝ) ^ L * x)
        have : (b : ℝ) * (γ - (b : ℝ) ^ L * x) - ((b : ℝ) - 1) * γ = γ - (b : ℝ) ^ (L + 1) * x := by
          rw [pow_succ]; ring
        rwa [this] at h
      exact mul_le_mul (ih L (by omega)) hpair (by positivity) (pow_nonneg hρ _)

/-- **`lem:appJ-sup`** (first inequality): `|ĝ_L(s)| ≤ (ρ_b^*)^{⌊L/2⌋}` for all `L` and `s ∈ ℤ`. -/
theorem appJ_sup (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (L : ℕ) (s : ℤ) :
    ‖ghat b γ L s‖ ≤ rhoStar b γ ^ (L / 2) := by
  have hG : ghat b γ L s = Gfun b γ L ((s : ℝ) / (b : ℝ) ^ L) := by
    unfold ghat Gfun
    congr 1
    refine Finset.sum_congr rfl (fun r hr => ?_)
    rw [Nat.mod_eq_of_lt (mem_range.1 hr), ← e_add']
    congr 1; ring
  rw [hG, Gfun_eq_prod b hb, norm_prod]
  exact prod_le b hb γ _ L

/-- `ρ_b^* ≥ 8/9` (`eq:appJ-sigma-range`). -/
lemma rhoStar_ge (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) : 8 / 9 ≤ rhoStar b γ := by
  unfold rhoStar
  have hd := distZ_le_half (((b : ℝ) - 1) * γ)
  have hd0 := distZ_nonneg (((b : ℝ) - 1) * γ)
  have hbr : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hden : (18 : ℝ) ≤ (b : ℝ) * ((b : ℝ) + 1) ^ 2 := by nlinarith
  have hnum : 8 * distZ (((b : ℝ) - 1) * γ) ^ 2 ≤ 2 := by nlinarith
  have : 8 * distZ (((b : ℝ) - 1) * γ) ^ 2 / ((b : ℝ) * ((b : ℝ) + 1) ^ 2) ≤ 1 / 9 := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  linarith

lemma rhoStar_le_one (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) : rhoStar b γ ≤ 1 := by
  unfold rhoStar
  have hbr : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have : 0 ≤ 8 * distZ (((b : ℝ) - 1) * γ) ^ 2 / ((b : ℝ) * ((b : ℝ) + 1) ^ 2) := by positivity
  linarith

/-- `n^{-σ^*/2} = (ρ_b^*)^{L/2}` for `n = b^L` (real powers). -/
lemma npow_sigma (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (L : ℕ) :
    ((b : ℝ) ^ L) ^ (-(sigmaStar b γ) / 2) = rhoStar b γ ^ ((L : ℝ) / 2) := by
  have hr : 0 < rhoStar b γ := by linarith [rhoStar_ge b hb γ]
  have hbr : (1 : ℝ) < b := by exact_mod_cast (show 1 < b by omega)
  have hlb : 0 < Real.log b := Real.log_pos hbr
  rw [Real.rpow_def_of_pos (by positivity), Real.rpow_def_of_pos hr]
  congr 1
  unfold sigmaStar
  rw [Real.log_pow, Real.logb, one_div, Real.log_inv]
  field_simp

/-- **`lem:appJ-sup`**, all three inequalities: `|ĝ_L(s)| ≤ (ρ^*)^{⌊L/2⌋} ≤ (ρ^*)^{-1/2} n^{-σ^*/2}`
and `|ĝ_L(s)|² ≤ (9/8) n^{-σ^*}`, `n = b^L`, `L ≥ 1` (also true for `L = 0`). -/
theorem appJ_sup_full (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (L : ℕ) (s : ℤ) :
    ‖ghat b γ L s‖ ≤ rhoStar b γ ^ (L / 2) ∧
    rhoStar b γ ^ (L / 2) ≤ rhoStar b γ ^ (-(1 / 2 : ℝ)) * ((b : ℝ) ^ L) ^ (-(sigmaStar b γ) / 2) ∧
    ‖ghat b γ L s‖ ^ 2 ≤ 9 / 8 * ((b : ℝ) ^ L) ^ (-(sigmaStar b γ)) := by
  have hr8 := rhoStar_ge b hb γ
  have hr : 0 < rhoStar b γ := by linarith
  have hr1 := rhoStar_le_one b hb γ
  have h1 := appJ_sup b hb γ L s
  have h2 : rhoStar b γ ^ (L / 2) ≤
      rhoStar b γ ^ (-(1 / 2 : ℝ)) * ((b : ℝ) ^ L) ^ (-(sigmaStar b γ) / 2) := by
    rw [npow_sigma b hb γ L, ← Real.rpow_add hr, ← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_ge hr hr1
    have : ((L : ℝ) - 1) / 2 ≤ ((L / 2 : ℕ) : ℝ) := by
      have h := Nat.lt_succ_iff.mp (show L < 2 * (L / 2) + 2 by omega)
      have : (L : ℝ) ≤ 2 * ((L / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega : L ≤ 2 * (L / 2) + 1)
      linarith
    linarith
  refine ⟨h1, h2, ?_⟩
  have hn0 : (0 : ℝ) < (b : ℝ) ^ L := by positivity
  have hsq : ‖ghat b γ L s‖ ^ 2 ≤
      (rhoStar b γ ^ (-(1 / 2 : ℝ)) * ((b : ℝ) ^ L) ^ (-(sigmaStar b γ) / 2)) ^ 2 := by
    have := norm_nonneg (ghat b γ L s)
    exact pow_le_pow_left₀ this (h1.trans h2) 2
  have hid : (rhoStar b γ ^ (-(1 / 2 : ℝ)) * ((b : ℝ) ^ L) ^ (-(sigmaStar b γ) / 2)) ^ 2 =
      (rhoStar b γ)⁻¹ * ((b : ℝ) ^ L) ^ (-(sigmaStar b γ)) := by
    rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul hr.le, ← Real.rpow_natCast,
      ← Real.rpow_mul hn0.le]
    rw [show -(1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = -1 by norm_num,
      show -(sigmaStar b γ) / 2 * ((2 : ℕ) : ℝ) = -(sigmaStar b γ) by push_cast; ring,
      Real.rpow_neg_one]
  rw [hid] at hsq
  have hinv : (rhoStar b γ)⁻¹ ≤ 9 / 8 := by
    rw [inv_le_comm₀ hr (by norm_num)]; linarith
  have hpos : 0 ≤ ((b : ℝ) ^ L) ^ (-(sigmaStar b γ)) := Real.rpow_nonneg hn0.le _
  nlinarith

end H4P.SpecD5.WindowSup
