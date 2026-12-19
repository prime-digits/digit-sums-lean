import Mathlib
import DigitSums.H1.B7LargeBaseWire

/-!
# Low-height residual for `cor:large-base-full`(a): unconditional proof

Proves `B7LargeBaseWire.Hyp_LowHeight_SumOfDigits θ σ₀` for every `0 < θ ≤ 1/2` and
`σ₀ < 1/2`, with no hypotheses, following Paper 1 v4.3, proof of `cor:large-base-full`(a):
the low-height `L²` mass of the digit-sum DFT is `≪ (b^L)^{-κ}` (bottom digits by exact
Parseval, top digits by a mesh-and-Lipschitz transfer, middle digits by
`μ₂(b, α) < 1`), and Cauchy–Schwarz with the CRT `L²` dispersion bound converts this
into a power saving.

Zero `sorry`, zero `axiom`, zero `native_decide`.
-/

namespace B7LowHeight

open Real Complex Finset
open SpecB7LargeBase B7WireCore B7FourierSplit B7LargeBaseWire
open DigitSums.H1.Spec (heightAtLeast dnint)
open scoped Classical

set_option linter.unusedVariables false

/-! ### 1. The squared one-digit kernel `G(s) = φ_b(α - s)²` -/

/-- Squared one-digit kernel `G_{b,α}(s) = φ_b(α - s)^2`. -/
noncomputable def G (b : ℕ) (α s : ℝ) : ℝ := phi b (α - s) ^ 2

lemma G_nonneg (b : ℕ) (α s : ℝ) : 0 ≤ G b α s := sq_nonneg _

lemma phi_nonneg (b : ℕ) (t : ℝ) : 0 ≤ phi b t := norm_nonneg _

lemma G_le_one {b : ℕ} (hb : 1 ≤ b) (α s : ℝ) : G b α s ≤ 1 := by
  unfold G
  have h1 : phi b (α - s) ≤ 1 := norm_Phi_le_one b hb _
  have h0 := phi_nonneg b (α - s)
  nlinarith

lemma G_add_int (b : ℕ) (α s : ℝ) (k : ℤ) : G b α (s + k) = G b α s := by
  unfold G
  have : α - (s + k) = (α - s) + ((-k : ℤ) : ℝ) := by push_cast; ring
  rw [this, B7FourierSplit.phi_add_int]

lemma G_add_nat (b : ℕ) (α s : ℝ) (k : ℕ) : G b α (s + k) = G b α s := by
  have := G_add_int b α s (k : ℤ)
  simpa using this

/-- One-digit Parseval for `G`: `∑_{d < b} G((t + d) / b) = 1`. -/
lemma sum_G_digit {b : ℕ} (hb : 1 ≤ b) (α t : ℝ) :
    ∑ d ∈ Finset.range b, G b α ((t + (d : ℝ)) / (b : ℝ)) = 1 := by
  have hb0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hP := parseval_phi_unit hb (t - (b : ℝ) * α)
  rw [← hP]
  refine Finset.sum_congr rfl fun d _ => ?_
  unfold G
  have : α - (t + (d : ℝ)) / (b : ℝ) = -(((t - (b : ℝ) * α) + (d : ℝ)) / (b : ℝ)) := by
    field_simp; ring
  rw [this, B7LargeBaseWire.phi_neg]

/-! ### 2. Digit transfer identity -/

/-- **Transfer identity.** For any depth-indexed error `E`,
`∑_{u < b^K} ∏_{x < K} (G(u / b^{K-x}) + E(K-x)) = ∏_{x < K} (1 + b E(K-x))`. -/
theorem transfer_sum {b : ℕ} (hb : 1 ≤ b) (α : ℝ) (E : ℕ → ℝ) :
    ∀ K : ℕ, ∑ u ∈ Finset.range (b ^ K),
        ∏ x ∈ Finset.range K, (G b α ((u : ℝ) / (b : ℝ) ^ (K - x)) + E (K - x)) =
      ∏ x ∈ Finset.range K, (1 + (b : ℝ) * E (K - x)) := by
  have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  intro K
  induction K with
  | zero => simp
  | succ K ih =>
    rw [pow_succ, sum_range_mul_decomp_real (b ^ K) b]
    -- rewrite each summand
    have hterm : ∀ d ∈ Finset.range b, ∀ u ∈ Finset.range (b ^ K),
        ∏ x ∈ Finset.range (K + 1),
            (G b α (((u + b ^ K * d : ℕ) : ℝ) / (b : ℝ) ^ (K + 1 - x)) + E (K + 1 - x)) =
          (∏ x ∈ Finset.range K, (G b α ((u : ℝ) / (b : ℝ) ^ (K - x)) + E (K - x))) *
            (G b α ((((u : ℝ) / (b : ℝ) ^ K) + (d : ℝ)) / (b : ℝ)) + E (K + 1)) := by
      intro d _ u _
      have hA : ∀ x ∈ Finset.range K,
          G b α (((u + b ^ K * d : ℕ) : ℝ) / (b : ℝ) ^ (K + 1 - (x + 1))) + E (K + 1 - (x + 1)) =
            G b α ((u : ℝ) / (b : ℝ) ^ (K - x)) + E (K - x) := by
        intro x hx
        rw [Finset.mem_range] at hx
        have hKx : K + 1 - (x + 1) = K - x := by omega
        rw [hKx]
        have hsplit : (((u + b ^ K * d : ℕ) : ℝ) / (b : ℝ) ^ (K - x)) =
            (u : ℝ) / (b : ℝ) ^ (K - x) + ((b ^ x * d : ℕ) : ℝ) := by
          have hpow : (b : ℝ) ^ K = (b : ℝ) ^ (K - x) * (b : ℝ) ^ x := by
            rw [← pow_add]; congr 1; omega
          have hne : (b : ℝ) ^ (K - x) ≠ 0 := by positivity
          push_cast
          rw [hpow]; field_simp
        rw [hsplit, G_add_nat]
      have hB : (((u + b ^ K * d : ℕ) : ℝ) / (b : ℝ) ^ (K + 1 - 0)) =
          (((u : ℝ) / (b : ℝ) ^ K) + (d : ℝ)) / (b : ℝ) := by
        have hne : (b : ℝ) ^ K ≠ 0 := by positivity
        rw [Nat.sub_zero, pow_succ]
        push_cast
        field_simp
      rw [Finset.prod_range_succ', Finset.prod_congr rfl hA, hB, Nat.sub_zero]
    rw [Finset.sum_congr rfl fun d hd => Finset.sum_congr rfl (hterm d hd)]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    have hinner : ∀ u ∈ Finset.range (b ^ K),
        ∑ d ∈ Finset.range b, (G b α ((((u : ℝ) / (b : ℝ) ^ K) + (d : ℝ)) / (b : ℝ)) + E (K + 1)) =
          1 + (b : ℝ) * E (K + 1) := by
      intro u _
      rw [Finset.sum_add_distrib, sum_G_digit hb, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [Finset.sum_congr rfl fun u hu => by rw [hinner u hu], ← Finset.sum_mul, ih,
      Finset.prod_range_succ']
    have hC : ∀ x ∈ Finset.range K,
        1 + (b : ℝ) * E (K + 1 - (x + 1)) = 1 + (b : ℝ) * E (K - x) := by
      intro x hx
      have : K + 1 - (x + 1) = K - x := by omega
      rw [this]
    rw [Finset.prod_congr rfl hC, Nat.sub_zero]

/-! ### 3. Lipschitz bound for `G` -/

lemma norm_spec_e_sub_le (x y : ℝ) :
    ‖SpecB7LargeBase.e x - SpecB7LargeBase.e y‖ ≤ 2 * π * |x - y| := by
  have hxy : SpecB7LargeBase.e x = SpecB7LargeBase.e (x - y) * SpecB7LargeBase.e y := by
    rw [← spec_e_add]; ring_nf
  rw [hxy, ← sub_one_mul, norm_mul, norm_spec_e, mul_one]
  have h1 : SpecB7LargeBase.e (x - y) = Complex.exp (Complex.I * ((2 * π * (x - y) : ℝ) : ℂ)) := by
    unfold SpecB7LargeBase.e; push_cast; ring_nf
  rw [h1]
  refine (Real.norm_exp_I_mul_ofReal_sub_one_le).trans ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos Real.pi_pos]
  norm_num

lemma norm_Phi_sub_le {b : ℕ} (hb : 1 ≤ b) (t t' : ℝ) :
    ‖Phi b t - Phi b t'‖ ≤ 2 * π * (b : ℝ) * |t - t'| := by
  have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  unfold Phi
  rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul, norm_inv, Complex.norm_natCast]
  have hsum : ‖∑ z ∈ Finset.range b,
      (SpecB7LargeBase.e ((z : ℝ) * t) - SpecB7LargeBase.e ((z : ℝ) * t'))‖ ≤
      (b : ℝ) * (2 * π * (b : ℝ) * |t - t'|) := by
    refine (norm_sum_le _ _).trans ?_
    have : ∀ z ∈ Finset.range b,
        ‖SpecB7LargeBase.e ((z : ℝ) * t) - SpecB7LargeBase.e ((z : ℝ) * t')‖ ≤
          2 * π * (b : ℝ) * |t - t'| := by
      intro z hz
      rw [Finset.mem_range] at hz
      refine (norm_spec_e_sub_le _ _).trans ?_
      have hz' : (z : ℝ) ≤ (b : ℝ) := by exact_mod_cast hz.le
      rw [← mul_sub, abs_mul, Nat.abs_cast]
      have h0 := abs_nonneg (t - t')
      have hpi := Real.pi_pos
      calc 2 * π * ((z : ℝ) * |t - t'|) = (2 * π * |t - t'|) * (z : ℝ) := by ring
        _ ≤ (2 * π * |t - t'|) * (b : ℝ) := mul_le_mul_of_nonneg_left hz' (by positivity)
        _ = 2 * π * (b : ℝ) * |t - t'| := by ring
    refine (Finset.sum_le_sum this).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  calc (b : ℝ)⁻¹ * _ ≤ (b : ℝ)⁻¹ * ((b : ℝ) * (2 * π * (b : ℝ) * |t - t'|)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 2 * π * (b : ℝ) * |t - t'| := by field_simp

/-- Lipschitz bound: `G(s) ≤ G(s') + 4π b |s - s'|`. -/
lemma G_le_add_lip {b : ℕ} (hb : 1 ≤ b) (α s s' : ℝ) :
    G b α s ≤ G b α s' + 4 * π * (b : ℝ) * |s - s'| := by
  unfold G
  set p := phi b (α - s)
  set p' := phi b (α - s')
  have hp0 : 0 ≤ p := phi_nonneg _ _
  have hp'0 : 0 ≤ p' := phi_nonneg _ _
  have hp1 : p ≤ 1 := norm_Phi_le_one b hb _
  have hp'1 : p' ≤ 1 := norm_Phi_le_one b hb _
  have hdiff : |p - p'| ≤ 2 * π * (b : ℝ) * |s - s'| := by
    have h1 : |p - p'| ≤ ‖Phi b (α - s) - Phi b (α - s')‖ := abs_norm_sub_norm_le _ _
    refine h1.trans ((norm_Phi_sub_le hb _ _).trans (le_of_eq ?_))
    congr 1
    rw [show (α - s) - (α - s') = -(s - s') by ring, abs_neg]
  have hsq : p ^ 2 - p' ^ 2 = (p - p') * (p + p') := by ring
  have hle : (p - p') * (p + p') ≤ |p - p'| * 2 := by
    calc (p - p') * (p + p') ≤ |p - p'| * (p + p') :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
      _ ≤ |p - p'| * 2 := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
  nlinarith

/-! ### 4. `φ_b(t) = 1` forces `t ∈ ℤ`, and the pair bound `μ₂(b, α) < 1` -/

lemma spec_e_re (t : ℝ) : (SpecB7LargeBase.e t).re = Real.cos (2 * π * t) := by
  unfold SpecB7LargeBase.e
  rw [show (2 * (π : ℂ) * Complex.I * (t : ℂ)) = ((2 * π * t : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  rw [Complex.exp_mul_I]
  simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero, mul_one,
    ]
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.ofReal_re, Complex.ofReal_im]
  ring

lemma norm_one_add_spec_e_lt {t : ℝ} (ht : ∀ n : ℤ, t ≠ n) :
    ‖(1 : ℂ) + SpecB7LargeBase.e t‖ < 2 := by
  have hcos : Real.cos (2 * π * t) < 1 := by
    rcases lt_or_eq_of_le (Real.cos_le_one (2 * π * t)) with h | h
    · exact h
    · exfalso
      rcases (Real.cos_eq_one_iff _).mp h with ⟨n, hn⟩
      apply ht n
      have := Real.pi_pos
      nlinarith
  have hnorm1 : ‖SpecB7LargeBase.e t‖ = 1 := norm_spec_e t
  have hsq : ‖(1 : ℂ) + SpecB7LargeBase.e t‖ ^ 2 = 2 + 2 * Real.cos (2 * π * t) := by
    rw [← Complex.normSq_eq_norm_sq]
    have hre := spec_e_re t
    have hn : Complex.normSq (SpecB7LargeBase.e t) = 1 := by
      rw [Complex.normSq_eq_norm_sq, hnorm1]; norm_num
    rw [Complex.normSq_add, Complex.normSq_one, hn]
    simp [hre]
    ring
  have h0 : 0 ≤ ‖(1 : ℂ) + SpecB7LargeBase.e t‖ := norm_nonneg _
  nlinarith

lemma int_of_phi_eq_one {b : ℕ} (hb : 2 ≤ b) {t : ℝ} (h : phi b t = 1) : ∃ n : ℤ, t = n := by
  by_contra hcon
  push Not at hcon
  have hlt := norm_one_add_spec_e_lt hcon
  obtain ⟨c, rfl⟩ : ∃ c, b = c + 2 := ⟨b - 2, by omega⟩
  have hbpos : (0 : ℝ) < ((c + 2 : ℕ) : ℝ) := by positivity
  unfold phi Phi at h
  rw [norm_mul, norm_inv, Complex.norm_natCast] at h
  have hsum : ‖∑ z ∈ Finset.range (c + 2), SpecB7LargeBase.e ((z : ℝ) * t)‖ < ((c + 2 : ℕ) : ℝ) := by
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    have hrest : ‖∑ z ∈ Finset.range c, SpecB7LargeBase.e (((z + 1 + 1 : ℕ) : ℝ) * t)‖ ≤ (c : ℝ) := by
      refine (norm_sum_le _ _).trans ?_
      simp [norm_spec_e]
    have h01 : SpecB7LargeBase.e (((0 + 1 : ℕ) : ℝ) * t) + SpecB7LargeBase.e (((0 : ℕ) : ℝ) * t) =
        1 + SpecB7LargeBase.e t := by
      have : SpecB7LargeBase.e (((0 : ℕ) : ℝ) * t) = 1 := by
        simp [SpecB7LargeBase.e]
      rw [this]; simp; ring
    calc ‖∑ z ∈ Finset.range c, SpecB7LargeBase.e (((z + 1 + 1 : ℕ) : ℝ) * t) +
          SpecB7LargeBase.e (((0 + 1 : ℕ) : ℝ) * t) + SpecB7LargeBase.e (((0 : ℕ) : ℝ) * t)‖
        = ‖∑ z ∈ Finset.range c, SpecB7LargeBase.e (((z + 1 + 1 : ℕ) : ℝ) * t) +
            (1 + SpecB7LargeBase.e t)‖ := by rw [add_assoc, h01]
      _ ≤ ‖∑ z ∈ Finset.range c, SpecB7LargeBase.e (((z + 1 + 1 : ℕ) : ℝ) * t)‖ +
            ‖(1 : ℂ) + SpecB7LargeBase.e t‖ := norm_add_le _ _
      _ < (c : ℝ) + 2 := by linarith
      _ = ((c + 2 : ℕ) : ℝ) := by push_cast; ring
  have : ((c + 2 : ℕ) : ℝ)⁻¹ * ‖∑ z ∈ Finset.range (c + 2), SpecB7LargeBase.e ((z : ℝ) * t)‖ < 1 := by
    calc _ < ((c + 2 : ℕ) : ℝ)⁻¹ * ((c + 2 : ℕ) : ℝ) :=
          mul_lt_mul_of_pos_left hsum (by positivity)
      _ = 1 := inv_mul_cancel₀ (ne_of_gt hbpos)
  push_cast at h this
  linarith

lemma continuous_Phi (b : ℕ) : Continuous (Phi b) := by
  unfold Phi SpecB7LargeBase.e
  fun_prop

lemma continuous_G (b : ℕ) (α : ℝ) : Continuous (G b α) := by
  unfold G phi
  exact ((continuous_Phi b).comp (continuous_const.sub continuous_id)).norm.pow 2

/-- **Pair bound** `μ₂(b, α)² < 1`: there is `ν ∈ [1/2, 1)` with `G(s) G(b s) ≤ ν` for all `s`,
whenever `(b - 1) α ∉ ℤ`. -/
theorem exists_pair_bound {b : ℕ} (hb : 2 ≤ b) {α : ℝ} (hα : ∀ n : ℤ, ((b : ℝ) - 1) * α ≠ n) :
    ∃ ν : ℝ, 1 / 2 ≤ ν ∧ ν < 1 ∧ ∀ s : ℝ, G b α s * G b α ((b : ℝ) * s) ≤ ν := by
  set F : ℝ → ℝ := fun s => G b α s * G b α ((b : ℝ) * s)
  have hFc : Continuous F :=
    (continuous_G b α).mul ((continuous_G b α).comp (continuous_const.mul continuous_id))
  obtain ⟨s0, hs0, hmax⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_isMaxOn
    ⟨0, by norm_num⟩ hFc.continuousOn
  have hper : ∀ s : ℝ, F s = F (Int.fract s) := by
    intro s
    have hs : s = Int.fract s + (⌊s⌋ : ℤ) := by rw [Int.fract_add_floor]
    dsimp only [F]
    conv_lhs => rw [hs]
    rw [G_add_int]
    have : (b : ℝ) * (Int.fract s + ((⌊s⌋ : ℤ) : ℝ)) =
        (b : ℝ) * Int.fract s + (((b : ℤ) * ⌊s⌋ : ℤ) : ℝ) := by push_cast; ring
    rw [this, G_add_int]
  have hb1 : 1 ≤ b := by omega
  have hF1 : F s0 < 1 := by
    have hG0 := G_nonneg b α s0
    have hG1 := G_le_one hb1 α s0
    have hH0 := G_nonneg b α ((b : ℝ) * s0)
    have hH1 := G_le_one hb1 α ((b : ℝ) * s0)
    by_contra hcon
    push Not at hcon
    have hFle : F s0 ≤ 1 := by dsimp only [F]; nlinarith
    have hFeq : G b α s0 * G b α ((b : ℝ) * s0) = 1 := le_antisymm hFle hcon
    have hGeq : G b α s0 = 1 := by nlinarith
    have hHeq : G b α ((b : ℝ) * s0) = 1 := by nlinarith
    have hphi1 : phi b (α - s0) = 1 := by
      unfold G at hGeq
      have := phi_nonneg b (α - s0)
      nlinarith
    have hphi2 : phi b (α - (b : ℝ) * s0) = 1 := by
      unfold G at hHeq
      have := phi_nonneg b (α - (b : ℝ) * s0)
      nlinarith
    obtain ⟨n1, hn1⟩ := int_of_phi_eq_one hb hphi1
    obtain ⟨n2, hn2⟩ := int_of_phi_eq_one hb hphi2
    apply hα ((b : ℤ) * n1 - n2)
    push_cast
    rw [← hn1, ← hn2]
    ring
  refine ⟨max (F s0) (1 / 2), le_max_right _ _, max_lt hF1 (by norm_num), fun s => ?_⟩
  have hfr : Int.fract s ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩
  calc G b α s * G b α ((b : ℝ) * s) = F s := rfl
    _ = F (Int.fract s) := hper s
    _ ≤ F s0 := hmax hfr
    _ ≤ max (F s0) (1 / 2) := le_max_left _ _

/-- Products along a sequence with `0 ≤ f ≤ 1` and `f x f (x+1) ≤ ν` decay like `ν^{M/2}`. -/
theorem prod_le_pow_half {ν : ℝ} (hν : 0 ≤ ν) (f : ℕ → ℝ) (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ 1)
    (hpair : ∀ x, f x * f (x + 1) ≤ ν) :
    ∀ M : ℕ, ∏ x ∈ Finset.range M, f x ≤ ν ^ (M / 2) := by
  intro M
  induction M using Nat.strong_induction_on with
  | _ M ih =>
    match M with
    | 0 => simp
    | 1 => simpa using h1 0
    | M + 2 =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ, mul_assoc]
      have hP0 : 0 ≤ ∏ x ∈ Finset.range M, f x := Finset.prod_nonneg fun x _ => h0 x
      have hih := ih M (by omega)
      have hdiv : (M + 2) / 2 = M / 2 + 1 := by omega
      rw [hdiv, pow_succ]
      exact mul_le_mul hih (hpair M) (mul_nonneg (h0 M) (h0 (M + 1))) (pow_nonneg hν _)

/-! ### 5. Factorisation of `|F̂(h)|²` into top, middle and bottom digit blocks -/

/-- Squared DFT coefficient of `e(α s_b(n))` on `[0, b^L)`. -/
noncomputable def W (b : ℕ) (α : ℝ) (L h : ℕ) : ℝ :=
  ‖dft (b ^ L) (fun m => SpecB7LargeBase.e (α * (digitSum b m : ℝ))) h‖ ^ 2

/-- Depth-`i` Lipschitz error for the top block. -/
noncomputable def E (b : ℕ) (i : ℕ) : ℝ := 4 * π * (b : ℝ) / (b : ℝ) ^ i

/-- Top-block majorant. -/
noncomputable def Top (b : ℕ) (α : ℝ) (K u : ℕ) : ℝ :=
  ∏ x ∈ Finset.range K, (G b α ((u : ℝ) / (b : ℝ) ^ (K - x)) + E b (K - x))

/-- Bottom-block weight. -/
noncomputable def Bot (b : ℕ) (α : ℝ) (m v : ℕ) : ℝ :=
  ∏ x ∈ Finset.range m, G b α ((v : ℝ) / (b : ℝ) ^ (m - x))

lemma W_eq_prod {b : ℕ} (hb : 2 ≤ b) (α : ℝ) (L h : ℕ) :
    W b α L h = ∏ j ∈ Finset.range L, G b α ((h : ℝ) / (b : ℝ) ^ (L - j)) := by
  unfold W G
  rw [digitSum_dft_prod b hb L α h, norm_prod, ← Finset.prod_pow]
  rfl

lemma E_nonneg (b i : ℕ) : 0 ≤ E b i := by unfold E; positivity

lemma Top_nonneg (b : ℕ) (α : ℝ) (K u : ℕ) : 0 ≤ Top b α K u :=
  Finset.prod_nonneg fun x _ => add_nonneg (G_nonneg _ _ _) (E_nonneg _ _)

lemma Bot_nonneg (b : ℕ) (α : ℝ) (m v : ℕ) : 0 ≤ Bot b α m v :=
  Finset.prod_nonneg fun x _ => G_nonneg _ _ _

lemma sum_Top {b : ℕ} (hb : 1 ≤ b) (α : ℝ) (K : ℕ) :
    ∑ u ∈ Finset.range (b ^ K), Top b α K u =
      ∏ x ∈ Finset.range K, (1 + (b : ℝ) * E b (K - x)) :=
  transfer_sum hb α (E b) K

lemma sum_Bot {b : ℕ} (hb : 1 ≤ b) (α : ℝ) (m : ℕ) :
    ∑ v ∈ Finset.range (b ^ m), Bot b α m v = 1 := by
  have h := transfer_sum hb α (fun _ => 0) m
  simp only [add_zero, mul_zero, Finset.prod_const_one] at h
  exact h

/-- Total mass: `∑_{h < b^L} W(h) = 1`. -/
lemma sum_W {b : ℕ} (hb : 2 ≤ b) (α : ℝ) (L : ℕ) :
    ∑ h ∈ Finset.range (b ^ L), W b α L h = 1 := by
  rw [Finset.sum_congr rfl fun h _ => W_eq_prod hb α L h]
  exact sum_Bot (by omega) α L

lemma pow_split {b : ℝ} {n x : ℕ} (hx : x ≤ n) : b ^ n = b ^ (n - x) * b ^ x := by
  rw [← pow_add, Nat.sub_add_cancel hx]

/-- **Block factorisation.** With `L = K + M + m`, `W(h) ≤ Top(⌊h / b^{L-K}⌋) ν^{⌊M/2⌋} Bot(h mod b^m)`. -/
theorem W_le_blocks {b : ℕ} (hb : 2 ≤ b) (α : ℝ) {ν : ℝ} (hν0 : 0 ≤ ν)
    (hpair : ∀ s : ℝ, G b α s * G b α ((b : ℝ) * s) ≤ ν) (K M m h : ℕ) :
    W b α (K + M + m) h ≤
      Top b α K (h / b ^ (M + m)) * ν ^ (M / 2) * Bot b α m (h % b ^ m) := by
  have hb1 : 1 ≤ b := by omega
  have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  rw [W_eq_prod hb, Finset.prod_range_add, Finset.prod_range_add]
  -- top block
  have htop : ∏ x ∈ Finset.range K, G b α ((h : ℝ) / (b : ℝ) ^ (K + M + m - x)) ≤
      Top b α K (h / b ^ (M + m)) := by
    unfold Top
    refine Finset.prod_le_prod₀ (fun x _ => G_nonneg _ _ _) fun x hx => ?_
    rw [Finset.mem_range] at hx
    set u := h / b ^ (M + m)
    set w := h % b ^ (M + m)
    have hh : (h : ℝ) = (b : ℝ) ^ (M + m) * (u : ℝ) + (w : ℝ) := by
      have := (Nat.div_add_mod h (b ^ (M + m))).symm
      exact_mod_cast this
    have hw : (w : ℝ) < (b : ℝ) ^ (M + m) := by
      exact_mod_cast Nat.mod_lt h (by positivity)
    have hexp : K + M + m - x = (M + m) + (K - x) := by omega
    have hdecomp : (h : ℝ) / (b : ℝ) ^ (K + M + m - x) =
        (u : ℝ) / (b : ℝ) ^ (K - x) + (w : ℝ) / ((b : ℝ) ^ (M + m) * (b : ℝ) ^ (K - x)) := by
      rw [hexp, pow_add, hh]
      field_simp
    have hlip := G_le_add_lip hb1 α ((h : ℝ) / (b : ℝ) ^ (K + M + m - x)) ((u : ℝ) / (b : ℝ) ^ (K - x))
    have hE : 4 * π * (b : ℝ) * |(h : ℝ) / (b : ℝ) ^ (K + M + m - x) - (u : ℝ) / (b : ℝ) ^ (K - x)| ≤
        E b (K - x) := by
      rw [hdecomp, add_sub_cancel_left]
      have hpos1 : (0 : ℝ) < (b : ℝ) ^ (M + m) := by positivity
      have hpos2 : (0 : ℝ) < (b : ℝ) ^ (K - x) := by positivity
      have hw0 : (0 : ℝ) ≤ (w : ℝ) := Nat.cast_nonneg _
      have habs : |(w : ℝ) / ((b : ℝ) ^ (M + m) * (b : ℝ) ^ (K - x))| ≤ 1 / (b : ℝ) ^ (K - x) := by
        rw [abs_of_nonneg (by positivity)]
        rw [div_le_div_iff₀ (by positivity) hpos2]
        nlinarith
      unfold E
      calc 4 * π * (b : ℝ) * |(w : ℝ) / ((b : ℝ) ^ (M + m) * (b : ℝ) ^ (K - x))|
          ≤ 4 * π * (b : ℝ) * (1 / (b : ℝ) ^ (K - x)) :=
            mul_le_mul_of_nonneg_left habs (by positivity)
        _ = 4 * π * (b : ℝ) / (b : ℝ) ^ (K - x) := by ring
    linarith
  -- middle block
  have hmid : ∏ x ∈ Finset.range M, G b α ((h : ℝ) / (b : ℝ) ^ (K + M + m - (K + x))) ≤
      ν ^ (M / 2) := by
    have heq : ∀ x ∈ Finset.range M, G b α ((h : ℝ) / (b : ℝ) ^ (K + M + m - (K + x))) =
        G b α ((b : ℝ) ^ x * ((h : ℝ) / (b : ℝ) ^ (M + m))) := by
      intro x hx
      rw [Finset.mem_range] at hx
      congr 1
      have hexp : K + M + m - (K + x) = M + m - x := by omega
      rw [hexp, pow_split (show x ≤ M + m by omega) (b := (b : ℝ))]
      have : (b : ℝ) ^ (M + m - x) ≠ 0 := by positivity
      have : (b : ℝ) ^ x ≠ 0 := by positivity
      field_simp
    rw [Finset.prod_congr rfl heq]
    refine prod_le_pow_half hν0 (fun x => G b α ((b : ℝ) ^ x * ((h : ℝ) / (b : ℝ) ^ (M + m))))
      (fun x => G_nonneg _ _ _) (fun x => G_le_one hb1 _ _) (fun x => ?_) M
    have := hpair ((b : ℝ) ^ x * ((h : ℝ) / (b : ℝ) ^ (M + m)))
    rw [pow_succ]
    convert this using 3; ring
  -- bottom block
  have hbot : ∏ x ∈ Finset.range m, G b α ((h : ℝ) / (b : ℝ) ^ (K + M + m - (K + M + x))) =
      Bot b α m (h % b ^ m) := by
    unfold Bot
    refine Finset.prod_congr rfl fun x hx => ?_
    rw [Finset.mem_range] at hx
    have hexp : K + M + m - (K + M + x) = m - x := by omega
    rw [hexp]
    set v := h % b ^ m
    set q := h / b ^ m
    have hh : (h : ℝ) = (v : ℝ) + (b : ℝ) ^ m * (q : ℝ) := by
      have := (Nat.mod_add_div h (b ^ m)).symm
      exact_mod_cast this
    have hsplit : (h : ℝ) / (b : ℝ) ^ (m - x) = (v : ℝ) / (b : ℝ) ^ (m - x) + ((b ^ x * q : ℕ) : ℝ) := by
      rw [hh, pow_split (show x ≤ m by omega) (b := (b : ℝ))]
      have : (b : ℝ) ^ (m - x) ≠ 0 := by positivity
      push_cast
      field_simp
    rw [hsplit, G_add_nat]
  have hT0 : 0 ≤ ∏ x ∈ Finset.range K, G b α ((h : ℝ) / (b : ℝ) ^ (K + M + m - x)) :=
    Finset.prod_nonneg fun _ _ => G_nonneg _ _ _
  have hM0 : 0 ≤ ∏ x ∈ Finset.range M, G b α ((h : ℝ) / (b : ℝ) ^ (K + M + m - (K + x))) :=
    Finset.prod_nonneg fun _ _ => G_nonneg _ _ _
  rw [hbot]
  refine mul_le_mul_of_nonneg_right ?_ (Bot_nonneg _ _ _ _)
  exact mul_le_mul htop hmid hM0 (Top_nonneg _ _ _ _)

/-! ### 6. Low-height witnesses and injectivity of the block coordinates -/

lemma witness_of_low {P : ℕ} (hP : 0 < P) {T : ℝ} {h j : ℕ}
    (hw : (j : ℝ) + (P : ℝ) * dnint ((j : ℝ) * ((h : ℝ) / (P : ℝ))) < T) :
    ∃ a : ℤ, |(j : ℝ) * (h : ℝ) - (a : ℝ) * (P : ℝ)| < T := by
  refine ⟨round ((j : ℝ) * ((h : ℝ) / (P : ℝ))), ?_⟩
  have hPpos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP
  have heq : |(j : ℝ) * (h : ℝ) - (round ((j : ℝ) * ((h : ℝ) / (P : ℝ))) : ℝ) * (P : ℝ)| =
      (P : ℝ) * dnint ((j : ℝ) * ((h : ℝ) / (P : ℝ))) := by
    unfold dnint
    rw [← abs_of_pos hPpos, ← abs_mul, abs_of_pos hPpos]
    congr 1
    field_simp
  rw [heq]
  have : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg _
  linarith

/-- **Injectivity of block coordinates on a dyadic-in-`b` class of low-height frequencies.** -/
theorem inj_core {b L τ c : ℕ} (hb : 2 ≤ b) (hc : c < τ) (hL : 2 * τ + 5 ≤ L)
    {T : ℝ} (hT : T ≤ (b : ℝ) ^ τ) {h h' j j' : ℕ} {a a' : ℤ}
    (hj1 : b ^ c ≤ j) (hj2 : j < b ^ (c + 1)) (hj1' : b ^ c ≤ j') (hj2' : j' < b ^ (c + 1))
    (hw : |(j : ℝ) * (h : ℝ) - (a : ℝ) * ((b : ℝ) ^ L)| < T)
    (hw' : |(j' : ℝ) * (h' : ℝ) - (a' : ℝ) * ((b : ℝ) ^ L)| < T)
    (htop : h / b ^ (L - (2 * c + 3)) = h' / b ^ (L - (2 * c + 3)))
    (hbot : h % b ^ (τ - c + 1) = h' % b ^ (τ - c + 1)) : h = h' := by
  set K := 2 * c + 3 with hK
  set m := τ - c + 1 with hm
  have hbR : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hbpos : (0 : ℝ) < (b : ℝ) := by linarith
  have hb1R : (1 : ℝ) ≤ (b : ℝ) := by linarith
  set D : ℝ := (h : ℝ) - (h' : ℝ) with hD
  -- top digits equal ⇒ |D| < b^{L-K}
  have hDtop : |D| < (b : ℝ) ^ (L - K) := by
    set u := h / b ^ (L - K)
    have hh : (h : ℝ) = (b : ℝ) ^ (L - K) * (u : ℝ) + ((h % b ^ (L - K) : ℕ) : ℝ) := by
      have := (Nat.div_add_mod h (b ^ (L - K))).symm; exact_mod_cast this
    have hh' : (h' : ℝ) = (b : ℝ) ^ (L - K) * (u : ℝ) + ((h' % b ^ (L - K) : ℕ) : ℝ) := by
      have := (Nat.div_add_mod h' (b ^ (L - K))).symm
      rw [← htop] at this; exact_mod_cast this
    have hr : ((h % b ^ (L - K) : ℕ) : ℝ) < (b : ℝ) ^ (L - K) := by
      exact_mod_cast Nat.mod_lt _ (by positivity)
    have hr' : ((h' % b ^ (L - K) : ℕ) : ℝ) < (b : ℝ) ^ (L - K) := by
      exact_mod_cast Nat.mod_lt _ (by positivity)
    have h0 : (0 : ℝ) ≤ ((h % b ^ (L - K) : ℕ) : ℝ) := Nat.cast_nonneg _
    have h0' : (0 : ℝ) ≤ ((h' % b ^ (L - K) : ℕ) : ℝ) := Nat.cast_nonneg _
    rw [hD, hh, hh', abs_lt]
    constructor <;> linarith
  have hjR1 : (b : ℝ) ^ c ≤ (j : ℝ) := by exact_mod_cast hj1
  have hjR2 : (j : ℝ) < (b : ℝ) ^ (c + 1) := by exact_mod_cast hj2
  have hjR1' : (b : ℝ) ^ c ≤ (j' : ℝ) := by exact_mod_cast hj1'
  have hjR2' : (j' : ℝ) < (b : ℝ) ^ (c + 1) := by exact_mod_cast hj2'
  have hbc : (1 : ℝ) ≤ (b : ℝ) ^ c := one_le_pow₀ hb1R
  have hT0 : 0 < T := lt_of_le_of_lt (abs_nonneg _) hw
  set δ : ℝ := (j : ℝ) * (h : ℝ) - (a : ℝ) * ((b : ℝ) ^ L)
  set δ' : ℝ := (j' : ℝ) * (h' : ℝ) - (a' : ℝ) * ((b : ℝ) ^ L)
  have hident : (j : ℝ) * (j' : ℝ) * D =
      (j' : ℝ) * δ - (j : ℝ) * δ' + ((a * j' - a' * j : ℤ) : ℝ) * ((b : ℝ) ^ L) := by
    simp only [hD, δ, δ']; push_cast; ring
  by_cases hk : a * j' - a' * j = 0
  · -- same fraction: |D| < b^m, and b^m ∣ D
    rw [hk, Int.cast_zero, zero_mul, add_zero] at hident
    have hDm : |D| < (b : ℝ) ^ m := by
      by_contra hcon
      push Not at hcon
      have hbm : 2 * (b : ℝ) ^ (τ - c) ≤ (b : ℝ) ^ m := by
        rw [hm, pow_succ]; nlinarith [pow_pos hbpos (τ - c)]
      have hτ : (b : ℝ) ^ τ = (b : ℝ) ^ (τ - c) * (b : ℝ) ^ c := by
        rw [← pow_add]; congr 1; omega
      have hjj : (j : ℝ) * (j' : ℝ) * |D| ≥ (j : ℝ) * (j' : ℝ) * (2 * (b : ℝ) ^ (τ - c)) := by
        have : 0 ≤ (j : ℝ) * (j' : ℝ) := by positivity
        nlinarith
      have hlhs : |(j : ℝ) * (j' : ℝ) * D| < ((j : ℝ) + (j' : ℝ)) * T := by
        rw [hident]
        calc |(j' : ℝ) * δ - (j : ℝ) * δ'| ≤ |(j' : ℝ) * δ| + |(j : ℝ) * δ'| := abs_sub _ _
          _ = (j' : ℝ) * |δ| + (j : ℝ) * |δ'| := by
              rw [abs_mul, abs_mul, Nat.abs_cast, Nat.abs_cast]
          _ < (j' : ℝ) * T + (j : ℝ) * T := by
              have hj'pos : (0 : ℝ) < (j' : ℝ) := by linarith
              have hjpos : (0 : ℝ) < (j : ℝ) := by linarith
              exact add_lt_add (mul_lt_mul_of_pos_left hw hj'pos) (mul_lt_mul_of_pos_left hw' hjpos)
          _ = ((j : ℝ) + (j' : ℝ)) * T := by ring
      rw [abs_mul, abs_mul, Nat.abs_cast, Nat.abs_cast] at hlhs
      have hTle : ((j : ℝ) + (j' : ℝ)) * T ≤ ((j : ℝ) + (j' : ℝ)) * ((b : ℝ) ^ (τ - c) * (b : ℝ) ^ c) := by
        rw [← hτ]; exact mul_le_mul_of_nonneg_left hT (by positivity)
      have hkey : ((j : ℝ) + (j' : ℝ)) * ((b : ℝ) ^ (τ - c) * (b : ℝ) ^ c) ≤
          (j : ℝ) * (j' : ℝ) * (2 * (b : ℝ) ^ (τ - c)) := by
        have hp : 0 < (b : ℝ) ^ (τ - c) := by positivity
        nlinarith [mul_le_mul_of_nonneg_left hjR1' (le_of_lt (by linarith : (0 : ℝ) < (j : ℝ))),
          mul_le_mul_of_nonneg_left hjR1 (le_of_lt (by linarith : (0 : ℝ) < (j' : ℝ)))]
      linarith
    -- integer conclusion
    have hdvd : ((b ^ m : ℕ) : ℤ) ∣ (h : ℤ) - (h' : ℤ) := by
      have : h' ≡ h [MOD b ^ m] := hbot.symm
      exact (Nat.modEq_iff_dvd.mp this)
    have hDint : |((h : ℤ) - (h' : ℤ))| < ((b ^ m : ℕ) : ℤ) := by
      have : |((((h : ℤ) - (h' : ℤ)) : ℤ) : ℝ)| < (((b ^ m : ℕ) : ℤ) : ℝ) := by
        push_cast; simpa [hD] using hDm
      exact_mod_cast this
    have := Int.eq_zero_of_abs_lt_dvd hdvd hDint
    omega
  · -- different fractions: contradiction with P large
    exfalso
    have hk1 : (1 : ℝ) ≤ |((a * j' - a' * j : ℤ) : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs hk
    have hPpos : (0 : ℝ) < (b : ℝ) ^ L := by positivity
    have hP_le : (b : ℝ) ^ L ≤ |((a * j' - a' * j : ℤ) : ℝ) * ((b : ℝ) ^ L)| := by
      rw [abs_mul, abs_of_pos hPpos]; nlinarith
    have hexpr : ((a * j' - a' * j : ℤ) : ℝ) * ((b : ℝ) ^ L) =
        (j : ℝ) * (j' : ℝ) * D - (j' : ℝ) * δ + (j : ℝ) * δ' := by linarith
    have hjpos : (0 : ℝ) < (j : ℝ) := by linarith
    have hj'pos : (0 : ℝ) < (j' : ℝ) := by linarith
    have hupper : |(j : ℝ) * (j' : ℝ) * D - (j' : ℝ) * δ + (j : ℝ) * δ'| <
        (b : ℝ) ^ (c + 1) * (b : ℝ) ^ (c + 1) * (b : ℝ) ^ (L - K) +
          2 * ((b : ℝ) ^ (c + 1) * T) := by
      have h1 : |(j : ℝ) * (j' : ℝ) * D| ≤ (b : ℝ) ^ (c + 1) * (b : ℝ) ^ (c + 1) * (b : ℝ) ^ (L - K) := by
        rw [abs_mul, abs_mul, Nat.abs_cast, Nat.abs_cast]
        have := abs_nonneg D
        have hp : 0 ≤ (b : ℝ) ^ (c + 1) := by positivity
        calc (j : ℝ) * (j' : ℝ) * |D| ≤ (b : ℝ) ^ (c + 1) * (b : ℝ) ^ (c + 1) * |D| := by
              apply mul_le_mul_of_nonneg_right _ this
              exact mul_le_mul hjR2.le hjR2'.le (by positivity) hp
          _ ≤ (b : ℝ) ^ (c + 1) * (b : ℝ) ^ (c + 1) * (b : ℝ) ^ (L - K) :=
              mul_le_mul_of_nonneg_left hDtop.le (by positivity)
      have h2 : |(j' : ℝ) * δ| < (b : ℝ) ^ (c + 1) * T := by
        rw [abs_mul, Nat.abs_cast]
        calc (j' : ℝ) * |δ| < (j' : ℝ) * T := mul_lt_mul_of_pos_left hw hj'pos
          _ ≤ (b : ℝ) ^ (c + 1) * T := mul_le_mul_of_nonneg_right hjR2'.le hT0.le
      have h3 : |(j : ℝ) * δ'| < (b : ℝ) ^ (c + 1) * T := by
        rw [abs_mul, Nat.abs_cast]
        calc (j : ℝ) * |δ'| < (j : ℝ) * T := mul_lt_mul_of_pos_left hw' hjpos
          _ ≤ (b : ℝ) ^ (c + 1) * T := mul_le_mul_of_nonneg_right hjR2.le hT0.le
      calc |(j : ℝ) * (j' : ℝ) * D - (j' : ℝ) * δ + (j : ℝ) * δ'|
          ≤ |(j : ℝ) * (j' : ℝ) * D - (j' : ℝ) * δ| + |(j : ℝ) * δ'| := abs_add_le _ _
        _ ≤ |(j : ℝ) * (j' : ℝ) * D| + |(j' : ℝ) * δ| + |(j : ℝ) * δ'| := by
            linarith [abs_sub ((j : ℝ) * (j' : ℝ) * D) ((j' : ℝ) * δ)]
        _ < _ := by linarith
    have hpowA : (b : ℝ) ^ (c + 1) * (b : ℝ) ^ (c + 1) * (b : ℝ) ^ (L - K) = (b : ℝ) ^ (L - 1) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    have hpowB : (b : ℝ) ^ (c + 1) * T ≤ (b : ℝ) ^ (2 * τ) := by
      calc (b : ℝ) ^ (c + 1) * T ≤ (b : ℝ) ^ τ * (b : ℝ) ^ τ :=
            mul_le_mul (pow_le_pow_right₀ hb1R (by omega)) hT hT0.le (by positivity)
        _ = (b : ℝ) ^ (2 * τ) := by rw [← pow_add]; congr 1; omega
    have hpowC : (b : ℝ) ^ L = (b : ℝ) * (b : ℝ) ^ (L - 1) := by
      rw [← pow_succ']; congr 1; omega
    have hpowD : 16 * (b : ℝ) ^ (2 * τ) ≤ (b : ℝ) ^ (L - 1) := by
      have h16 : (16 : ℝ) ≤ (b : ℝ) ^ 4 := by
        calc (16 : ℝ) = 2 ^ 4 := by norm_num
          _ ≤ (b : ℝ) ^ 4 := pow_le_pow_left₀ (by norm_num) hbR 4
      calc 16 * (b : ℝ) ^ (2 * τ) ≤ (b : ℝ) ^ 4 * (b : ℝ) ^ (2 * τ) :=
            mul_le_mul_of_nonneg_right h16 (by positivity)
        _ = (b : ℝ) ^ (4 + 2 * τ) := by rw [pow_add]
        _ ≤ (b : ℝ) ^ (L - 1) := pow_le_pow_right₀ hb1R (by omega)
    have hpL1 : 0 ≤ (b : ℝ) ^ (L - 1) := by positivity
    have := lt_of_le_of_lt hP_le (hexpr ▸ hupper)
    rw [hpowA] at this
    nlinarith

/-! ### 7. Mass of one class, and the low-height mass bound -/

/-- Frequencies with a low-height witness `j ∈ [b^c, b^{c+1})`. -/
noncomputable def Hc (b L c : ℕ) (T : ℝ) : Finset ℕ :=
  (Finset.range (b ^ L)).filter (fun h => ∃ j ∈ Finset.Ico (b ^ c) (b ^ (c + 1)),
    (j : ℝ) + ((b ^ L : ℕ) : ℝ) * dnint ((j : ℝ) * ((h : ℝ) / ((b ^ L : ℕ) : ℝ))) < T)

theorem class_mass_le {b : ℕ} (hb : 2 ≤ b) (α : ℝ) {ν : ℝ} (hν0 : 0 ≤ ν)
    (hpair : ∀ s : ℝ, G b α s * G b α ((b : ℝ) * s) ≤ ν) {L τ c : ℕ} (hc : c < τ)
    (hL : 2 * τ + 5 ≤ L) {T : ℝ} (hT : T ≤ (b : ℝ) ^ τ) :
    ∑ h ∈ Hc b L c T, W b α L h ≤
      (∏ x ∈ Finset.range (2 * c + 3), (1 + (b : ℝ) * E b (2 * c + 3 - x))) *
        ν ^ ((L - (2 * c + 3) - (τ - c + 1)) / 2) := by
  set K := 2 * c + 3 with hK
  set m := τ - c + 1 with hm
  set M := L - K - m with hM
  have hLsplit : L = K + M + m := by omega
  have hb1 : 1 ≤ b := by omega
  have hMm : M + m = L - K := by omega
  -- pointwise factorisation
  have hpt : ∀ h ∈ Hc b L c T, W b α L h ≤
      ν ^ (M / 2) * (Top b α K (h / b ^ (L - K)) * Bot b α m (h % b ^ m)) := by
    intro h _
    have := W_le_blocks hb α hν0 hpair K M m h
    rw [← hLsplit, hMm] at this
    linarith [this]
  refine (Finset.sum_le_sum hpt).trans ?_
  rw [← Finset.mul_sum, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hν0 _)
  -- injectivity of h ↦ (top digits, bottom digits)
  set π₀ : ℕ → ℕ × ℕ := fun h => (h / b ^ (L - K), h % b ^ m)
  have hinj : Set.InjOn π₀ (Hc b L c T : Set ℕ) := by
    intro h hh h' hh' heq
    simp only [π₀, Prod.mk.injEq] at heq
    simp only [Hc, Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_range] at hh hh'
    obtain ⟨hhP, j, hj, hjw⟩ := hh
    obtain ⟨hhP', j', hj', hjw'⟩ := hh'
    rw [Finset.mem_Ico] at hj hj'
    obtain ⟨a, ha⟩ := witness_of_low (by positivity) hjw
    obtain ⟨a', ha'⟩ := witness_of_low (by positivity) hjw'
    push_cast at ha ha'
    exact inj_core hb hc hL hT hj.1 hj.2 hj'.1 hj'.2 ha ha' heq.1 heq.2
  have hsub : (Hc b L c T).image π₀ ⊆ Finset.range (b ^ K) ×ˢ Finset.range (b ^ m) := by
    intro p hp
    rw [Finset.mem_image] at hp
    obtain ⟨h, hh, rfl⟩ := hp
    simp only [Hc, Finset.mem_filter, Finset.mem_range] at hh
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
    refine ⟨?_, Nat.mod_lt _ (by positivity)⟩
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
    have : K + (L - K) = L := by omega
    rw [this]; exact hh.1
  calc ∑ h ∈ Hc b L c T, Top b α K (h / b ^ (L - K)) * Bot b α m (h % b ^ m)
      = ∑ p ∈ (Hc b L c T).image π₀, Top b α K p.1 * Bot b α m p.2 := by
        rw [Finset.sum_image hinj]
    _ ≤ ∑ p ∈ Finset.range (b ^ K) ×ˢ Finset.range (b ^ m), Top b α K p.1 * Bot b α m p.2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ =>
          mul_nonneg (Top_nonneg _ _ _ _) (Bot_nonneg _ _ _ _)
    _ = (∑ u ∈ Finset.range (b ^ K), Top b α K u) * ∑ v ∈ Finset.range (b ^ m), Bot b α m v := by
        rw [Finset.sum_product, Finset.sum_mul_sum]
    _ = ∏ x ∈ Finset.range K, (1 + (b : ℝ) * E b (K - x)) := by
        rw [sum_Top hb1, sum_Bot hb1, mul_one]

lemma topProd_le {b : ℕ} (hb : 2 ≤ b) (K : ℕ) :
    ∏ x ∈ Finset.range K, (1 + (b : ℝ) * E b (K - x)) ≤ Real.exp (8 * π * (b : ℝ)) := by
  have hbR : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hbpos : (0 : ℝ) < (b : ℝ) := by linarith
  calc ∏ x ∈ Finset.range K, (1 + (b : ℝ) * E b (K - x))
      ≤ ∏ x ∈ Finset.range K, Real.exp ((b : ℝ) * E b (K - x)) := by
        refine Finset.prod_le_prod₀ (fun x _ => ?_) fun x _ => ?_
        · have := E_nonneg b (K - x); positivity
        · have := Real.add_one_le_exp ((b : ℝ) * E b (K - x)); linarith
    _ = Real.exp (∑ x ∈ Finset.range K, (b : ℝ) * E b (K - x)) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp (8 * π * (b : ℝ)) := by
        apply Real.exp_le_exp.mpr
        rw [← Finset.sum_range_reflect]
        have hterm : ∀ x ∈ Finset.range K, (b : ℝ) * E b (K - (K - 1 - x)) ≤
            4 * π * (b : ℝ) * (1 / 2 : ℝ) ^ x := by
          intro x hx
          rw [Finset.mem_range] at hx
          have hexp : K - (K - 1 - x) = x + 1 := by omega
          rw [hexp]
          unfold E
          have hp : (0 : ℝ) < (b : ℝ) ^ x := by positivity
          have h2 : (2 : ℝ) ^ x ≤ (b : ℝ) ^ x := pow_le_pow_left₀ (by norm_num) hbR x
          rw [pow_succ, one_div_pow]
          rw [show (b : ℝ) * (4 * π * (b : ℝ) / ((b : ℝ) ^ x * (b : ℝ))) =
              4 * π * (b : ℝ) / (b : ℝ) ^ x by field_simp]
          rw [div_eq_mul_inv, mul_le_mul_iff_of_pos_left (by positivity)]
          exact (inv_anti₀ (by positivity) h2).trans_eq (by rw [one_div])
        calc ∑ x ∈ Finset.range K, (b : ℝ) * E b (K - (K - 1 - x))
            ≤ ∑ x ∈ Finset.range K, 4 * π * (b : ℝ) * (1 / 2 : ℝ) ^ x := Finset.sum_le_sum hterm
          _ = 4 * π * (b : ℝ) * ∑ x ∈ Finset.range K, (1 / 2 : ℝ) ^ x := by rw [Finset.mul_sum]
          _ ≤ 4 * π * (b : ℝ) * 2 :=
              mul_le_mul_of_nonneg_left (sum_geometric_two_le K) (by positivity)
          _ = 8 * π * (b : ℝ) := by ring

lemma sum_biUnion_le_nonneg (s : Finset ℕ) (t : ℕ → Finset ℕ) {f : ℕ → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have h := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
    have h0 : 0 ≤ ∑ x ∈ t a ∩ s.biUnion t, f x := Finset.sum_nonneg fun x _ => hf x
    linarith

/-- Low-height frequency set at scale `P = b^L` and threshold `P^{σ₀}`. -/
noncomputable def Hlow (b L : ℕ) (σ₀ : ℝ) : Finset ℕ :=
  (Finset.range (b ^ L)).filter (fun h =>
    ¬ heightAtLeast ((b ^ L : ℕ) : ℝ) ((h : ℝ) / ((b ^ L : ℕ) : ℝ)) (((b ^ L : ℕ) : ℝ) ^ σ₀))

lemma mul_exp_neg_le {y : ℝ} (hy : 0 ≤ y) : y * Real.exp (-y) ≤ 1 := by
  have h := Real.add_one_le_exp y
  have hpos := Real.exp_pos y
  rw [Real.exp_neg]
  rw [mul_inv_le_iff₀ hpos]
  linarith

/-- Frequencies at scale `b^L` with a height witness below the threshold `T`. -/
noncomputable def HT (b L : ℕ) (T : ℝ) : Finset ℕ :=
  (Finset.range (b ^ L)).filter (fun h => ∃ j : ℕ, 1 ≤ j ∧
    (j : ℝ) + ((b ^ L : ℕ) : ℝ) * dnint ((j : ℝ) * ((h : ℝ) / ((b ^ L : ℕ) : ℝ))) < T)

lemma Hlow_subset_HT (b L : ℕ) (σ₀ : ℝ) :
    Hlow b L σ₀ ⊆ HT b L (((b ^ L : ℕ) : ℝ) ^ σ₀) := by
  intro h hh
  simp only [Hlow, HT, Finset.mem_filter] at hh ⊢
  refine ⟨hh.1, ?_⟩
  have hnot := hh.2
  unfold heightAtLeast at hnot
  push Not at hnot
  exact hnot

/-- **Low-height `L²` mass bound, general threshold** (Paper 1 v4.3, proof of
`cor:large-base-full`(a)): for `b ≥ 2`, `(b-1)α ∉ ℤ`, `0 ≤ σ₀ < 1/2` and any fixed offset `k₀`,
the DFT mass of `e(α s_b(n))` on frequencies with a height witness below
`T ≤ b^{⌈σ₀ L⌉ + k₀}` is `≤ C (b^L)^{-κ}`. -/
theorem lowHeight_mass_gen {b : ℕ} (hb : 2 ≤ b) {α : ℝ} (hα : ∀ n : ℤ, ((b : ℝ) - 1) * α ≠ n)
    {σ₀ : ℝ} (hσ0 : 0 ≤ σ₀) (hσ : σ₀ < 1 / 2) (k₀ : ℕ) :
    ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ ∀ (L : ℕ) (T : ℝ),
      T ≤ (b : ℝ) ^ (⌈σ₀ * (L : ℝ)⌉₊ + k₀) →
      ∑ h ∈ HT b L T, W b α L h ≤ C * ((b : ℝ) ^ L) ^ (-κ) := by
  obtain ⟨ν, hν12, hν1, hpair⟩ := exists_pair_bound hb hα
  have hνpos : 0 < ν := by linarith
  have hb1 : 1 ≤ b := by omega
  have hbR : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hb1R : (1 : ℝ) ≤ (b : ℝ) := by linarith
  have hbpos : (0 : ℝ) < (b : ℝ) := by linarith
  have hlogb : 0 < Real.log (b : ℝ) := Real.log_pos (by linarith)
  set ℓ := -Real.log ν with hℓ
  have hℓpos : 0 < ℓ := by
    have := Real.log_neg hνpos hν1; linarith
  set β := ℓ * (1 - 2 * σ₀) / 2 with hβ
  have hβpos : 0 < β := by
    have : 0 < 1 - 2 * σ₀ := by linarith
    positivity
  set A := Real.exp (8 * π * (b : ℝ))
  have hApos : 0 < A := Real.exp_pos _
  set k : ℝ := (k₀ : ℝ)
  have hk0 : 0 ≤ k := Nat.cast_nonneg _
  set C := A * Real.exp ((3 + k) * ℓ) * (2 + k + 2 / β) + Real.exp ((2 + k) * ℓ)
  set κ := β / (2 * Real.log (b : ℝ))
  have hκpos : 0 < κ := by positivity
  refine ⟨C, κ, by positivity, hκpos, fun L T hT => ?_⟩
  have hrpow : ((b : ℝ) ^ L) ^ (-κ) = Real.exp (-(β * L / 2)) := by
    rw [Real.rpow_def_of_pos (by positivity), Real.log_pow]
    congr 1
    simp only [κ]
    field_simp
  rw [hrpow]
  set τ := ⌈σ₀ * (L : ℝ)⌉₊ + k₀
  have hτle : (τ : ℝ) < σ₀ * (L : ℝ) + 1 + k := by
    have := Nat.ceil_lt_add_one (show 0 ≤ σ₀ * (L : ℝ) by positivity)
    simp only [τ, k]; push_cast; linarith
  have hW0 : ∀ h, 0 ≤ W b α L h := fun h => sq_nonneg _
  by_cases hLbig : 2 * τ + 5 ≤ L
  · -- main case
    have hcover : HT b L T ⊆ (Finset.range τ).biUnion (fun c => Hc b L c T) := by
      intro h hh
      simp only [HT, Finset.mem_filter, Finset.mem_range] at hh
      obtain ⟨hhP, j, hj1, hjw⟩ := hh
      have hPpos : (0 : ℝ) < ((b ^ L : ℕ) : ℝ) := by positivity
      have hdn : 0 ≤ dnint ((j : ℝ) * ((h : ℝ) / ((b ^ L : ℕ) : ℝ))) := abs_nonneg _
      have hjT : (j : ℝ) < (b : ℝ) ^ τ := by
        have : (j : ℝ) < T := by nlinarith
        linarith
      have hjτ : j < b ^ τ := by exact_mod_cast hjT
      have hj0 : j ≠ 0 := by omega
      set c := Nat.log b j
      have hc1 : b ^ c ≤ j := Nat.pow_log_le_self b hj0
      have hc2 : j < b ^ (c + 1) := Nat.lt_pow_succ_log_self (by omega) j
      have hcτ : c < τ := by
        by_contra hcon
        push Not at hcon
        have : b ^ τ ≤ b ^ c := Nat.pow_le_pow_right (by omega) hcon
        omega
      rw [Finset.mem_biUnion]
      refine ⟨c, Finset.mem_range.mpr hcτ, ?_⟩
      simp only [Hc, Finset.mem_filter, Finset.mem_range]
      exact ⟨hhP, j, Finset.mem_Ico.mpr ⟨hc1, hc2⟩, hjw⟩
    have hsum1 : ∑ h ∈ HT b L T, W b α L h ≤
        ∑ c ∈ Finset.range τ, ∑ h ∈ Hc b L c T, W b α L h :=
      (Finset.sum_le_sum_of_subset_of_nonneg hcover fun h _ _ => hW0 h).trans
        (sum_biUnion_le_nonneg _ _ hW0)
    set n := (L - 2 * τ - 3) / 2
    have hclass : ∀ c ∈ Finset.range τ, ∑ h ∈ Hc b L c T, W b α L h ≤ A * ν ^ n := by
      intro c hc
      rw [Finset.mem_range] at hc
      refine (class_mass_le hb α hνpos.le hpair hc hLbig hT).trans ?_
      refine mul_le_mul (topProd_le hb _) ?_ (pow_nonneg hνpos.le _) hApos.le
      apply pow_le_pow_of_le_one hνpos.le hν1.le
      apply Nat.div_le_div_right
      omega
    have hsum2 : ∑ h ∈ HT b L T, W b α L h ≤ (τ : ℝ) * (A * ν ^ n) := by
      refine hsum1.trans ((Finset.sum_le_sum hclass).trans ?_)
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hnR : ((1 - 2 * σ₀) * (L : ℝ) - 6 - 2 * k) / 2 ≤ (n : ℝ) := by
      have h2n : L - 2 * τ - 4 ≤ 2 * n := by omega
      have h2nR : ((L : ℝ) - 2 * (τ : ℝ) - 4) ≤ 2 * (n : ℝ) := by
        have : ((L - 2 * τ - 4 : ℕ) : ℝ) ≤ ((2 * n : ℕ) : ℝ) := by exact_mod_cast h2n
        have hcast : ((L - 2 * τ - 4 : ℕ) : ℝ) = (L : ℝ) - 2 * (τ : ℝ) - 4 := by
          rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
        rw [hcast] at this; push_cast at this; linarith
      linarith
    have hνn : ν ^ n = Real.exp (-(ℓ * (n : ℝ))) := by
      rw [hℓ, neg_mul, neg_neg, mul_comm, Real.exp_natCast_mul, Real.exp_log hνpos]
    have hνn_le : ν ^ n ≤ Real.exp ((3 + k) * ℓ) * Real.exp (-(β * (L : ℝ))) := by
      rw [hνn, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have : ℓ * (((1 - 2 * σ₀) * (L : ℝ) - 6 - 2 * k) / 2) ≤ ℓ * (n : ℝ) :=
        mul_le_mul_of_nonneg_left hnR hℓpos.le
      simp only [hβ]
      nlinarith
    have hτL : (τ : ℝ) ≤ (L : ℝ) + 1 + k := by nlinarith
    have hLexp : ((L : ℝ) + 1 + k) * Real.exp (-(β * (L : ℝ) / 2)) ≤ 2 + k + 2 / β := by
      have hy : 0 ≤ β * (L : ℝ) / 2 := by positivity
      have h1 := mul_exp_neg_le hy
      have h2 : Real.exp (-(β * (L : ℝ) / 2)) ≤ 1 := by
        rw [Real.exp_le_one_iff]; linarith
      have h2' : 0 < Real.exp (-(β * (L : ℝ) / 2)) := Real.exp_pos _
      have h3 : (L : ℝ) * Real.exp (-(β * (L : ℝ) / 2)) ≤ 2 / β := by
        rw [le_div_iff₀ hβpos]
        nlinarith
      nlinarith
    have hsplitexp : Real.exp (-(β * (L : ℝ))) =
        Real.exp (-(β * (L : ℝ) / 2)) * Real.exp (-(β * (L : ℝ) / 2)) := by
      rw [← Real.exp_add]; ring_nf
    calc ∑ h ∈ HT b L T, W b α L h ≤ (τ : ℝ) * (A * ν ^ n) := hsum2
      _ ≤ ((L : ℝ) + 1 + k) * (A * (Real.exp ((3 + k) * ℓ) * Real.exp (-(β * (L : ℝ))))) := by
          apply mul_le_mul hτL _ (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_left hνn_le hApos.le
      _ = (A * Real.exp ((3 + k) * ℓ)) * (((L : ℝ) + 1 + k) * Real.exp (-(β * (L : ℝ) / 2))) *
            Real.exp (-(β * (L : ℝ) / 2)) := by rw [hsplitexp]; ring
      _ ≤ (A * Real.exp ((3 + k) * ℓ)) * (2 + k + 2 / β) * Real.exp (-(β * (L : ℝ) / 2)) := by
          apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
          exact mul_le_mul_of_nonneg_left hLexp (by positivity)
      _ ≤ C * Real.exp (-(β * (L : ℝ) / 2)) := by
          apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
          simp only [C]
          have := Real.exp_pos ((2 + k) * ℓ)
          linarith
  · -- small L: total mass is 1
    push Not at hLbig
    have hsum : ∑ h ∈ HT b L T, W b α L h ≤ 1 := by
      rw [← sum_W hb α L]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun h _ _ => hW0 h
    have hLsmall : (1 - 2 * σ₀) * (L : ℝ) < 7 + 2 * k := by
      have : (L : ℝ) < 2 * (τ : ℝ) + 5 := by exact_mod_cast hLbig
      nlinarith
    have hexp_ge : Real.exp (-((2 + k) * ℓ)) ≤ Real.exp (-(β * (L : ℝ) / 2)) := by
      apply Real.exp_le_exp.mpr
      simp only [hβ]
      nlinarith
    have hC : Real.exp ((2 + k) * ℓ) ≤ C := by
      simp only [C]
      have : 0 ≤ A * Real.exp ((3 + k) * ℓ) * (2 + k + 2 / β) := by positivity
      linarith
    calc ∑ h ∈ HT b L T, W b α L h ≤ 1 := hsum
      _ = Real.exp ((2 + k) * ℓ) * Real.exp (-((2 + k) * ℓ)) := by rw [← Real.exp_add]; simp
      _ ≤ C * Real.exp (-(β * (L : ℝ) / 2)) :=
          mul_le_mul hC hexp_ge (Real.exp_pos _).le (by linarith [Real.exp_pos ((2 + k) * ℓ)])

/-- **Low-height `L²` mass bound** at threshold `(b^L)^{σ₀}`. -/
theorem lowHeight_mass {b : ℕ} (hb : 2 ≤ b) {α : ℝ} (hα : ∀ n : ℤ, ((b : ℝ) - 1) * α ≠ n)
    {σ₀ : ℝ} (hσ0 : 0 ≤ σ₀) (hσ : σ₀ < 1 / 2) :
    ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ ∀ L : ℕ,
      ∑ h ∈ Hlow b L σ₀, W b α L h ≤ C * ((b : ℝ) ^ L) ^ (-κ) := by
  obtain ⟨C, κ, hC, hκ, hgen⟩ := lowHeight_mass_gen hb hα hσ0 hσ 0
  refine ⟨C, κ, hC, hκ, fun L => ?_⟩
  have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hb1R : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (by omega : 1 ≤ b)
  have hT : ((b ^ L : ℕ) : ℝ) ^ σ₀ ≤ (b : ℝ) ^ (⌈σ₀ * (L : ℝ)⌉₊ + 0) := by
    rw [Nat.add_zero, Nat.cast_pow, ← Real.rpow_natCast (b : ℝ) L, ← Real.rpow_mul hbpos.le,
      ← Real.rpow_natCast (b : ℝ) (⌈σ₀ * (L : ℝ)⌉₊)]
    exact Real.rpow_le_rpow_of_exponent_le hb1R (by rw [mul_comm]; exact Nat.le_ceil _)
  refine le_trans ?_ (hgen L _ hT)
  exact Finset.sum_le_sum_of_subset_of_nonneg (Hlow_subset_HT b L σ₀)
    fun h _ _ => sq_nonneg _

/-! ### 8. Discharge of `Hyp_LowHeight_SumOfDigits` -/

lemma one_add_log_cube_le {N : ℝ} (hN : 1 ≤ N) {κ : ℝ} (hκ : 0 < κ) :
    (1 + Real.log N) ^ 3 ≤ (1 + 12 / κ) ^ 3 * N ^ (κ / 4) := by
  have hN0 : 0 ≤ N := by linarith
  have hε : 0 < κ / 12 := by positivity
  have hlog := Real.log_le_rpow_div hN0 hε
  have hlog0 : 0 ≤ Real.log N := Real.log_nonneg hN
  have hp1 : 1 ≤ N ^ (κ / 12) := Real.one_le_rpow hN hε.le
  have h1 : 1 + Real.log N ≤ (1 + 12 / κ) * N ^ (κ / 12) := by
    have : N ^ (κ / 12) / (κ / 12) = (12 / κ) * N ^ (κ / 12) := by field_simp
    rw [this] at hlog
    nlinarith
  have h3 : ((1 + 12 / κ) * N ^ (κ / 12)) ^ 3 = (1 + 12 / κ) ^ 3 * N ^ (κ / 4) := by
    rw [mul_pow, ← Real.rpow_natCast (N ^ (κ / 12)) 3, ← Real.rpow_mul hN0]
    congr 2; push_cast; ring
  calc (1 + Real.log N) ^ 3 ≤ ((1 + 12 / κ) * N ^ (κ / 12)) ^ 3 :=
        pow_le_pow_left₀ (by linarith) h1 3
    _ = _ := h3

/-- **`Hyp_LowHeight_SumOfDigits` holds unconditionally** for `0 < θ ≤ 1/2` and `0 ≤ σ₀ < 1/2`. -/
theorem hyp_lowHeight_sumOfDigits {θ σ₀ : ℝ} (hθ0 : 0 < θ) (hθ : θ ≤ 1 / 2)
    (hσ0 : 0 ≤ σ₀) (hσ : σ₀ < 1 / 2) : Hyp_LowHeight_SumOfDigits θ σ₀ := by
  intro f b hb α hα
  obtain ⟨C0, κ, hC0, hκ, hmass⟩ := lowHeight_mass hb hα hσ0 hσ
  have hbR : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hbpos : (0 : ℝ) < (b : ℝ) := by linarith
  set K0 := 2 * Real.sqrt ((b : ℝ) * C0) * (1 + 12 / κ) ^ 3
  refine ⟨κ / 4, by positivity, K0 + 1, by positivity, ?_⟩
  intro N hN
  simp only
  set L := Nat.ceil (Real.log (N : ℝ) / Real.log (b : ℝ)) with hLdef
  set P := b ^ L
  set Hl : Finset ℕ := (Finset.range P).filter (fun (h : ℕ) =>
    ¬ heightAtLeast (P : ℝ) ((h : ℝ) / (P : ℝ)) ((P : ℝ) ^ σ₀))
  set c : ℕ → ℂ := fun h => dft P (fun m => SpecB7LargeBase.e (α * (digitSum b m : ℝ))) h
  set Fl : ℕ → ℂ := fun n => ∑ h ∈ Hl, c h * SpecB7LargeBase.e ((h : ℝ) * (n : ℝ) / (P : ℝ))
  have hNR : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by linarith
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  -- scale facts
  have hLclog : L = Nat.clog b N := ceil_log_div_eq_clog b N hb hN
  have hNP : N ≤ P := by simp only [P]; rw [hLclog]; exact Nat.le_pow_clog (by omega) N
  have hPbN : P ≤ b * N := by
    have hL1 : 1 ≤ L := by rw [hLclog]; exact Nat.clog_pos (by omega) (by omega)
    have h1 := Nat.pow_pred_clog_lt_self b (show 1 < N by omega)
    rw [← hLclog] at h1
    simp only [P]
    calc b ^ L = b * b ^ (L - 1) := by rw [← pow_succ']; congr 1; omega
      _ ≤ b * N := Nat.mul_le_mul_left _ h1.le
  have hP1 : 1 ≤ P := le_trans (by omega) hNP
  have hNPR : (N : ℝ) ≤ (P : ℝ) := by exact_mod_cast hNP
  have hPbNR : (P : ℝ) ≤ (b : ℝ) * (N : ℝ) := by exact_mod_cast hPbN
  -- Q ≤ √N
  have hQ : ((Nat.floor ((N : ℝ) ^ θ) : ℕ) : ℝ) ≤ Real.sqrt (N : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    calc ((Nat.floor ((N : ℝ) ^ θ) : ℕ) : ℝ) ≤ (N : ℝ) ^ θ := Nat.floor_le (by positivity)
      _ ≤ (N : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have h1 := crt_l2_ap_bound f Fl hN hQ
  have hSsub : Hl ⊆ Finset.range P := Finset.filter_subset _ _
  have h2 := parseval_subset_l2 hP1 hNP Hl hSsub c
  -- mass bound
  have h3 : ∑ h ∈ Hl, ‖c h‖ ^ 2 ≤ C0 * (N : ℝ) ^ (-κ) := by
    have hm := hmass L
    have hHl : Hl = Hlow b L σ₀ := rfl
    have hW : ∑ h ∈ Hl, ‖c h‖ ^ 2 = ∑ h ∈ Hlow b L σ₀, W b α L h := by rw [hHl]; rfl
    rw [hW]
    refine hm.trans (mul_le_mul_of_nonneg_left ?_ hC0.le)
    have : (N : ℝ) ≤ (b : ℝ) ^ L := by
      have : (P : ℝ) = (b : ℝ) ^ L := by simp only [P]; push_cast; rfl
      linarith
    exact Real.rpow_le_rpow_of_nonpos hNpos this (by linarith)
  have hFl : ∑ n ∈ Finset.Icc 1 N, ‖Fl n‖ ^ 2 ≤ (b : ℝ) * C0 * (N : ℝ) ^ (1 - κ) := by
    refine h2.trans ?_
    have hsum0 : 0 ≤ ∑ h ∈ Hl, ‖c h‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    calc (P : ℝ) * ∑ h ∈ Hl, ‖c h‖ ^ 2 ≤ ((b : ℝ) * (N : ℝ)) * (C0 * (N : ℝ) ^ (-κ)) :=
          mul_le_mul hPbNR h3 hsum0 (by positivity)
      _ = (b : ℝ) * C0 * ((N : ℝ) * (N : ℝ) ^ (-κ)) := by ring
      _ = (b : ℝ) * C0 * (N : ℝ) ^ (1 - κ) := by
          rw [Real.rpow_sub hNpos, Real.rpow_one, Real.rpow_neg hNpos.le, div_eq_mul_inv]
  have hsqrt : Real.sqrt (N : ℝ) * Real.sqrt (∑ n ∈ Finset.Icc 1 N, ‖Fl n‖ ^ 2) ≤
      Real.sqrt ((b : ℝ) * C0) * (N : ℝ) ^ (1 - κ / 2) := by
    calc Real.sqrt (N : ℝ) * Real.sqrt (∑ n ∈ Finset.Icc 1 N, ‖Fl n‖ ^ 2)
        ≤ Real.sqrt (N : ℝ) * Real.sqrt ((b : ℝ) * C0 * (N : ℝ) ^ (1 - κ)) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hFl) (Real.sqrt_nonneg _)
      _ = Real.sqrt ((b : ℝ) * C0) * Real.sqrt ((N : ℝ) * (N : ℝ) ^ (1 - κ)) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hNpos.le]; ring
      _ = Real.sqrt ((b : ℝ) * C0) * (N : ℝ) ^ (1 - κ / 2) := by
          congr 1
          rw [show (N : ℝ) * (N : ℝ) ^ (1 - κ) = (N : ℝ) ^ (1 + (1 - κ)) by
            rw [Real.rpow_add hNpos, Real.rpow_one]]
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hNpos.le]
          ring_nf
  have hlog3 := one_add_log_cube_le hN1 hκ
  have hlog0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
  calc ∑ q ∈ Finset.Icc 1 (Nat.floor ((N : ℝ) ^ θ)),
        maxAPMod N q (sumAP (stdWeightVal f) Fl)
      ≤ 2 * (1 + Real.log (N : ℝ)) ^ 3 * Real.sqrt (N : ℝ) *
          Real.sqrt (∑ n ∈ Finset.Icc 1 N, ‖Fl n‖ ^ 2) := h1
    _ = 2 * (1 + Real.log (N : ℝ)) ^ 3 *
          (Real.sqrt (N : ℝ) * Real.sqrt (∑ n ∈ Finset.Icc 1 N, ‖Fl n‖ ^ 2)) := by ring
    _ ≤ 2 * ((1 + 12 / κ) ^ 3 * (N : ℝ) ^ (κ / 4)) *
          (Real.sqrt ((b : ℝ) * C0) * (N : ℝ) ^ (1 - κ / 2)) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hlog3 (by norm_num)) hsqrt
          (by positivity) (by positivity)
    _ = K0 * ((N : ℝ) ^ (κ / 4) * (N : ℝ) ^ (1 - κ / 2)) := by simp only [K0]; ring
    _ = K0 * (N : ℝ) ^ (1 - κ / 4) := by
        rw [← Real.rpow_add hNpos]; ring_nf
    _ ≤ (K0 + 1) * (N : ℝ) ^ (1 - κ / 4) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)


/-! ### 9. Shifted block-base Thue–Morse: discharge of `Hyp_LowHeight_ShiftedTM` -/

lemma tm_angle_ok {M : ℕ} (hM : 1 ≤ M) :
    ∀ n : ℤ, (((2 ^ M : ℕ) : ℝ) - 1) * (1 / 2 : ℝ) ≠ n := by
  intro n hn
  have h1 : ((2 : ℤ) ^ M : ℤ) = 2 * n + 1 := by
    have : ((2 : ℝ) ^ M) = 2 * (n : ℝ) + 1 := by push_cast at hn; linarith
    exact_mod_cast this
  have h2 : (2 : ℤ) ∣ (2 : ℤ) ^ M := dvd_pow_self 2 (by omega)
  rw [h1] at h2
  omega

lemma dnint_le_abs_sub_int (x : ℝ) (z : ℤ) : dnint x ≤ |x - z| := round_le x z

/-- Low-height DFT mass of the shifted block-base Thue–Morse weight. -/
theorem tm_mass {M r₀ : ℕ} (hM : 1 ≤ M) (hr₀ : r₀ < M) {σ₂ : ℝ} (hσ0 : 0 ≤ σ₂) (hσ : σ₂ < 1 / 2) :
    ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ ∀ L : ℕ,
      ∑ h ∈ (Finset.range (2 ^ r₀ * (2 ^ M) ^ L)).filter (fun (h : ℕ) =>
          ¬ heightAtLeast ((2 ^ r₀ * (2 ^ M) ^ L : ℕ) : ℝ) ((h : ℝ) / ((2 ^ r₀ * (2 ^ M) ^ L : ℕ) : ℝ))
            (((2 ^ r₀ * (2 ^ M) ^ L : ℕ) : ℝ) ^ σ₂)),
        ‖dft (2 ^ r₀ * (2 ^ M) ^ L) (shiftedBlockTM M r₀) h‖ ^ 2 ≤
        C * (((2 ^ M : ℕ) : ℝ) ^ L) ^ (-κ) := by
  set B := 2 ^ M with hB
  set Q := 2 ^ r₀ with hQ
  have hB2 : 2 ≤ B := by
    simp only [hB]
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ M := Nat.pow_le_pow_right (by norm_num) hM
  have hQB : Q ≤ B := Nat.pow_le_pow_right (by norm_num) hr₀.le
  have hQpos : 0 < Q := by positivity
  obtain ⟨C0, κ, hC0, hκ, hgen⟩ := lowHeight_mass_gen hB2 (tm_angle_ok hM) hσ0 hσ 1
  refine ⟨(Q : ℝ) * C0, κ, by positivity, hκ, fun L => ?_⟩
  set D := B ^ L with hD
  have hDpos : 0 < D := by positivity
  set P := Q * D with hP
  set T : ℝ := ((P : ℕ) : ℝ) ^ σ₂ with hTdef
  have hBR : (2 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB2
  have hBpos : (0 : ℝ) < (B : ℝ) := by linarith
  have hB1R : (1 : ℝ) ≤ (B : ℝ) := by linarith
  -- threshold comparison
  have hT : T ≤ (B : ℝ) ^ (⌈σ₂ * (L : ℝ)⌉₊ + 1) := by
    have hPle : (P : ℝ) ≤ (B : ℝ) ^ (L + 1) := by
      have : P ≤ B ^ (L + 1) := by
        simp only [hP, hD]; rw [pow_succ, mul_comm (B ^ L)]
        exact Nat.mul_le_mul_right _ hQB
      exact_mod_cast this
    calc T ≤ ((B : ℝ) ^ (L + 1)) ^ σ₂ := Real.rpow_le_rpow (by positivity) hPle hσ0
      _ = (B : ℝ) ^ (σ₂ * ((L : ℝ) + 1)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hBpos.le]; push_cast; ring_nf
      _ ≤ (B : ℝ) ^ ((⌈σ₂ * (L : ℝ)⌉₊ + 1 : ℕ) : ℝ) := by
          apply Real.rpow_le_rpow_of_exponent_le hB1R
          have := Nat.le_ceil (σ₂ * (L : ℝ))
          push_cast; nlinarith
      _ = (B : ℝ) ^ (⌈σ₂ * (L : ℝ)⌉₊ + 1) := Real.rpow_natCast _ _
  have hmass := hgen L T hT
  -- pointwise: low height at scale P ⇒ residue mod D has a witness at scale D
  have hfac : ∀ h ∈ (Finset.range P).filter (fun (h : ℕ) =>
        ¬ heightAtLeast ((P : ℕ) : ℝ) ((h : ℝ) / ((P : ℕ) : ℝ)) (((P : ℕ) : ℝ) ^ σ₂)),
      ‖dft P (shiftedBlockTM M r₀) h‖ ^ 2 ≤
        (if h % D ∈ HT B L T then W B (1 / 2) L (h % D) else 0) := by
    intro h hh
    simp only [Finset.mem_filter, Finset.mem_range] at hh
    obtain ⟨hhP, hnot⟩ := hh
    unfold heightAtLeast at hnot
    push Not at hnot
    obtain ⟨j, hj1, hjw⟩ := hnot
    have hdecomp : h = h / D * D + h % D := (Nat.div_add_mod' h D).symm
    have hdft : dft P (shiftedBlockTM M r₀) h =
        dft D (fun m => ((-1 : ℂ)) ^ (digitSum B m)) (h % D) *
          Phi Q (-((h / D * D + h % D : ℕ) : ℝ) / ((Q * D : ℕ) : ℝ)) := by
      have := shiftedBlock_dft_eq Q D (fun m => ((-1 : ℂ)) ^ (digitSum B m)) hQpos hDpos
        (h / D) (h % D)
      rw [← hdecomp] at this ⊢
      exact this
    have hG : dft D (fun m => ((-1 : ℂ)) ^ (digitSum B m)) (h % D) =
        dft (B ^ L) (fun m => SpecB7LargeBase.e ((1 / 2 : ℝ) * (digitSum B m : ℝ))) (h % D) := by
      unfold dft; congr 1
      exact Finset.sum_congr rfl fun m _ => by dsimp only; rw [neg_one_pow_eq_spec_e]
    have hmem : h % D ∈ HT B L T := by
      simp only [HT, Finset.mem_filter, Finset.mem_range]
      refine ⟨Nat.mod_lt _ hDpos, j, hj1, ?_⟩
      have hPpos : (0 : ℝ) < (P : ℝ) := by positivity
      have hDposR : (0 : ℝ) < ((B ^ L : ℕ) : ℝ) := by positivity
      obtain ⟨q0, hq0⟩ : ∃ q0 : ℕ, q0 = h / D := ⟨_, rfl⟩
      obtain ⟨v0, hv0⟩ : ∃ v0 : ℕ, v0 = h % D := ⟨_, rfl⟩
      set a : ℤ := round ((j : ℝ) * ((h : ℝ) / (P : ℝ)))
      set z : ℤ := a * (Q : ℤ) - (j : ℤ) * (q0 : ℤ)
      have hzR : (z : ℝ) = (a : ℝ) * (Q : ℝ) - (j : ℝ) * (q0 : ℝ) := by simp only [z]; push_cast; ring
      have hkey : ((B ^ L : ℕ) : ℝ) * dnint ((j : ℝ) * (((h % D : ℕ) : ℝ) / ((B ^ L : ℕ) : ℝ))) ≤
          (P : ℝ) * dnint ((j : ℝ) * ((h : ℝ) / (P : ℝ))) := by
        rw [← hv0]
        have h1 := dnint_le_abs_sub_int ((j : ℝ) * ((v0 : ℝ) / ((B ^ L : ℕ) : ℝ))) z
        have hhR : (h : ℝ) = (q0 : ℝ) * (D : ℝ) + (v0 : ℝ) := by
          rw [hq0, hv0]; exact_mod_cast hdecomp
        have hPR : (P : ℝ) = (Q : ℝ) * (D : ℝ) := by simp only [hP]; push_cast; ring
        have hDR : ((B ^ L : ℕ) : ℝ) = (D : ℝ) := rfl
        have hDpos' : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hDpos
        have hQD : (0 : ℝ) < (Q : ℝ) * (D : ℝ) := by positivity
        have heq : ((B ^ L : ℕ) : ℝ) * |(j : ℝ) * ((v0 : ℝ) / ((B ^ L : ℕ) : ℝ)) - (z : ℝ)| =
            (P : ℝ) * |(j : ℝ) * ((h : ℝ) / (P : ℝ)) - (a : ℝ)| := by
          rw [hDR, hPR, ← abs_of_pos hDpos', ← abs_mul, abs_of_pos hDpos', ← abs_of_pos hQD,
            ← abs_mul, abs_of_pos hQD]
          congr 1
          rw [hzR, hhR]
          have hD0 : (D : ℝ) ≠ 0 := ne_of_gt hDpos'
          have hQ0 : (Q : ℝ) ≠ 0 := by positivity
          field_simp
          ring
        calc ((B ^ L : ℕ) : ℝ) * dnint ((j : ℝ) * ((v0 : ℝ) / ((B ^ L : ℕ) : ℝ)))
            ≤ ((B ^ L : ℕ) : ℝ) * |(j : ℝ) * ((v0 : ℝ) / ((B ^ L : ℕ) : ℝ)) - (z : ℝ)| :=
              mul_le_mul_of_nonneg_left h1 hDposR.le
          _ = (P : ℝ) * dnint ((j : ℝ) * ((h : ℝ) / (P : ℝ))) := by rw [heq]; rfl
      linarith
    rw [if_pos hmem, hdft, hG, norm_mul]
    unfold W
    have hPhi : ‖Phi Q (-((h / D * D + h % D : ℕ) : ℝ) / ((Q * D : ℕ) : ℝ))‖ ≤ 1 :=
      norm_Phi_le_one Q hQpos _
    have h0 := norm_nonneg (dft (B ^ L) (fun m => SpecB7LargeBase.e ((1 / 2 : ℝ) * (digitSum B m : ℝ))) (h % D))
    have h0' := norm_nonneg (Phi Q (-((h / D * D + h % D : ℕ) : ℝ) / ((Q * D : ℕ) : ℝ)))
    rw [mul_pow]
    calc _ ≤ ‖dft (B ^ L) (fun m => SpecB7LargeBase.e ((1 / 2 : ℝ) * (digitSum B m : ℝ))) (h % D)‖ ^ 2 * 1 := by
          apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
          nlinarith
      _ = _ := mul_one _
  have hite0 : ∀ h, 0 ≤ (if h % D ∈ HT B L T then W B (1 / 2) L (h % D) else 0) := by
    intro h; split_ifs
    · exact sq_nonneg _
    · exact le_rfl
  calc _ ≤ ∑ h ∈ (Finset.range P).filter (fun (h : ℕ) =>
            ¬ heightAtLeast ((P : ℕ) : ℝ) ((h : ℝ) / ((P : ℕ) : ℝ)) (((P : ℕ) : ℝ) ^ σ₂)),
          (if h % D ∈ HT B L T then W B (1 / 2) L (h % D) else 0) := Finset.sum_le_sum hfac
    _ ≤ ∑ h ∈ Finset.range P, (if h % D ∈ HT B L T then W B (1 / 2) L (h % D) else 0) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun h _ _ => hite0 h
    _ = ∑ v ∈ Finset.range Q, ∑ u ∈ Finset.range D,
          (if (u + D * v) % D ∈ HT B L T then W B (1 / 2) L ((u + D * v) % D) else 0) := by
        rw [hP, mul_comm Q D]; exact sum_range_mul_decomp_real D Q _
    _ = ∑ v ∈ Finset.range Q, ∑ u ∈ HT B L T, W B (1 / 2) L u := by
        refine Finset.sum_congr rfl fun v _ => ?_
        have hsub : HT B L T ⊆ Finset.range D := Finset.filter_subset _ _
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.range D) (fun u => u ∈ HT B L T)]
        have hf : (Finset.range D).filter (fun u => u ∈ HT B L T) = HT B L T := by
          ext u; simp only [Finset.mem_filter, Finset.mem_range]
          exact ⟨fun h => h.2, fun h => ⟨Finset.mem_range.mp (hsub h), h⟩⟩
        rw [hf]
        have h1 : ∀ u ∈ HT B L T, (if (u + D * v) % D ∈ HT B L T then
            W B (1 / 2) L ((u + D * v) % D) else 0) = W B (1 / 2) L u := by
          intro u hu
          have hu' : u < D := Finset.mem_range.mp (hsub hu)
          have : (u + D * v) % D = u := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu']
          rw [this, if_pos hu]
        have h2 : ∀ u ∈ (Finset.range D).filter (fun u => ¬ u ∈ HT B L T),
            (if (u + D * v) % D ∈ HT B L T then W B (1 / 2) L ((u + D * v) % D) else 0) = 0 := by
          intro u hu
          simp only [Finset.mem_filter, Finset.mem_range] at hu
          have : (u + D * v) % D = u := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu.1]
          rw [this, if_neg hu.2]
        rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_const_zero, add_zero]
    _ = (Q : ℝ) * ∑ u ∈ HT B L T, W B (1 / 2) L u := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ (Q : ℝ) * (C0 * ((B : ℝ) ^ L) ^ (-κ)) := mul_le_mul_of_nonneg_left hmass (by positivity)
    _ = (Q : ℝ) * C0 * ((B : ℝ) ^ L) ^ (-κ) := by ring


/-- **`Hyp_LowHeight_ShiftedTM` holds unconditionally** for `0 < θ ≤ 1/2` and `0 ≤ σ₂ < 1/2`. -/
theorem hyp_lowHeight_shiftedTM {θ σ₂ : ℝ} (hθ0 : 0 < θ) (hθ : θ ≤ 1 / 2)
    (hσ0 : 0 ≤ σ₂) (hσ : σ₂ < 1 / 2) : Hyp_LowHeight_ShiftedTM θ σ₂ := by
  intro f M r₀ hM hr₀
  obtain ⟨C0, κ, hC0, hκ, hmass⟩ := tm_mass hM hr₀ hσ0 hσ
  set B := 2 ^ M with hB
  set Q := 2 ^ r₀ with hQ
  have hB2 : 2 ≤ B := by
    simp only [hB]
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ M := Nat.pow_le_pow_right (by norm_num) hM
  have hQB : Q ≤ B := Nat.pow_le_pow_right (by norm_num) hr₀.le
  have hBR : (2 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB2
  set K0 := 2 * Real.sqrt ((B : ℝ) * (B : ℝ) * C0) * (1 + 12 / κ) ^ 3
  refine ⟨κ / 4, by positivity, K0 + 1, by positivity, ?_⟩
  intro N hN
  simp only
  set L := Nat.ceil (Real.log (N : ℝ) / Real.log (B : ℝ)) with hLdef
  set P := Q * B ^ L
  set Hl : Finset ℕ := (Finset.range P).filter (fun (h : ℕ) =>
    ¬ heightAtLeast (P : ℝ) ((h : ℝ) / (P : ℝ)) ((P : ℝ) ^ σ₂))
  set c : ℕ → ℂ := fun h => dft P (shiftedBlockTM M r₀) h
  set Fl : ℕ → ℂ := fun n => ∑ h ∈ Hl, c h * SpecB7LargeBase.e ((h : ℝ) * (n : ℝ) / (P : ℝ))
  have hNR : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by linarith
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hLclog : L = Nat.clog B N := ceil_log_div_eq_clog B N hB2 hN
  have hNBL : N ≤ B ^ L := by rw [hLclog]; exact Nat.le_pow_clog (by omega) N
  have hBLbN : B ^ L ≤ B * N := by
    have hL1 : 1 ≤ L := by rw [hLclog]; exact Nat.clog_pos (by omega) (by omega)
    have h1 := Nat.pow_pred_clog_lt_self B (show 1 < N by omega)
    rw [← hLclog] at h1
    calc B ^ L = B * B ^ (L - 1) := by rw [← pow_succ']; congr 1; omega
      _ ≤ B * N := Nat.mul_le_mul_left _ h1.le
  have hQpos : 0 < Q := by positivity
  have hNP : N ≤ P := le_trans hNBL (Nat.le_mul_of_pos_left _ hQpos)
  have hPbN : P ≤ B * B * N := by
    calc P = Q * B ^ L := rfl
      _ ≤ B * (B * N) := Nat.mul_le_mul hQB hBLbN
      _ = B * B * N := by ring
  have hP1 : 1 ≤ P := le_trans (by omega) hNP
  have hPbNR : (P : ℝ) ≤ (B : ℝ) * (B : ℝ) * (N : ℝ) := by exact_mod_cast hPbN
  have hQ : ((Nat.floor ((N : ℝ) ^ θ) : ℕ) : ℝ) ≤ Real.sqrt (N : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    calc ((Nat.floor ((N : ℝ) ^ θ) : ℕ) : ℝ) ≤ (N : ℝ) ^ θ := Nat.floor_le (by positivity)
      _ ≤ (N : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have hodd : ∑ q ∈ (Finset.Icc 1 (Nat.floor ((N : ℝ) ^ θ))).filter (fun q => Odd q),
        maxAPMod N q (sumAP (stdWeightVal f) Fl) ≤
      ∑ q ∈ Finset.Icc 1 (Nat.floor ((N : ℝ) ^ θ)), maxAPMod N q (sumAP (stdWeightVal f) Fl) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun q _ _ => maxAPMod_nonneg _ _ _
  have h1 := crt_l2_ap_bound f Fl hN hQ
  have hSsub : Hl ⊆ Finset.range P := Finset.filter_subset _ _
  have h2 := parseval_subset_l2 hP1 hNP Hl hSsub c
  have h3 : ∑ h ∈ Hl, ‖c h‖ ^ 2 ≤ C0 * (N : ℝ) ^ (-κ) := by
    have hm := hmass L
    refine hm.trans (mul_le_mul_of_nonneg_left ?_ hC0.le)
    have : (N : ℝ) ≤ ((2 ^ M : ℕ) : ℝ) ^ L := by
      have : (N : ℝ) ≤ ((B ^ L : ℕ) : ℝ) := by exact_mod_cast hNBL
      simpa [hB] using this
    exact Real.rpow_le_rpow_of_nonpos hNpos this (by linarith)
  have hFl : ∑ n ∈ Finset.Icc 1 N, ‖Fl n‖ ^ 2 ≤ (B : ℝ) * (B : ℝ) * C0 * (N : ℝ) ^ (1 - κ) := by
    refine h2.trans ?_
    have hsum0 : 0 ≤ ∑ h ∈ Hl, ‖c h‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    calc (P : ℝ) * ∑ h ∈ Hl, ‖c h‖ ^ 2 ≤ ((B : ℝ) * (B : ℝ) * (N : ℝ)) * (C0 * (N : ℝ) ^ (-κ)) :=
          mul_le_mul hPbNR h3 hsum0 (by positivity)
      _ = (B : ℝ) * (B : ℝ) * C0 * ((N : ℝ) * (N : ℝ) ^ (-κ)) := by ring
      _ = (B : ℝ) * (B : ℝ) * C0 * (N : ℝ) ^ (1 - κ) := by
          rw [Real.rpow_sub hNpos, Real.rpow_one, Real.rpow_neg hNpos.le, div_eq_mul_inv]
  have hsqrt : Real.sqrt (N : ℝ) * Real.sqrt (∑ n ∈ Finset.Icc 1 N, ‖Fl n‖ ^ 2) ≤
      Real.sqrt ((B : ℝ) * (B : ℝ) * C0) * (N : ℝ) ^ (1 - κ / 2) := by
    calc Real.sqrt (N : ℝ) * Real.sqrt (∑ n ∈ Finset.Icc 1 N, ‖Fl n‖ ^ 2)
        ≤ Real.sqrt (N : ℝ) * Real.sqrt ((B : ℝ) * (B : ℝ) * C0 * (N : ℝ) ^ (1 - κ)) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hFl) (Real.sqrt_nonneg _)
      _ = Real.sqrt ((B : ℝ) * (B : ℝ) * C0) * Real.sqrt ((N : ℝ) * (N : ℝ) ^ (1 - κ)) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hNpos.le]; ring
      _ = Real.sqrt ((B : ℝ) * (B : ℝ) * C0) * (N : ℝ) ^ (1 - κ / 2) := by
          congr 1
          rw [show (N : ℝ) * (N : ℝ) ^ (1 - κ) = (N : ℝ) ^ (1 + (1 - κ)) by
            rw [Real.rpow_add hNpos, Real.rpow_one]]
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hNpos.le]
          ring_nf
  have hlog3 := one_add_log_cube_le hN1 hκ
  have hlog0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
  refine hodd.trans ?_
  calc ∑ q ∈ Finset.Icc 1 (Nat.floor ((N : ℝ) ^ θ)),
        maxAPMod N q (sumAP (stdWeightVal f) Fl)
      ≤ 2 * (1 + Real.log (N : ℝ)) ^ 3 * Real.sqrt (N : ℝ) *
          Real.sqrt (∑ n ∈ Finset.Icc 1 N, ‖Fl n‖ ^ 2) := h1
    _ = 2 * (1 + Real.log (N : ℝ)) ^ 3 *
          (Real.sqrt (N : ℝ) * Real.sqrt (∑ n ∈ Finset.Icc 1 N, ‖Fl n‖ ^ 2)) := by ring
    _ ≤ 2 * ((1 + 12 / κ) ^ 3 * (N : ℝ) ^ (κ / 4)) *
          (Real.sqrt ((B : ℝ) * (B : ℝ) * C0) * (N : ℝ) ^ (1 - κ / 2)) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hlog3 (by norm_num)) hsqrt
          (by positivity) (by positivity)
    _ = K0 * ((N : ℝ) ^ (κ / 4) * (N : ℝ) ^ (1 - κ / 2)) := by simp only [K0]; ring
    _ = K0 * (N : ℝ) ^ (1 - κ / 4) := by
        rw [← Real.rpow_add hNpos]; ring_nf
    _ ≤ (K0 + 1) * (N : ℝ) ^ (1 - κ / 4) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end B7LowHeight

namespace B7LowHeight

open B7LargeBaseWire SpecB7LargeBase B7WireCore

/-- **Spec 6 (`cor:large-base-full`(a), large-base clause) from `RedM.WeilKloosterman` alone.**
The low-height residual is discharged by `hyp_lowHeight_sumOfDigits` at `σ₀ = 1/4`. -/
theorem spec6_of_weil
    (hW : DigitSums.H1.RedM.WeilKloosterman)
    (θ ε : ℝ) (hθ : 1 / 3 < θ ∧ θ < 4 / 9)
    (hε : 0 < ε ∧ ε < min (4 / 9 - θ) (1 / 10)) :
    ∃ (δ₀ : ℝ) (hδ₀ : 0 < δ₀), ∀ (f : ArithWeight) (b : ℕ) (hb : 2 ≤ b)
      (hbig : Real.exp (Cstar b / δ₀) < (b : ℝ))
      (α : ℝ) (hα : ∀ n : ℤ, ((b : ℝ) - 1) * α ≠ n),
      Spec_cor_large_base_full_a stdWeightVal f θ ε δ₀ α hθ hε hδ₀ b hb hbig hα :=
  spec6_of_weil_and_low_height hW θ ε (1 / 4) hθ hε ⟨by norm_num, by norm_num⟩
    (hyp_lowHeight_sumOfDigits (by linarith [hθ.1]) (by linarith [hθ.2]) (by norm_num) (by norm_num))

/-- **Spec 2 (`cor:small-base-smooth-middle`(a), `F_{M,r₀}` clause) from `RedM.WeilKloosterman`
alone.** The low-height residual is discharged by `hyp_lowHeight_shiftedTM`. -/
theorem spec2_of_weil
    (hW : DigitSums.H1.RedM.WeilKloosterman)
    (ε θ σ₂ : ℝ) (hε : 0 < ε ∧ ε < 1 / 100)
    (hθ : 1 / 3 < θ ∧ θ < 4 / 9 - ε)
    (hσ₂ : 0 < σ₂ ∧ σ₂ < 1 / 2) :
    ∃ (δ₀ : ℝ) (hδ₀ : 0 < δ₀), ∀ (f : ArithWeight) (M r₀ : ℕ) (hM : 1 ≤ M) (hr₀ : r₀ < M)
      (hCstar : Cstar (2 ^ M) / ((M : ℝ) * Real.log 2) < δ₀),
      Spec_cor_small_base_smooth_middle_a_thue_morse stdWeightVal f ε θ σ₂ δ₀
        hε hθ hσ₂ hδ₀ M r₀ hM hr₀ hCstar :=
  spec2_of_weil_and_low_height hW ε θ σ₂ hε hθ hσ₂
    (hyp_lowHeight_shiftedTM (by linarith [hθ.1]) (by linarith [hθ.2, hε.1]) hσ₂.1.le hσ₂.2)

end B7LowHeight

#print axioms B7LowHeight.lowHeight_mass
#print axioms B7LowHeight.hyp_lowHeight_sumOfDigits
#print axioms B7LowHeight.spec6_of_weil
#print axioms B7LowHeight.hyp_lowHeight_shiftedTM
#print axioms B7LowHeight.spec2_of_weil
