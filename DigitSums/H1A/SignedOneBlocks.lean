import Mathlib
import DigitSums.H1A.SignedOneChar
import DigitSums.H1A.SignedOneLocal
import DigitSums.H1A.SignedOneContour
import DigitSums.H1A.SignedOneMellin
/-!
# One character: the deformed contour and the local zero-free widths (`SignedOneBlocks`)

v4.3 ll. 1073–1084 for one character `χ` modulo `2^k`.  For block `k` (`t_k = -N + k`) the width
`d_k = 1 - max(3/4, sup {Re ρ : g_χ(ρ) = 0, Re ρ ≥ 3/4, |Im ρ - t_k| ≤ 4})` and the contour is
deformed to `Re s = 1 + δ - d_k/2`, `δ = 1/log x`.

`char_contour_bound`:
`‖Σ_n χ(n) μ(n) trap(n)‖ ≤ (2π)⁻¹ [ (1 + log x) 8 b^{c+1}/(hN) + (5/4) A (b-a) Σ_k x^{-3d_k/8}
   + 2 E ]`, with explicit `A`, `E`.
-/

namespace SignedOne

open Complex Set
open scoped Classical

noncomputable section

variable {k : ℕ}

/-- The zero set governing block `j`. -/
def zset (χ : DirichletCharacter ℂ (2 ^ k)) (t : ℝ) : Set ℝ :=
  insert (3 / 4) {u | ∃ ρ : ℂ, gχ χ ρ = 0 ∧ 3 / 4 ≤ ρ.re ∧ |ρ.im - t| ≤ 4 ∧ u = ρ.re}

/-- Local zero-free width. -/
def dk (χ : DirichletCharacter ℂ (2 ^ k)) (t : ℝ) : ℝ := 1 - sSup (zset χ t)

lemma zset_bdd (hk : 1 ≤ k) (χ : DirichletCharacter ℂ (2 ^ k)) (t : ℝ) :
    BddAbove (zset χ t) := by
  refine ⟨1, fun u hu => ?_⟩
  rcases hu with rfl | ⟨ρ, h0, h1, _, rfl⟩
  · norm_num
  · exact (gχ_zero hk χ h0 (by linarith)).1.le

lemma dk_le (hk : 1 ≤ k) (χ : DirichletCharacter ℂ (2 ^ k)) (t : ℝ) : dk χ t ≤ 1 / 4 := by
  have := le_csSup (zset_bdd hk χ t) (mem_insert _ _)
  unfold dk; linarith

lemma dk_nonneg (hk : 1 ≤ k) (χ : DirichletCharacter ℂ (2 ^ k)) (t : ℝ) : 0 ≤ dk χ t := by
  have : sSup (zset χ t) ≤ 1 := csSup_le (insert_nonempty _ _) fun u hu => by
    rcases hu with rfl | ⟨ρ, h0, h1, _, rfl⟩
    · norm_num
    · exact (gχ_zero hk χ h0 (by linarith)).1.le
  unfold dk; linarith

lemma dk_zf (hk : 1 ≤ k) (χ : DirichletCharacter ℂ (2 ^ k)) (t : ℝ) :
    ∀ ρ : ℂ, gχ χ ρ = 0 → 3 / 4 ≤ ρ.re → |ρ.im - t| ≤ 4 → ρ.re ≤ 1 - dk χ t := by
  intro ρ h0 h1 h2
  have := le_csSup (zset_bdd hk χ t) (mem_insert_of_mem _ ⟨ρ, h0, h1, h2, rfl⟩)
  unfold dk; linarith

/-- The integrand. -/
def Φχ (Nf : ℂ → ℂ) (χ : DirichletCharacter ℂ (2 ^ k)) (a b h : ℝ) (s : ℂ) : ℂ :=
  Wc a b h s * (Nf s * (Fχ χ s / gχ χ s))

/-- `‖W(s)‖ ≤ 4e (b - a) x^{-r}` for `Re s = 1 + δ - r`, `x ≤ a ≤ b ≤ 2x`, `x^δ = e`. -/
lemma Wc_norm_le_strip {a b h x δ : ℝ} (ha : 0 < a) (hh : 0 < h) (hab : a + 2 * h ≤ b)
    (hxa : x ≤ a) (hbx : b ≤ 2 * x) (hx : 1 ≤ x) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hxδ : x ^ δ = Real.exp 1) {s : ℂ} (hs : 0 < s.re) (hs1 : s.re ≤ 1 + δ) :
    ‖Wc a b h s‖ ≤ 4 * Real.exp 1 * (b - a) * x ^ (-(1 + δ - s.re)) := by
  refine le_trans (Wc_norm_le_trivial ha hh hab hs) ?_
  have hx0 : 0 < x := by linarith
  have hkey : ∀ y : ℝ, x ≤ y → y ≤ 2 * x → y ^ (s.re - 1) ≤ 2 * x ^ (s.re - 1) := by
    intro y hy1 hy2
    rcases le_or_gt (s.re - 1) 0 with he | he
    · have := Real.rpow_le_rpow_of_nonpos hx0 hy1 he
      have : 0 ≤ x ^ (s.re - 1) := by positivity
      linarith
    · calc y ^ (s.re - 1) ≤ (2 * x) ^ (s.re - 1) := Real.rpow_le_rpow (by linarith) hy2 he.le
        _ = 2 ^ (s.re - 1) * x ^ (s.re - 1) := Real.mul_rpow (by norm_num) hx0.le
        _ ≤ 2 * x ^ (s.re - 1) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            calc (2 : ℝ) ^ (s.re - 1) ≤ 2 ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
              _ = 2 := Real.rpow_one 2
  have h1 := hkey a hxa (by linarith)
  have h2 := hkey b (by linarith) hbx
  have hxs : x ^ (s.re - 1) = Real.exp 1 * x ^ (-(1 + δ - s.re)) := by
    rw [← hxδ, ← Real.rpow_add hx0]; ring_nf
  have hba : 0 ≤ b - a := by linarith
  calc (b - a) * (a ^ (s.re - 1) + b ^ (s.re - 1)) ≤ (b - a) * (4 * x ^ (s.re - 1)) := by
        apply mul_le_mul_of_nonneg_left _ hba; linarith
    _ = _ := by rw [hxs]; ring

/-- Truncation of a vertical integral. -/
lemma tail_trunc {f : ℝ → ℂ} {K : ℝ} (hf : MeasureTheory.Integrable f) (hK : 0 ≤ K)
    (hb : ∀ y, ‖f y‖ ≤ K * (1 + y ^ 2)⁻¹) {N : ℝ} (hN : 0 < N) :
    ‖(∫ y, f y) - ∫ y in (-N)..N, f y‖ ≤ 2 * K / N := by
  have hmeas : MeasurableSet (Ioc (-N) N) := measurableSet_Ioc
  rw [intervalIntegral.integral_of_le (by linarith), ← MeasureTheory.integral_add_compl hmeas hf,
    add_sub_cancel_left]
  have hg : MeasureTheory.Integrable (fun y : ℝ => K * (1 + y ^ 2)⁻¹) :=
    integrable_inv_one_add_sq.const_mul K
  refine le_trans (MeasureTheory.norm_integral_le_of_norm_le hg.integrableOn
      (MeasureTheory.ae_restrict_of_ae (Filter.Eventually.of_forall hb))) ?_
  · have htot := MeasureTheory.integral_add_compl hmeas hg
    have huniv : ∫ y : ℝ, K * (1 + y ^ 2)⁻¹ = K * Real.pi := by
      rw [MeasureTheory.integral_const_mul, integral_univ_inv_one_add_sq]
    rw [huniv] at htot
    have hIoc : ∫ y in Ioc (-N) N, K * (1 + y ^ 2)⁻¹ = K * (2 * Real.arctan N) := by
      rw [← intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_const_mul]
      have := integral_inv_one_add_sq (a := -N) (b := N)
      rw [this, Real.arctan_neg]; ring
    have harc : Real.pi - 2 * Real.arctan N ≤ 2 / N := by
      have h1 := Real.arctan_inv_of_pos hN
      have h2 := Real.arctan_le_self (inv_nonneg.mpr hN.le)
      rw [h1] at h2
      rw [inv_eq_one_div] at h2
      have : 2 / N = 2 * (1 / N) := by ring
      linarith
    have : ∫ y in (Ioc (-N) N)ᶜ, K * (1 + y ^ 2)⁻¹ = K * (Real.pi - 2 * Real.arctan N) := by
      rw [hIoc] at htot; linarith
    rw [this]
    calc K * (Real.pi - 2 * Real.arctan N) ≤ K * (2 / N) := mul_le_mul_of_nonneg_left harc hK
      _ = 2 * K / N := by ring

/-! ## Constants -/

def δx (x : ℝ) : ℝ := 1 / Real.log x
def Λk (k N : ℕ) : ℝ := Real.log ((2 : ℝ) ^ k * ((N : ℝ) + 6))
def C0k (k N : ℕ) (x : ℝ) : ℝ :=
  3 * Real.log (8 / δx x ^ 2) + 2 * Real.log (4 * (Λk k N + 4)) + 2

lemma Λk_nonneg (k N : ℕ) : 0 ≤ Λk k N := by
  unfold Λk; apply Real.log_nonneg
  have : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  nlinarith

lemma tb_abs_le {N j : ℕ} (hj : j ≤ 2 * N) : |tb N j| ≤ N := by
  unfold tb; rw [abs_le]
  have : (j : ℝ) ≤ 2 * N := by exact_mod_cast hj
  constructor <;> linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]

lemma δx_facts {x : ℝ} (hx : Real.exp 8 ≤ x) :
    0 < δx x ∧ δx x ≤ 1 / 8 ∧ 1 ≤ x ∧ x ^ δx x = Real.exp 1 ∧ 8 ≤ Real.log x := by
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 8) hx
  have hl : 8 ≤ Real.log x := by rw [Real.le_log_iff_exp_le hx0]; exact hx
  refine ⟨by unfold δx; positivity, ?_, ?_, ?_, hl⟩
  · unfold δx; rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  · have := Real.add_one_le_exp 8; linarith
  · unfold δx; rw [Real.rpow_def_of_pos hx0]; congr 1; field_simp

lemma Φχ_differentiableAt {Nf : ℂ → ℂ} (χ : DirichletCharacter ℂ (2 ^ k)) {a b h : ℝ} (ha : 0 < a)
    (hh : 0 < h) (hab : a + 2 * h ≤ b) {s : ℂ} (hs : 1 / 2 < s.re) (hg : gχ χ s ≠ 0)
    (hNf : DifferentiableAt ℂ Nf s) :
    DifferentiableAt ℂ (Φχ Nf χ a b h) s := by
  have hopen : IsOpen {z : ℂ | 1 / 2 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hopen0 : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hmem0 : s ∈ {z : ℂ | 0 < z.re} := by show 0 < s.re; linarith
  have hmem : s ∈ {z : ℂ | 1 / 2 < z.re} := hs
  have hW : DifferentiableAt ℂ (Wc a b h) s :=
    (Wc_differentiableOn a b h ha hh hab).differentiableAt (hopen0.mem_nhds hmem0)
  have hG : DifferentiableAt ℂ (gχ χ) s :=
    (gχ_differentiableOn χ).differentiableAt (hopen.mem_nhds hmem)
  have hF : DifferentiableAt ℂ (Fχ χ) s := by
    by_cases hχ : χ = 1
    · have e : Fχ χ = fun z : ℂ => (z - 1) / (z + 1) := by funext z; rw [Fχ, if_pos hχ]
      rw [e]
      have hs1 : s + 1 ≠ 0 := by intro h0; have := congrArg re h0; simp at this; linarith
      have h1 : DifferentiableAt ℂ (fun z : ℂ => z - 1) s := differentiableAt_id.sub_const 1
      have h2 : DifferentiableAt ℂ (fun z : ℂ => z + 1) s := differentiableAt_id.add_const 1
      exact h1.div h2 hs1
    · have e : Fχ χ = fun _ : ℂ => (1 : ℂ) := by funext z; rw [Fχ, if_neg hχ]
      rw [e]; exact differentiableAt_const _
  exact hW.mul (hNf.mul (hF.div hG hg))

/-- Block-local bound for `1/g` (from `inv_bound_block`). -/
lemma block_inv (hk : 1 ≤ k) (χ : DirichletCharacter ℂ (2 ^ k)) {x : ℝ} (hx : Real.exp 8 ≤ x)
    {N j : ℕ} (hj : j < 2 * N) {s : ℂ}
    (h1 : 1 + δx x - dk χ (tb N j) / 2 ≤ s.re) (h2 : s.re ≤ 1 + δx x)
    (h3 : tb N j ≤ s.im) (h4 : s.im ≤ tb N j + 1) :
    gχ χ s ≠ 0 ∧ ‖(gχ χ s)⁻¹‖ ≤ Real.exp (C0k k N x + 4 * (1 + δx x - s.re) * Λk k N) := by
  obtain ⟨hδ, hδ8, hx1, _, hl⟩ := δx_facts hx
  have hδ1 : δx x ≤ 1 := by linarith
  have hb := inv_bound_block (g := gχ χ) (gχ_differentiableOn χ) hδ hδ8 (dk_le hk χ (tb N j))
    (Λk_nonneg k N) (Λ₀ := Real.log (4 * (Λk k N + 4))) (Λ₁ := Real.log (8 / δx x ^ 2))
    (dk_zf hk χ (tb N j))
    (fun z hz1 hz2 hzi => by
      have htb := tb_abs_le (N := N) (j := j) (by omega)
      have him : |z.im| ≤ (N : ℝ) + 2 := by
        have := abs_sub_abs_le_abs_sub z.im (tb N j)
        linarith
      have := log_gχ_le hk χ (T := (N : ℝ)) (Nat.cast_nonneg N) hz1 hz2 him
      simpa [Λk] using this)
    (fun t _ => by
      obtain ⟨_, hlow⟩ := gχ_center_lower hk χ hδ hδ1 t
      have hpos : 0 < δx x ^ 2 / 8 := by positivity
      have := Real.log_le_log hpos hlow
      rw [show 8 / δx x ^ 2 = (δx x ^ 2 / 8)⁻¹ by field_simp, Real.log_inv]
      linarith)
    h3 h4 h1 h2
  refine ⟨hb.1, le_trans hb.2 (le_of_eq ?_)⟩
  unfold C0k; ring_nf

lemma block_Φ (hk : 1 ≤ k) (χ : DirichletCharacter ℂ (2 ^ k)) {x a b h : ℝ}
    (hx : Real.exp 8 ≤ x) (hxa : x ≤ a) (hh : 0 < h) (hab : a + 2 * h ≤ b) (hbx : b ≤ 2 * x)
    {N j : ℕ} (hj : j < 2 * N) {s : ℂ}
    (h1 : 1 + δx x - dk χ (tb N j) / 2 ≤ s.re) (h2 : s.re ≤ 1 + δx x)
    (h3 : tb N j ≤ s.im) (h4 : s.im ≤ tb N j + 1) {Nf : ℂ → ℂ} {Bn : ℝ} (hNf : ‖Nf s‖ ≤ Bn) :
    gχ χ s ≠ 0 ∧ ‖Φχ Nf χ a b h s‖ ≤ 4 * Real.exp 1 * Real.exp (C0k k N x) * Bn * (b - a) *
      Real.exp (-((1 + δx x - s.re) * (Real.log x - 4 * Λk k N))) := by
  obtain ⟨hδ, hδ8, hx1, hxδ, hl⟩ := δx_facts hx
  obtain ⟨hg, hinv⟩ := block_inv hk χ hx hj h1 h2 h3 h4
  refine ⟨hg, ?_⟩
  have hd := dk_le hk χ (tb N j)
  have hre0 : 0 < s.re := by linarith
  have hx0 : 0 < x := by linarith
  have hW := Wc_norm_le_strip (by linarith) hh hab hxa hbx hx1 hδ (by linarith) hxδ hre0 h2
  have hF := Fχ_norm_le χ hre0.le
  have hxr : x ^ (-(1 + δx x - s.re)) = Real.exp (-(1 + δx x - s.re) * Real.log x) := by
    rw [Real.rpow_def_of_pos hx0]; ring_nf
  unfold Φχ
  rw [norm_mul, norm_mul, div_eq_mul_inv, norm_mul]
  have hba : 0 ≤ b - a := by linarith
  have hBn : 0 ≤ Bn := le_trans (norm_nonneg _) hNf
  calc ‖Wc a b h s‖ * (‖Nf s‖ * (‖Fχ χ s‖ * ‖(gχ χ s)⁻¹‖))
      ≤ (4 * Real.exp 1 * (b - a) * x ^ (-(1 + δx x - s.re))) *
          (Bn * (1 * Real.exp (C0k k N x + 4 * (1 + δx x - s.re) * Λk k N))) := by
        apply mul_le_mul hW (mul_le_mul hNf (mul_le_mul hF hinv (norm_nonneg _) zero_le_one)
          (by positivity) hBn) (by positivity) (by positivity)
    _ = Bn * (4 * Real.exp 1 * (b - a) * x ^ (-(1 + δx x - s.re)) *
          Real.exp (C0k k N x + 4 * (1 + δx x - s.re) * Λk k N)) := by ring
    _ = _ := by
        rw [hxr]
        have : Real.exp (-(1 + δx x - s.re) * Real.log x) *
            Real.exp (C0k k N x + 4 * (1 + δx x - s.re) * Λk k N) =
            Real.exp (C0k k N x) * Real.exp (-((1 + δx x - s.re) * (Real.log x - 4 * Λk k N))) := by
          rw [← Real.exp_add, ← Real.exp_add]; ring_nf
        calc Bn * (4 * Real.exp 1 * (b - a) * Real.exp (-(1 + δx x - s.re) * Real.log x) *
              Real.exp (C0k k N x + 4 * (1 + δx x - s.re) * Λk k N))
            = Bn * (4 * Real.exp 1 * (b - a)) * (Real.exp (-(1 + δx x - s.re) * Real.log x) *
              Real.exp (C0k k N x + 4 * (1 + δx x - s.re) * Λk k N)) := by ring
          _ = _ := by rw [this]; ring

lemma sum_Ico_pairs_le (e : ℕ → ℝ) (he : ∀ k, 0 ≤ e k) (K : ℕ) :
    ∑ j ∈ Finset.Ico 1 K, (e (j - 1) + e j) ≤ 2 * ∑ k ∈ Finset.range K, e k := by
  rw [Finset.sum_add_distrib, two_mul]
  apply add_le_add
  · rcases K with _ | K
    · simp
    have : ∑ j ∈ Finset.Ico 1 (K + 1), e (j - 1) = ∑ i ∈ Finset.range K, e i := by
      rw [Finset.sum_Ico_eq_sum_range]; simp
    rw [this, Finset.sum_range_succ]; linarith [he K]
  · apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro j hj; simp only [Finset.mem_Ico] at hj; simp only [Finset.mem_range]; omega
    · intro _ _ _; exact he _

open ArithmeticFunction in
/-- **One character: the contour bound** (general coefficients `f`, numerator `Nf`). -/
theorem char_contour_bound (hk : 1 ≤ k) (χ : DirichletCharacter ℂ (2 ^ k)) {x a b h : ℝ} {N : ℕ}
    (hx : Real.exp 8 ≤ x) (hN : 1 ≤ N) (hxa : x ≤ a) (hh : 0 < h) (hab : a + 2 * h ≤ b)
    (hbx : b ≤ 2 * x) (hΛ : 16 * Λk k N ≤ Real.log x)
    (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1) (Nf : ℂ → ℂ) (Bn : ℝ)
    (hNd : DifferentiableOn ℂ Nf {s : ℂ | 1 / 2 < s.re})
    (hNb : ∀ s : ℂ, 3 / 4 ≤ s.re → ‖Nf s‖ ≤ Bn)
    (hLS : ∀ s : ℂ, 1 < s.re → LSeries f s = Nf s * (Fχ χ s / gχ χ s)) :
    ‖∑' n : ℕ, f n * ((trap a b h n : ℝ) : ℂ)‖ ≤
      (1 / (2 * Real.pi)) * (2 * ((1 + Real.log x) * (4 * b ^ (1 + δx x + 1) / h)) / N +
        5 / 4 * (4 * Real.exp 1 * Real.exp (C0k k N x) * Bn * (b - a)) *
          ∑ j ∈ Finset.range (2 * N), Real.exp (-(3 / 8 * dk χ (tb N j) * Real.log x)) +
        2 * (4 * b ^ (1 + δx x + 1) / (h * (N : ℝ) ^ 2) * Real.exp (C0k k N x + Λk k N) * Bn)) := by
  obtain ⟨hδ, hδ8, hx1, hxδ, hl⟩ := δx_facts hx
  have ha0 : 0 < a := by linarith
  have hb1 : 1 ≤ b := by linarith
  have hΛ0 := Λk_nonneg k N
  have hBn : 0 ≤ Bn := le_trans (norm_nonneg _) (hNb 1 (by simp; norm_num))
  set δ := δx x with hδdef
  set c : ℝ := 1 + δ with hcdef
  have hc1 : 1 < c := by linarith
  set Lam := Λk k N with hΛdef
  set C0 := C0k k N x with hC0
  set A : ℝ := 4 * Real.exp 1 * Real.exp C0 * Bn with hA
  have hA0 : 0 ≤ A := by positivity
  have hba : 0 ≤ b - a := by linarith
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hP := perron_trap f hf ha0 hh hab hc1
  set Φ := Φχ Nf χ a b h with hΦ
  have hline : ∀ y : ℝ, Wc a b h ((c : ℂ) + y * I) * LSeries f ((c : ℂ) + y * I) =
      Φ ((c : ℂ) + y * I) := by
    intro y
    rw [hLS _ (by simp; linarith)]
    rfl
  simp_rw [hline] at hP
  rw [hP]
  -- integrability on the line
  have hLSb : ∀ y : ℝ, ‖LSeries f ((c : ℂ) + y * I)‖ ≤ 1 + Real.log x := by
    intro y
    have := LSeries_norm_le_of_bdd f hf (s := (c : ℂ) + y * I) (by simp; linarith)
    have e : ((c : ℂ) + y * I).re - 1 = δ := by simp [hcdef]
    rw [e] at this
    have e2 : 1 / δ = Real.log x := by rw [hδdef]; unfold δx; field_simp
    rw [e2] at this; exact this
  set K : ℝ := (1 + Real.log x) * (4 * b ^ (c + 1) / h) with hK
  have hK0 : 0 ≤ K := by positivity
  have hbound : ∀ y : ℝ, ‖Φ ((c : ℂ) + y * I)‖ ≤ K * (1 + y ^ 2)⁻¹ := by
    intro y
    rw [← hline, norm_mul]
    have hW := Wc_vert_le ha0 hh hab hc1.le y
    calc ‖Wc a b h ((c : ℂ) + y * I)‖ * ‖LSeries f ((c : ℂ) + y * I)‖
        ≤ (4 * b ^ (c + 1) / h * (1 + y ^ 2)⁻¹) * (1 + Real.log x) :=
          mul_le_mul hW (hLSb y) (norm_nonneg _) (by positivity)
      _ = K * (1 + y ^ 2)⁻¹ := by rw [hK]; ring
  have hcont : Continuous (fun y : ℝ => Φ ((c : ℂ) + y * I)) := by
    refine continuous_iff_continuousAt.mpr fun y => ?_
    have hg := (gχ_center_lower hk χ hδ (by linarith) y).1
    have hd := Φχ_differentiableAt χ ha0 hh hab (s := (c : ℂ) + y * I) (by simp; linarith) hg
      ((hNd.differentiableAt ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (show 1 / 2 < ((c : ℂ) + y * I).re by simp; linarith))))
    exact hd.continuousAt.comp (f := fun y : ℝ => (c : ℂ) + y * I) (by fun_prop)
  have hint : MeasureTheory.Integrable (fun y : ℝ => Φ ((c : ℂ) + y * I)) :=
    MeasureTheory.Integrable.mono' (integrable_inv_one_add_sq.const_mul K)
      hcont.aestronglyMeasurable (Filter.Eventually.of_forall hbound)
  have htail := tail_trunc hint hK0 hbound (N := (N : ℝ)) (by positivity)
  -- the contour
  set σ : ℕ → ℝ := fun j => c - dk χ (tb N j) / 2 with hσ
  set B : ℝ → ℝ := fun r => A * (b - a) * Real.exp (-(r * (Real.log x - 4 * Lam))) with hB
  set E : ℝ := 4 * b ^ (c + 1) / (h * (N : ℝ) ^ 2) * Real.exp (C0 + Lam) * Bn with hE
  have hσc : ∀ j, σ j ≤ c := fun j => by
    simp only [hσ]; linarith [dk_nonneg hk χ (tb N j)]
  have hrect : ∀ j < 2 * N, ∀ s ∈ uIcc (σ j) c ×ℂ uIcc (tb N j) (tb N (j + 1)),
      1 + δ - dk χ (tb N j) / 2 ≤ s.re ∧ s.re ≤ 1 + δ ∧ tb N j ≤ s.im ∧ s.im ≤ tb N j + 1 := by
    intro j _ s hs
    rw [mem_reProdIm, uIcc_of_le (hσc j), uIcc_of_le (by rw [tb_succ]; linarith)] at hs
    rw [tb_succ] at hs
    exact ⟨hs.1.1, hs.1.2, hs.2.1, hs.2.2⟩
  have hdiff : ∀ j < 2 * N, DifferentiableOn ℂ Φ (uIcc (σ j) c ×ℂ uIcc (tb N j) (tb N (j + 1))) := by
    intro j hj s hs
    obtain ⟨r1, r2, r3, r4⟩ := hrect j hj s hs
    have hdl := dk_le hk χ (tb N j)
    have hg := (block_Φ hk χ hx hxa hh hab hbx hj r1 r2 r3 r4 (Nf := Nf) (le_refl _)).1
    have hre : 1 / 2 < s.re := by linarith
    exact (Φχ_differentiableAt χ ha0 hh hab hre hg
      (hNd.differentiableAt ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hre))).differentiableWithinAt
  have hBb : ∀ j < 2 * N, ∀ s ∈ uIcc (σ j) c ×ℂ uIcc (tb N j) (tb N (j + 1)), ‖Φ s‖ ≤ B (c - s.re) := by
    intro j hj s hs
    obtain ⟨r1, r2, r3, r4⟩ := hrect j hj s hs
    have hdl := dk_le hk χ (tb N j)
    have := (block_Φ hk χ hx hxa hh hab hbx hj r1 r2 r3 r4 (hNb s (by linarith))).2
    simpa [hB, hA] using this
  have hlx4 : 0 ≤ Real.log x - 4 * Lam := by linarith
  have hanti : AntitoneOn B (Ici 0) := by
    intro r1 _ r2 _ hr
    simp only [hB]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hend : ∀ j < 2 * N, ∀ t : ℝ, (t = tb N j ∨ t = tb N (j + 1)) → |t| = N →
      ∀ u ∈ uIcc (σ j) c, ‖Φ (u + t * I)‖ ≤ E := by
    intro j hj t ht htN u hu
    have hmem : (u : ℂ) + t * I ∈ uIcc (σ j) c ×ℂ uIcc (tb N j) (tb N (j + 1)) := by
      rw [mem_reProdIm]
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
        add_zero, add_im, mul_im, zero_add]
      refine ⟨hu, ?_⟩
      rcases ht with rfl | rfl
      · exact left_mem_uIcc
      · exact right_mem_uIcc
    obtain ⟨r1, r2, r3, r4⟩ := hrect j hj _ hmem
    obtain ⟨hg, hinv⟩ := block_inv hk χ hx hj r1 r2 r3 r4
    have hdl := dk_le hk χ (tb N j)
    have hre : ((u : ℂ) + t * I).re = u := by simp
    have him : ((u : ℂ) + t * I).im = t := by simp
    rw [hre] at r1 r2 hinv
    have hu0 : 0 < u := by linarith
    have hW := Wc_norm_le_decay ha0 hh hab (s := (u : ℂ) + t * I) (by rw [hre]; exact hu0)
    rw [hre] at hW
    have hn1 : (N : ℝ) ≤ ‖(u : ℂ) + t * I‖ := by
      have := Complex.abs_im_le_norm ((u : ℂ) + t * I); rw [him, htN] at this; exact this
    have hn2 : (N : ℝ) ≤ ‖(u : ℂ) + t * I + 1‖ := by
      have := Complex.abs_im_le_norm ((u : ℂ) + t * I + 1)
      simp only [add_im, ofReal_im, mul_im, I_re, mul_zero, I_im, mul_one, zero_add, one_im,
        add_zero, ofReal_re] at this
      rw [htN] at this; exact this
    have hbpow : b ^ (u + 1) ≤ b ^ (c + 1) := Real.rpow_le_rpow_of_exponent_le hb1 (by linarith)
    have hNN : (N : ℝ) ^ 2 ≤ ‖(u : ℂ) + t * I‖ * ‖(u : ℂ) + t * I + 1‖ := by
      rw [sq]; exact mul_le_mul hn1 hn2 (by positivity) (by positivity)
    have hW' : ‖Wc a b h ((u : ℂ) + t * I)‖ ≤ 4 * b ^ (c + 1) / (h * (N : ℝ) ^ 2) := by
      refine hW.trans ?_
      rw [div_le_div_iff₀ (by
          have : 0 < ‖(u : ℂ) + t * I‖ * ‖(u : ℂ) + t * I + 1‖ := lt_of_lt_of_le (by positivity) hNN
          rw [mul_assoc]; exact mul_pos hh this) (by positivity)]
      calc 4 * b ^ (u + 1) * (h * (N : ℝ) ^ 2) ≤ 4 * b ^ (c + 1) *
            (h * (‖(u : ℂ) + t * I‖ * ‖(u : ℂ) + t * I + 1‖)) := by
            apply mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left hNN hh.le) (by positivity)
              (by positivity)
        _ = _ := by ring
    have hinv' : ‖(gχ χ ((u : ℂ) + t * I))⁻¹‖ ≤ Real.exp (C0 + Lam) := by
      refine hinv.trans (Real.exp_le_exp.mpr ?_)
      have : 4 * (1 + δ - u) ≤ 1 := by linarith
      nlinarith
    have hF := Fχ_norm_le χ (s := (u : ℂ) + t * I) (by rw [hre]; exact hu0.le)
    have hNs := hNb ((u : ℂ) + t * I) (by rw [hre]; linarith)
    simp only [hΦ, Φχ]
    rw [norm_mul, norm_mul, div_eq_mul_inv, norm_mul]
    calc ‖Wc a b h ((u : ℂ) + t * I)‖ * (‖Nf ((u : ℂ) + t * I)‖ *
          (‖Fχ χ ((u : ℂ) + t * I)‖ * ‖(gχ χ ((u : ℂ) + t * I))⁻¹‖))
        ≤ (4 * b ^ (c + 1) / (h * (N : ℝ) ^ 2)) * (Bn * (1 * Real.exp (C0 + Lam))) :=
          mul_le_mul hW' (mul_le_mul hNs (mul_le_mul hF hinv' (norm_nonneg _) zero_le_one)
            (by positivity) hBn) (by positivity) (by positivity)
      _ = E := by rw [hE]; ring
  have hE0 : ∀ u ∈ uIcc (σ 0) c, ‖Φ (u + tb N 0 * I)‖ ≤ E :=
    hend 0 (by omega) (tb N 0) (Or.inl rfl) (by unfold tb; simp)
  have hE1 : ∀ u ∈ uIcc (σ (2 * N - 1)) c, ‖Φ (u + tb N (2 * N) * I)‖ ≤ E := by
    have := hend (2 * N - 1) (by omega) (tb N (2 * N))
      (Or.inr (by rw [show 2 * N - 1 + 1 = 2 * N by omega])) (by
        unfold tb; push_cast; rw [show -(N : ℝ) + 2 * N = N by ring]; exact abs_of_nonneg (by positivity))
    exact this
  have hcb := contour_sum_bound Φ c N hN σ B E E hσc hdiff hBb hanti hE0 hE1
  -- simplify the contour bound
  set e : ℕ → ℝ := fun j => Real.exp (-(3 / 8 * dk χ (tb N j) * Real.log x)) with he
  have he0 : ∀ j, 0 ≤ e j := fun j => (Real.exp_pos _).le
  have hBd : ∀ j, B (c - σ j) ≤ A * (b - a) * e j := by
    intro j
    simp only [hB, he, hσ]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    have hd0 := dk_nonneg hk χ (tb N j)
    have : c - (c - dk χ (tb N j) / 2) = dk χ (tb N j) / 2 := by ring
    rw [this]
    nlinarith
  have hjoint : ∀ j ∈ Finset.Ico 1 (2 * N), |σ (j - 1) - σ j| * B (c - max (σ (j - 1)) (σ j)) ≤
      1 / 8 * (A * (b - a) * (e (j - 1) + e j)) := by
    intro j _
    have hd1 := dk_nonneg hk χ (tb N (j - 1))
    have hd2 := dk_nonneg hk χ (tb N j)
    have hd1' := dk_le hk χ (tb N (j - 1))
    have hd2' := dk_le hk χ (tb N j)
    have habs : |σ (j - 1) - σ j| ≤ 1 / 8 := by
      simp only [hσ]; rw [abs_le]; constructor <;> linarith
    have hBm : B (c - max (σ (j - 1)) (σ j)) ≤ A * (b - a) * (e (j - 1) + e j) := by
      rcases le_total (σ (j - 1)) (σ j) with hle | hle
      · rw [max_eq_right hle]
        have h1 := hBd j
        have h2 := mul_nonneg (mul_nonneg hA0 hba) (he0 (j - 1))
        rw [mul_add]; linarith
      · rw [max_eq_left hle]
        have h1 := hBd (j - 1)
        have h2 := mul_nonneg (mul_nonneg hA0 hba) (he0 j)
        rw [mul_add]; linarith
    have hB0 : 0 ≤ B (c - max (σ (j - 1)) (σ j)) := by simp only [hB]; positivity
    calc |σ (j - 1) - σ j| * B (c - max (σ (j - 1)) (σ j))
        ≤ 1 / 8 * B (c - max (σ (j - 1)) (σ j)) := mul_le_mul_of_nonneg_right habs hB0
      _ ≤ 1 / 8 * (A * (b - a) * (e (j - 1) + e j)) := by linarith
  have hσ0 : |c - σ 0| ≤ 1 := by
    simp only [hσ]; have := dk_nonneg hk χ (tb N 0); have := dk_le hk χ (tb N 0)
    rw [abs_le]; constructor <;> linarith
  have hσ1 : |c - σ (2 * N - 1)| ≤ 1 := by
    simp only [hσ]; have := dk_nonneg hk χ (tb N (2 * N - 1)); have := dk_le hk χ (tb N (2 * N - 1))
    rw [abs_le]; constructor <;> linarith
  have hE0' : 0 ≤ E := by rw [hE]; positivity
  have hpairs := sum_Ico_pairs_le e he0 (2 * N)
  have hcontour : ‖∫ y in (-(N : ℝ))..(N : ℝ), Φ ((c : ℂ) + y * I)‖ ≤
      5 / 4 * (A * (b - a)) * ∑ j ∈ Finset.range (2 * N), e j + 2 * E := by
    refine hcb.trans ?_
    have h1 : ∑ k ∈ Finset.range (2 * N), B (c - σ k) ≤ A * (b - a) * ∑ j ∈ Finset.range (2 * N), e j := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j _ => hBd j
    have h2 : ∑ j ∈ Finset.Ico 1 (2 * N), |σ (j - 1) - σ j| * B (c - max (σ (j - 1)) (σ j)) ≤
        1 / 8 * (A * (b - a)) * (2 * ∑ k ∈ Finset.range (2 * N), e k) := by
      refine (Finset.sum_le_sum hjoint).trans ?_
      rw [← Finset.mul_sum, ← Finset.mul_sum]
      have hAb : 0 ≤ A * (b - a) := mul_nonneg hA0 hba
      calc 1 / 8 * (A * (b - a) * ∑ i ∈ Finset.Ico 1 (2 * N), (e (i - 1) + e i))
          ≤ 1 / 8 * (A * (b - a) * (2 * ∑ k ∈ Finset.range (2 * N), e k)) := by
            gcongr
        _ = _ := by ring
    have h3 : |c - σ 0| * E ≤ E := by
      calc |c - σ 0| * E ≤ 1 * E := mul_le_mul_of_nonneg_right hσ0 hE0'
        _ = E := one_mul E
    have h4 : |c - σ (2 * N - 1)| * E ≤ E := by
      calc |c - σ (2 * N - 1)| * E ≤ 1 * E := mul_le_mul_of_nonneg_right hσ1 hE0'
        _ = E := one_mul E
    have h5 : 1 / 8 * (A * (b - a)) * (2 * ∑ k ∈ Finset.range (2 * N), e k) =
        1 / 4 * (A * (b - a) * ∑ k ∈ Finset.range (2 * N), e k) := by ring
    rw [h5] at h2
    have h6 : 5 / 4 * (A * (b - a)) * ∑ j ∈ Finset.range (2 * N), e j =
        A * (b - a) * ∑ j ∈ Finset.range (2 * N), e j +
          1 / 4 * (A * (b - a) * ∑ k ∈ Finset.range (2 * N), e k) := by ring
    rw [h6]
    linarith
  -- assemble
  have hsplit : ‖∫ y : ℝ, Φ ((c : ℂ) + y * I)‖ ≤ 2 * K / N +
      (5 / 4 * (A * (b - a)) * ∑ j ∈ Finset.range (2 * N), e j + 2 * E) := by
    have := norm_add_le ((∫ y : ℝ, Φ ((c : ℂ) + y * I)) - ∫ y in (-(N : ℝ))..(N : ℝ), Φ ((c : ℂ) + y * I))
      (∫ y in (-(N : ℝ))..(N : ℝ), Φ ((c : ℂ) + y * I))
    rw [sub_add_cancel] at this
    linarith
  rw [norm_mul]
  have h2pi : ‖((1 / (2 * Real.pi) : ℝ) : ℂ)‖ = 1 / (2 * Real.pi) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hcast : ((1 / (2 * Real.pi) : ℝ) : ℂ) = 1 / (2 * (Real.pi : ℂ)) := by push_cast; ring
  rw [← hcast, h2pi]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine hsplit.trans (le_of_eq ?_)
  rw [hK, hE, hA]
  ring

end

end SignedOne

#print axioms SignedOne.char_contour_bound
