import Mathlib
import DigitSums.H1.HeadlineB6
import DigitSums.H1.SpecB7LargeBase

/-!
# Core Wiring Module: Bridging `SpecB7LargeBase` to `DigitSums.H1.HeadlineB6`

Establishes:
1. Concrete arithmetic weights `stdWeightVal : ArithWeight → ℕ → ℝ` matching
   `DigitSums.H1.Spec.{vonMangoldtC, moebiusC, liouville}`.
2. Choice-function extraction for `maxAPMod` (`maxAPMod_eq_choice`).
3. Exact bridges `isCmin_cMin` and `ceil_log_div_eq_clog`.
4. **Discharge of Hyp 1 (Spec 1)**: `spec1_middleBlock_of_weil` proves
   `Spec_cor_small_base_smooth_middle_a_middle` directly from `DigitSums.H1.headlineB6_of_weil`
   (assuming ONLY `DigitSums.H1.RedM.WeilKloosterman`).
5. **Elementary CRT `L²` Dispersion Lemma** (`crt_l2_ap_bound`): for ANY `G : ℕ → ℂ`,
   `f : ArithWeight`, `N ≥ 2`, `Q ≤ √N`,
   `∑_{q ≤ Q} maxAPMod N q (sumAP (stdWeightVal f) G) ≤ 2 (1 + log N)^3 √N ‖G‖_{L²([1,N])}`
   with ZERO external hypotheses.

Zero `sorry`, zero `axiom`, zero `native_decide`.
-/

namespace B7WireCore

open Real Complex Finset
open SpecB7LargeBase
open DigitSums.H1.Spec DigitSums.H1.SpecHeadline
open scoped Classical

set_option linter.unusedVariables false

/-! ### 1. Concrete Arithmetic Weights and Bridge to `DigitSums.H1.Spec` -/

/-- Concrete real-valued arithmetic weights `Λ, μ, λ` matching `DigitSums.H1.Spec`. -/
noncomputable def stdWeightVal : ArithWeight → ℕ → ℝ
  | .vonMangoldt => ArithmeticFunction.vonMangoldt
  | .mobius => fun n => (ArithmeticFunction.moebius n : ℝ)
  | .liouville => fun n => (-1 : ℝ) ^ (ArithmeticFunction.cardFactors n)

/-- Complex cast of `stdWeightVal f` belongs to `{vonMangoldtC, moebiusC, liouville}`. -/
theorem stdWeightVal_mem_H1 (f : ArithWeight) :
    (fun n => (stdWeightVal f n : ℂ)) ∈ ({vonMangoldtC, moebiusC, liouville} : Set (ℕ → ℂ)) := by
  cases f
  · left; rfl
  · right; left
    funext n; simp [stdWeightVal, moebiusC]
  · right; right
    funext n; simp [stdWeightVal, DigitSums.H1.Spec.liouville]

/-- Pointwise bound `‖(stdWeightVal f n : ℂ)‖ ≤ 1 + log N` for `1 ≤ n ≤ N`. -/
theorem norm_stdWeightVal_le (f : ArithWeight) {N n : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N) :
    ‖(stdWeightVal f n : ℂ)‖ ≤ 1 + Real.log (N : ℝ) :=
  DigitSums.H1.MiddleBlock.norm_f_le _ (stdWeightVal_mem_H1 f) N n hn1 hnN

/-! ### 2. Choice-Function Attainment for `maxAPMod` -/

/-- For any finite nonempty set `s` and `g : α → ℝ` with `0 ≤ g x`, `s.fold max 0 g` is attained. -/
lemma fold_max_eq_exists {α : Type*} (s : Finset α) (hs : s.Nonempty) (g : α → ℝ)
    (hg : ∀ x ∈ s, 0 ≤ g x) :
    ∃ x ∈ s, s.fold max (0 : ℝ) g = g x := by
  induction s using Finset.induction_on with
  | empty => exact absurd hs (by simp)
  | @insert a s ha ih =>
    rw [Finset.fold_insert ha]
    rcases s.eq_empty_or_nonempty with rfl | hne
    · refine ⟨a, Finset.mem_singleton_self a, ?_⟩
      simp [max_eq_left (hg a (Finset.mem_singleton_self a))]
    · rcases ih hne (fun x hx => hg x (Finset.mem_insert_of_mem hx)) with ⟨b, hb, hfold⟩
      rw [hfold]
      rcases le_total (g a) (g b) with hle | hle
      · exact ⟨b, Finset.mem_insert_of_mem hb, max_eq_right hle⟩
      · exact ⟨a, Finset.mem_insert_self a s, max_eq_left hle⟩

/-- For `N ≥ 1` and `q ≥ 1`, `maxAPMod N q term` is attained at some `y ∈ Icc 1 N` and
`a < q` with `Nat.Coprime a q`. -/
theorem maxAPMod_attained {N q : ℕ} (hN : 1 ≤ N) (hq : 1 ≤ q) (term : ℕ → ℕ → ℕ → ℂ) :
    ∃ y ∈ Finset.Icc 1 N, ∃ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
      maxAPMod N q term = ‖term y q a‖ := by
  have hIcc : (Finset.Icc 1 N).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hN⟩⟩
  have hCop : ((Finset.range q).filter (fun a => Nat.Coprime a q)).Nonempty := by
    by_cases hq1 : q = 1
    · subst hq1; exact ⟨0, by simp⟩
    · exact ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Nat.coprime_one_left q⟩⟩
  unfold maxAPMod
  have hinner_nn : ∀ y ∈ Finset.Icc 1 N,
      0 ≤ ((Finset.range q).filter (fun a => Nat.Coprime a q)).fold max (0 : ℝ)
        (fun a => ‖term y q a‖) := by
    intro y _
    exact (Finset.le_fold_max (b := (0 : ℝ)) (c := (0 : ℝ))).mpr (Or.inl le_rfl)
  rcases fold_max_eq_exists (Finset.Icc 1 N) hIcc _ hinner_nn with ⟨y, hy, hy_eq⟩
  rcases fold_max_eq_exists ((Finset.range q).filter (fun a => Nat.Coprime a q)) hCop
    (fun a => ‖term y q a‖) (fun _ _ => norm_nonneg _) with ⟨a, ha, ha_eq⟩
  exact ⟨y, hy, a, ha, hy_eq.trans ha_eq⟩

/-- Choice functions `y, a : ℕ → ℕ` attaining `maxAPMod N q term` for every `q ≥ 1`,
and satisfying `∀ q, y q ≤ N` and `∀ q, Nat.Coprime (a q) q`. -/
theorem maxAPMod_exists_choice {N : ℕ} (hN : 1 ≤ N) (term : ℕ → ℕ → ℕ → ℂ) :
    ∃ (a y : ℕ → ℕ),
      (∀ q, Nat.Coprime (a q) q) ∧
      (∀ q, y q ≤ N) ∧
      (∀ q, 1 ≤ q → maxAPMod N q term = ‖term (y q) q (a q)‖) := by
  have hex : ∀ q : ℕ, ∃ p : ℕ × ℕ, Nat.Coprime p.1 q ∧ p.2 ≤ N ∧
      (1 ≤ q → maxAPMod N q term = ‖term p.2 q p.1‖) := by
    intro q
    by_cases hq : 1 ≤ q
    · rcases maxAPMod_attained hN hq term with ⟨y, hy, a, ha, heq⟩
      exact ⟨(a, y), (Finset.mem_filter.mp ha).2, (Finset.mem_Icc.mp hy).2, fun _ => heq⟩
    · refine ⟨(1, 0), Nat.coprime_one_left q, Nat.zero_le N, fun h => absurd h hq⟩
  choose p hp using hex
  exact ⟨fun q => (p q).1, fun q => (p q).2, fun q => (hp q).1, fun q => (hp q).2.1,
    fun q hq => (hp q).2.2 hq⟩

/-! ### 3. Bridges: `IsCmin` and `Nat.ceil (log N / log b) = Nat.clog b N` -/

/-- `SpecB7LargeBase.cMin b` satisfies `DigitSums.H1.SpecHeadline.IsCmin b` for every `b ≥ 2`. -/
theorem isCmin_cMin (b : ℕ) (hb : 2 ≤ b) : IsCmin b (cMin b) := by
  set f : ℕ → ℝ := fun p => ((b.factorization p : ℝ) * Real.log (p : ℝ)) / Real.log (b : ℝ)
  have hne : b.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
  have hset_eq : {p : ℕ | p.Prime ∧ p ∣ b} = (b.primeFactors : Set ℕ) := by
    ext p
    simp [Nat.mem_primeFactors, show b ≠ 0 by omega]
  have himg_eq : Set.image f {p : ℕ | p.Prime ∧ p ∣ b} = ((b.primeFactors.image f : Finset ℝ) : Set ℝ) := by
    rw [hset_eq, Finset.coe_image]
  have hmin_mem : ∃ p ∈ b.primeFactors, ∀ q ∈ b.primeFactors, f p ≤ f q :=
    Finset.exists_min_image b.primeFactors f hne
  rcases hmin_mem with ⟨p₀, hp₀, hp₀_min⟩
  have hcMin_eq : cMin b = f p₀ := by
    unfold cMin
    change sInf (Set.image f {p : ℕ | p.Prime ∧ p ∣ b}) = f p₀
    rw [himg_eq]
    apply le_antisymm
    · exact csInf_le (Finset.bddBelow _) (Finset.mem_coe.mpr (Finset.mem_image_of_mem f hp₀))
    · refine le_csInf (Finset.coe_nonempty.mpr (hne.image f)) ?_
      intro x hx
      rw [Finset.mem_coe, Finset.mem_image] at hx
      rcases hx with ⟨q, hq, rfl⟩
      exact hp₀_min q hq
  refine ⟨fun p hp => ?_, ⟨p₀, hp₀, hcMin_eq⟩⟩
  rw [hcMin_eq]
  exact hp₀_min p hp

/-- `Nat.ceil (Real.log N / Real.log b) = Nat.clog b N` for all `b ≥ 2` and `N ≥ 2`. -/
theorem ceil_log_div_eq_clog (b N : ℕ) (hb : 2 ≤ b) (hN : 2 ≤ N) :
    Nat.ceil (Real.log (N : ℝ) / Real.log (b : ℝ)) = Nat.clog b N := by
  have hb1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  have hlogb : 0 < Real.log (b : ℝ) := Real.log_pos hb1
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  set k := Nat.clog b N
  have hk_pos : 1 ≤ k := Nat.clog_pos (by omega) (by omega)
  have hle : (N : ℝ) ≤ (b : ℝ) ^ k := by exact_mod_cast Nat.le_pow_clog (by omega) N
  have hlt : (b : ℝ) ^ (k - 1) < (N : ℝ) := by
    have h1 := Nat.pow_pred_clog_lt_self b (show 1 < N by omega)
    rw [Nat.pred_eq_sub_one] at h1
    exact_mod_cast h1
  have hdiv_le : Real.log (N : ℝ) / Real.log (b : ℝ) ≤ (k : ℝ) := by
    rw [div_le_iff₀ hlogb]
    have h1 := Real.log_le_log hNpos hle
    rwa [Real.log_pow] at h1
  have hdiv_gt : ((k - 1 : ℕ) : ℝ) < Real.log (N : ℝ) / Real.log (b : ℝ) := by
    rw [lt_div_iff₀ hlogb]
    have h1 := Real.log_lt_log (by positivity : (0 : ℝ) < (b : ℝ) ^ (k - 1)) hlt
    rwa [Real.log_pow] at h1
  apply le_antisymm
  · exact Nat.ceil_le.mpr hdiv_le
  · have hlt_ceil : k - 1 < Nat.ceil (Real.log (N : ℝ) / Real.log (b : ℝ)) :=
      Nat.lt_ceil.mpr hdiv_gt
    omega

/-! ### 4. Discharge of Hypothesis 1 (Spec 1) from `RedM.WeilKloosterman` Alone -/

/-- Base-`b` value of a digit vector `t : Fin m → ℕ` (mod `b` at each coordinate). -/
def digitsVal (b m : ℕ) (t : Fin m → ℕ) : ℕ :=
  ∑ i : Fin m, (t i % b) * b ^ (i : ℕ)

lemma digitsVal_lt (b : ℕ) (hb : 1 ≤ b) :
    ∀ (m : ℕ) (t : Fin m → ℕ), digitsVal b m t < b ^ m := by
  intro m
  induction m with
  | zero => intro t; simp [digitsVal]
  | succ m ih =>
    intro t
    unfold digitsVal
    rw [Fin.sum_univ_castSucc, pow_succ]
    have hprev : ∑ i : Fin m, (t i.castSucc % b) * b ^ (i : ℕ) < b ^ m :=
      ih (fun i => t i.castSucc)
    have hlast : t (Fin.last m) % b ≤ b - 1 := Nat.le_sub_one_of_lt (Nat.mod_lt _ (by omega))
    have hmul : (t (Fin.last m) % b) * b ^ m + b ^ m ≤ b * b ^ m := by
      have : t (Fin.last m) % b + 1 ≤ b := by omega
      calc (t (Fin.last m) % b) * b ^ m + b ^ m
          = (t (Fin.last m) % b + 1) * b ^ m := by ring
        _ ≤ b * b ^ m := Nat.mul_le_mul_right _ this
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [mul_comm (b ^ m) b]
    omega

lemma digitsVal_digitsF (b : ℕ) (hb : 1 ≤ b) :
    ∀ (m u : ℕ), u < b ^ m → digitsVal b m (DigitSums.H1.MiddleBlock.digitsF b m u) = u := by
  intro m
  induction m with
  | zero => intro u hu; simp [digitsVal] at hu ⊢; omega
  | succ m ih =>
    intro u hu
    unfold digitsVal DigitSums.H1.MiddleBlock.digitsF
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, Nat.div_one, Fin.val_succ, mul_one]
    have hmod : u % b % b = u % b := Nat.mod_mod u b
    rw [hmod]
    have hdiv_lt : u / b < b ^ m := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]; simpa [pow_succ] using hu
    have htail : ∑ i : Fin m, (u / b ^ ((i : ℕ) + 1) % b % b) * b ^ ((i : ℕ) + 1) =
        b * digitsVal b m (DigitSums.H1.MiddleBlock.digitsF b m (u / b)) := by
      unfold digitsVal DigitSums.H1.MiddleBlock.digitsF
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.mod_mod]
      ring
    rw [htail, ih (u / b) hdiv_lt]
    exact Nat.mod_add_div u b

/-- **Theorem (Spec 1 Discharged from `RedM.WeilKloosterman` Alone)**:
Paper 1, Corollary `cor:small-base-smooth-middle`(a), first statement (middle-block `F_J`).
Proved directly from `DigitSums.H1.headlineB6_of_weil` with ZERO internal hypotheses. -/
theorem spec1_middleBlock_of_weil
    (hW : DigitSums.H1.RedM.WeilKloosterman)
    (b : ℕ) (hb : 2 ≤ b)
    (f : ArithWeight)
    (ε θ σ₂ : ℝ)
    (hε : 0 < ε ∧ ε < 1 / 100)
    (hθ : 1 / 3 < θ ∧ θ < 4 / 9 - ε)
    (hσ₂ : 0 < σ₂ ∧ σ₂ < 1 / 2) :
    ∃ (δ₀ : ℝ) (hδ₀ : 0 < δ₀),
      ∀ (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 2 * δ₀ ∧ σ₂ < cMin b * (1 - ρ) / (1 + cMin b)),
        Spec_cor_small_base_smooth_middle_a_middle
          stdWeightVal b hb f ε θ σ₂ δ₀ ρ hε hθ hσ₂ hδ₀ hρ := by
  have hMB := (DigitSums.H1.headlineB6_of_weil hW).2
  rcases hMB b hb (cMin b) (isCmin_cMin b hb) θ σ₂ hθ.1 (by linarith) hσ₂.1 hσ₂.2 with
    ⟨δ₀, hδ₀, hbody⟩
  refine ⟨δ₀, hδ₀, fun ρ hρ => ?_⟩
  rcases hbody ρ hρ.1 hρ.2.1 hρ.2.2 with ⟨c, hc, K, hKbound⟩
  refine ⟨c, hc, max K 1, by positivity, ?_⟩
  intro N hN L a₂ j₂ j₁ Ψ hΨ F_J μ_J
  have hL_eq : L = Nat.clog b N := ceil_log_div_eq_clog b N hb hN
  set m := Nat.floor (ρ * (Nat.clog b N : ℝ))
  have hm_le_j2 : m ≤ j₂ := by
    have hcm_pos : 0 < cMin b := DigitSums.H1.MiddleBlock.cm_pos b hb (cMin b) (isCmin_cMin b hb)
    have hρ_lt1 : ρ < 1 := by
      have h1 : 0 < cMin b * (1 - ρ) / (1 + cMin b) := lt_trans hσ₂.1 hρ.2.2
      have h2 : 0 < 1 + cMin b := by linarith
      have h3 : 0 < cMin b * (1 - ρ) := (div_pos_iff_of_pos_right h2).mp h1
      nlinarith
    have hρ_le_a2 : ρ ≤ a₂ := by
      dsimp only [a₂]
      rw [le_div_iff₀ (by linarith : 0 < 1 + cMin b)]
      nlinarith
    dsimp only [j₂, m]
    rw [hL_eq]
    exact Nat.floor_mono (mul_le_mul_of_nonneg_right hρ_le_a2 (Nat.cast_nonneg _))
  have hj2_sub_j1 : j₂ - j₁ = m := by
    dsimp only [j₁]; rw [hL_eq]; omega
  -- Lift Ψ : ℕ → ℂ to Ψ' : (Fin m → ℕ) → ℂ
  let Ψ' : (Fin m → ℕ) → ℂ := fun t => Ψ (digitsVal b m t)
  have hΨ' : ∀ t, ‖Ψ' t‖ ≤ 1 := by
    intro t
    exact hΨ (digitsVal b m t) (by rw [hj2_sub_j1]; exact digitsVal_lt b (by omega) m t)
  -- Compare F_J and blockFn
  have hFn_eq : ∀ n : ℕ, F_J n = blockFn b j₁ m Ψ' n := by
    intro n
    dsimp only [F_J, SpecB7LargeBase.middleBlockFn, blockFn, Ψ', DigitSums.H1.SpecHeadline.digitAt]
    rw [hj2_sub_j1]
    congr 1
    set u := (n / b ^ j₁) % b ^ m
    have hu : u < b ^ m := Nat.mod_lt _ (pow_pos (by omega) m)
    have hdig : (fun i : Fin m => n / b ^ (j₁ + (i : ℕ)) % b) =
        DigitSums.H1.MiddleBlock.digitsF b m u := by
      funext i
      unfold DigitSums.H1.MiddleBlock.digitsF
      rw [pow_add, ← Nat.div_div_eq_div_mul]
      have hP : b ^ m = b ^ (i : ℕ) * b ^ (m - (i : ℕ)) := by
        rw [← pow_add]; congr 1; omega
      have h1 : (n / b ^ j₁ % b ^ m) / b ^ (i : ℕ) % b = (n / b ^ j₁) / b ^ (i : ℕ) % b := by
        rw [hP, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd]
        exact dvd_pow_self b (by omega)
      exact h1.symm
    rw [hdig, digitsVal_digitsF b (by omega) m u hu]
  -- Compare μ_J and blockMean
  have hMean_eq : μ_J = blockMean b m Ψ' := by
    rw [DigitSums.H1.MiddleBlock.blockMean_eq b m (by omega)]
    dsimp only [μ_J, middleBlockMean, Ψ']
    rw [hj2_sub_j1, one_div]
    congr 1
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [digitsVal_digitsF b (by omega) m u (Finset.mem_range.mp hu)]
  -- Extract choice functions for maxAPMod
  rcases maxAPMod_exists_choice (by omega : 1 ≤ N)
    (sumAP (stdWeightVal f) (fun n => F_J n - μ_J)) with ⟨a, y, ha, hy, hmax⟩
  have hsum_eq :
      ∑ q ∈ Finset.Icc 1 (Nat.floor ((N : ℝ) ^ θ)),
        maxAPMod N q (sumAP (stdWeightVal f) (fun n => F_J n - μ_J)) =
      middleBlockSum (fun n => (stdWeightVal f n : ℂ)) N θ b
        (⌊(1 + cMin b * ρ) / (1 + cMin b) * (Nat.clog b N : ℝ)⌋₊ - m) m Ψ' a y := by
    unfold middleBlockSum
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [hmax q (Finset.mem_Icc.mp hq).1]
    unfold sumAP
    congr 1
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    have hj1_eq : j₁ = ⌊(1 + cMin b * ρ) / (1 + cMin b) * (Nat.clog b N : ℝ)⌋₊ - m := by
      dsimp only [j₁, j₂, a₂, m]; rw [hL_eq]
    dsimp only
    rw [hFn_eq n, hMean_eq, ← hj1_eq]
    rfl
  rw [hsum_eq]
  have h1 := hKbound N hN Ψ' hΨ' (fun n => (stdWeightVal f n : ℂ))
    (stdWeightVal_mem_H1 f) a ha y hy
  exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left K 1) (Real.rpow_nonneg (by positivity) _))

/-! ### 5. Elementary CRT `L²` Dispersion Lemma (Zero External Hypotheses) -/

/-- Sum of `1 / lcm(q₁, q₂)` over `1 ≤ q₁, q₂ ≤ Q` is at most `(1 + log Q)^3`. -/
lemma sum_inv_lcm_le (Q : ℕ) :
    ∑ q₁ ∈ Finset.Icc 1 Q, ∑ q₂ ∈ Finset.Icc 1 Q, (1 : ℝ) / (Nat.lcm q₁ q₂ : ℝ) ≤
      (1 + Real.log (max Q 1 : ℝ)) ^ 3 := by
  set H := ∑ k ∈ Finset.Icc 1 Q, (1 : ℝ) / (k : ℝ)
  have hH_le : H ≤ 1 + Real.log (max Q 1 : ℝ) := by
    by_cases hQ : Q = 0
    · subst hQ; simp [H]
    · have hQ1 : 1 ≤ Q := by omega
      have hmax : (max Q 1 : ℝ) = (Q : ℝ) := by
        rw [max_eq_left (by exact_mod_cast hQ1)]
      rw [hmax]
      exact DigitSums.H1.IntervalFourierAux.harm_le Q
  have hH_nn : 0 ≤ H := Finset.sum_nonneg fun _ _ => by positivity
  -- Inject (q₁, q₂) ↦ (g, q₁/g, q₂/g) into (Icc 1 Q) × (Icc 1 Q) × (Icc 1 Q)
  set S := Finset.Icc 1 Q ×ˢ Finset.Icc 1 Q
  set T := Finset.Icc 1 Q ×ˢ (Finset.Icc 1 Q ×ˢ Finset.Icc 1 Q)
  let φ : ℕ × ℕ → ℕ × (ℕ × ℕ) := fun p =>
    let g := Nat.gcd p.1 p.2
    (g, (p.1 / g, p.2 / g))
  have hmaps : ∀ p ∈ S, φ p ∈ T := by
    intro ⟨q₁, q₂⟩ hp
    simp only [S, T, Finset.mem_product, Finset.mem_Icc] at hp ⊢
    set g := Nat.gcd q₁ q₂
    have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_left q₂ (by omega)
    have hg_le : g ≤ Q := le_trans (Nat.gcd_le_left q₂ (by omega)) hp.1.2
    have hr1_pos : 1 ≤ q₁ / g := Nat.div_pos (Nat.gcd_le_left q₂ (by omega)) hg_pos
    have hr2_pos : 1 ≤ q₂ / g := Nat.div_pos (Nat.gcd_le_right q₁ (by omega)) hg_pos
    exact ⟨⟨hg_pos, hg_le⟩, ⟨hr1_pos, le_trans (Nat.div_le_self _ _) hp.1.2⟩,
      ⟨hr2_pos, le_trans (Nat.div_le_self _ _) hp.2.2⟩⟩
  have hinj : Set.InjOn φ (S : Set (ℕ × ℕ)) := by
    intro ⟨a₁, a₂⟩ ha ⟨b₁, b₂⟩ hb heq
    simp only [φ, Prod.mk.injEq] at heq
    rcases heq with ⟨hg, h1, h2⟩
    have ha1 : Nat.gcd a₁ a₂ * (a₁ / Nat.gcd a₁ a₂) = a₁ := Nat.mul_div_cancel' (Nat.gcd_dvd_left a₁ a₂)
    have ha2 : Nat.gcd a₁ a₂ * (a₂ / Nat.gcd a₁ a₂) = a₂ := Nat.mul_div_cancel' (Nat.gcd_dvd_right a₁ a₂)
    have hb1 : Nat.gcd b₁ b₂ * (b₁ / Nat.gcd b₁ b₂) = b₁ := Nat.mul_div_cancel' (Nat.gcd_dvd_left b₁ b₂)
    have hb2 : Nat.gcd b₁ b₂ * (b₂ / Nat.gcd b₁ b₂) = b₂ := Nat.mul_div_cancel' (Nat.gcd_dvd_right b₁ b₂)
    ext
    · dsimp; rw [← ha1, ← hb1, h1, hg]
    · dsimp; rw [← ha2, ← hb2, h2, hg]
  have hval : ∀ p ∈ S, (1 : ℝ) / (Nat.lcm p.1 p.2 : ℝ) =
      (1 / ((φ p).1 : ℝ)) * ((1 / ((φ p).2.1 : ℝ)) * (1 / ((φ p).2.2 : ℝ))) := by
    intro ⟨q₁, q₂⟩ hp
    simp only [S, Finset.mem_product, Finset.mem_Icc] at hp
    set g := Nat.gcd q₁ q₂
    have hmul : g * Nat.lcm q₁ q₂ = q₁ * q₂ := Nat.gcd_mul_lcm q₁ q₂
    have h1 : q₁ = g * (q₁ / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left q₁ q₂)).symm
    have h2 : q₂ = g * (q₂ / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right q₁ q₂)).symm
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left q₂ (by omega)
    have hlcm : Nat.lcm q₁ q₂ = g * (q₁ / g) * (q₂ / g) := by
      apply Nat.eq_of_mul_eq_mul_left hg_pos
      calc g * Nat.lcm q₁ q₂ = q₁ * q₂ := hmul
        _ = (g * (q₁ / g)) * (g * (q₂ / g)) := by rw [← h1, ← h2]
        _ = g * (g * (q₁ / g) * (q₂ / g)) := by ring
    dsimp only [φ]
    rw [hlcm]; push_cast; ring
  have hprod_sum : ∑ p ∈ S, (1 : ℝ) / (Nat.lcm p.1 p.2 : ℝ) ≤ H ^ 3 := by
    calc ∑ p ∈ S, (1 : ℝ) / (Nat.lcm p.1 p.2 : ℝ)
        = ∑ p ∈ S, (1 / ((φ p).1 : ℝ)) * ((1 / ((φ p).2.1 : ℝ)) * (1 / ((φ p).2.2 : ℝ))) :=
          Finset.sum_congr rfl hval
      _ = ∑ t ∈ S.image φ, (1 / (t.1 : ℝ)) * ((1 / (t.2.1 : ℝ)) * (1 / (t.2.2 : ℝ))) :=
          (Finset.sum_image (f := fun t : ℕ × (ℕ × ℕ) => (1 / (t.1 : ℝ)) * ((1 / (t.2.1 : ℝ)) * (1 / (t.2.2 : ℝ)))) hinj).symm
      _ ≤ ∑ t ∈ T, (1 / (t.1 : ℝ)) * ((1 / (t.2.1 : ℝ)) * (1 / (t.2.2 : ℝ))) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps) ?_
          intro _ _ _; positivity
      _ = H ^ 3 := by
          simp only [T, Finset.sum_product, H]
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
          ring
  rw [← Finset.sum_product']
  exact hprod_sum.trans (pow_le_pow_left₀ hH_nn hH_le 3)

/-- CRT pair count: for `q₁, q₂ ≥ 1`, the number of `n ∈ [1, N]` with
`n % q₁ = a₁ % q₁` and `n % q₂ = a₂ % q₂` is at most `N / lcm(q₁, q₂) + 1`. -/
lemma card_crt_pair_le (N q₁ q₂ a₁ a₂ : ℕ) (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂) :
    (((Finset.Icc 1 N).filter (fun n => n % q₁ = a₁ % q₁ ∧ n % q₂ = a₂ % q₂)).card : ℝ) ≤
      (N : ℝ) / (Nat.lcm q₁ q₂ : ℝ) + 1 := by
  set F := (Finset.Icc 1 N).filter (fun n => n % q₁ = a₁ % q₁ ∧ n % q₂ = a₂ % q₂)
  rcases F.eq_empty_or_nonempty with hEmpty | ⟨n₀, hn₀⟩
  · rw [hEmpty]; simp; positivity
  · have hsub : F ⊆ (Finset.Icc 1 N).filter (fun n => n ≡ n₀ [MOD Nat.lcm q₁ q₂]) := by
      intro n hn
      simp only [F, Finset.mem_filter] at hn hn₀ ⊢
      refine ⟨hn.1, ?_⟩
      have hm1 : n ≡ n₀ [MOD q₁] := hn.2.1.trans hn₀.2.1.symm
      have hm2 : n ≡ n₀ [MOD q₂] := hn.2.2.trans hn₀.2.2.symm
      rw [Nat.modEq_iff_dvd] at hm1 hm2 ⊢
      have h1 : q₁ ∣ (Int.natAbs ((n₀ : ℤ) - (n : ℤ))) := Int.natCast_dvd.mp hm1
      have h2 : q₂ ∣ (Int.natAbs ((n₀ : ℤ) - (n : ℤ))) := Int.natCast_dvd.mp hm2
      exact Int.natCast_dvd.mpr (Nat.lcm_dvd h1 h2)
    have hcard : (F.card : ℝ) ≤
        (((Finset.Icc 1 N).filter (fun n => n ≡ n₀ [MOD Nat.lcm q₁ q₂])).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    have hlcm_pos : 1 ≤ Nat.lcm q₁ q₂ := Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))
    exact hcard.trans (DigitSums.H1.MiddleBlock.card_prog_le N (Nat.lcm q₁ q₂) n₀ hlcm_pos)

/-- **Elementary CRT `L²` Dispersion Lemma** (Zero external hypotheses):
For ANY `G : ℕ → ℂ`, `f : ArithWeight`, `N ≥ 2`, and `Q` with `Q ≤ √N`,
`∑_{q=1}^Q maxAPMod N q (sumAP (stdWeightVal f) G) ≤ 2 (1 + log N)^3 √N √(∑_{n=1}^N ‖G n‖^2)`. -/
theorem crt_l2_ap_bound (f : ArithWeight) (G : ℕ → ℂ) {N Q : ℕ}
    (hN : 2 ≤ N) (hQ : (Q : ℝ) ≤ Real.sqrt (N : ℝ)) :
    ∑ q ∈ Finset.Icc 1 Q, maxAPMod N q (sumAP (stdWeightVal f) G) ≤
      2 * (1 + Real.log (N : ℝ)) ^ 3 * Real.sqrt (N : ℝ) *
        Real.sqrt (∑ n ∈ Finset.Icc 1 N, ‖G n‖ ^ 2) := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
  rcases maxAPMod_exists_choice (by omega : 1 ≤ N) (sumAP (stdWeightVal f) G) with
    ⟨a, y, _ha, hy, hmax⟩
  -- Multiplicities w(n) = #{q ∈ [1, Q] : n % q = a q % q}
  let w : ℕ → ℕ := fun n => ((Finset.Icc 1 Q).filter (fun q => n % q = a q % q)).card
  -- Step 1: Bound AP sum by (1 + log N) * ∑_{n=1}^N w(n) * ‖G n‖
  have hstep1 : ∑ q ∈ Finset.Icc 1 Q, maxAPMod N q (sumAP (stdWeightVal f) G) ≤
      (1 + Real.log (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, (w n : ℝ) * ‖G n‖ := by
    have hq_le : ∀ q ∈ Finset.Icc 1 Q,
        maxAPMod N q (sumAP (stdWeightVal f) G) ≤
          (1 + Real.log (N : ℝ)) *
            ∑ n ∈ (Finset.Icc 1 N).filter (fun n => n % q = a q % q), ‖G n‖ := by
      intro q hq
      rw [hmax q (Finset.mem_Icc.mp hq).1]
      unfold sumAP
      calc ‖∑ m ∈ (Finset.Icc 1 (y q)).filter (fun m => m % q = a q % q),
              (stdWeightVal f m : ℂ) * G m‖
          ≤ ∑ m ∈ (Finset.Icc 1 (y q)).filter (fun m => m % q = a q % q),
              ‖(stdWeightVal f m : ℂ) * G m‖ := norm_sum_le _ _
        _ ≤ ∑ m ∈ (Finset.Icc 1 (y q)).filter (fun m => m % q = a q % q),
              (1 + Real.log (N : ℝ)) * ‖G m‖ := by
            refine Finset.sum_le_sum fun m hm => ?_
            rw [norm_mul]
            have hm1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
            have hmN := le_trans (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2 (hy q)
            exact mul_le_mul_of_nonneg_right (norm_stdWeightVal_le f hm1 hmN) (norm_nonneg _)
        _ ≤ ∑ m ∈ (Finset.Icc 1 N).filter (fun m => m % q = a q % q),
              (1 + Real.log (N : ℝ)) * ‖G m‖ := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
            intro m hm
            simp only [Finset.mem_filter, Finset.mem_Icc] at hm ⊢
            exact ⟨⟨hm.1.1, le_trans hm.1.2 (hy q)⟩, hm.2⟩
        _ = (1 + Real.log (N : ℝ)) *
              ∑ m ∈ (Finset.Icc 1 N).filter (fun m => m % q = a q % q), ‖G m‖ := by
            rw [← Finset.mul_sum]
    calc ∑ q ∈ Finset.Icc 1 Q, maxAPMod N q (sumAP (stdWeightVal f) G)
        ≤ ∑ q ∈ Finset.Icc 1 Q, (1 + Real.log (N : ℝ)) *
            ∑ n ∈ (Finset.Icc 1 N).filter (fun n => n % q = a q % q), ‖G n‖ :=
          Finset.sum_le_sum hq_le
      _ = (1 + Real.log (N : ℝ)) * ∑ q ∈ Finset.Icc 1 Q,
            ∑ n ∈ Finset.Icc 1 N, (if n % q = a q % q then ‖G n‖ else 0) := by
          rw [← Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun q _ => by rw [Finset.sum_filter]
      _ = (1 + Real.log (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, (w n : ℝ) * ‖G n‖ := by
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  -- Step 2: Second moment of w(n) via CRT pair counting
  have hw2 : ∑ n ∈ Finset.Icc 1 N, (w n : ℝ) ^ 2 ≤ 4 * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 4 := by
    have hexpand : ∑ n ∈ Finset.Icc 1 N, (w n : ℝ) ^ 2 =
        ∑ q₁ ∈ Finset.Icc 1 Q, ∑ q₂ ∈ Finset.Icc 1 Q,
          (((Finset.Icc 1 N).filter (fun n => n % q₁ = a q₁ % q₁ ∧ n % q₂ = a q₂ % q₂)).card : ℝ) := by
      have hsq : ∀ n : ℕ, (w n : ℝ) ^ 2 =
          ∑ q₁ ∈ Finset.Icc 1 Q, ∑ q₂ ∈ Finset.Icc 1 Q,
            (if n % q₁ = a q₁ % q₁ ∧ n % q₂ = a q₂ % q₂ then (1 : ℝ) else 0) := by
        intro n
        have h1 : (w n : ℝ) = ∑ q ∈ Finset.Icc 1 Q, (if n % q = a q % q then (1 : ℝ) else 0) := by
          simp [w]
        rw [sq, h1, Finset.sum_mul]
        refine Finset.sum_congr rfl fun q₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q₂ _ => ?_
        by_cases h1 : n % q₁ = a q₁ % q₁ <;> by_cases h2 : n % q₂ = a q₂ % q₂ <;> simp [h1, h2]
      simp_rw [hsq]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q₂ _ => ?_
      simp
    rw [hexpand]
    have hQ2_le : (Q : ℝ) ^ 2 ≤ (N : ℝ) := by
      have := pow_le_pow_left₀ (Nat.cast_nonneg Q) hQ 2
      rwa [Real.sq_sqrt hNpos.le] at this
    have hmaxQ_le : (max Q 1 : ℝ) ≤ (N : ℝ) := by
      have hQ_le_N : (Q : ℝ) ≤ (N : ℝ) := by
        calc (Q : ℝ) ≤ Real.sqrt (N : ℝ) := hQ
          _ ≤ (N : ℝ) := by
            rw [Real.sqrt_le_iff]; exact ⟨hNpos.le, by nlinarith⟩
      exact max_le hQ_le_N hN1
    have hlogQ_le : 1 + Real.log (max Q 1 : ℝ) ≤ 1 + Real.log (N : ℝ) := by
      have hpos : (0 : ℝ) < (max Q 1 : ℝ) := by positivity
      linarith [Real.log_le_log hpos hmaxQ_le]
    have hlcm_sum : ∑ q₁ ∈ Finset.Icc 1 Q, ∑ q₂ ∈ Finset.Icc 1 Q, (1 : ℝ) / (Nat.lcm q₁ q₂ : ℝ) ≤
        (1 + Real.log (N : ℝ)) ^ 3 :=
      (sum_inv_lcm_le Q).trans (pow_le_pow_left₀ (by
        have : 0 ≤ Real.log (max Q 1 : ℝ) := Real.log_nonneg (le_max_right _ _)
        linarith) hlogQ_le 3)
    have h1 : ∑ q₁ ∈ Finset.Icc 1 Q, ∑ q₂ ∈ Finset.Icc 1 Q,
          (((Finset.Icc 1 N).filter (fun n => n % q₁ = a q₁ % q₁ ∧ n % q₂ = a q₂ % q₂)).card : ℝ) ≤
        (N : ℝ) * (∑ q₁ ∈ Finset.Icc 1 Q, ∑ q₂ ∈ Finset.Icc 1 Q, (1 : ℝ) / (Nat.lcm q₁ q₂ : ℝ)) +
          (Q : ℝ) ^ 2 := by
      have hle : ∑ q₁ ∈ Finset.Icc 1 Q, ∑ q₂ ∈ Finset.Icc 1 Q,
            (((Finset.Icc 1 N).filter (fun n => n % q₁ = a q₁ % q₁ ∧ n % q₂ = a q₂ % q₂)).card : ℝ) ≤
          ∑ q₁ ∈ Finset.Icc 1 Q, ∑ q₂ ∈ Finset.Icc 1 Q, ((N : ℝ) / (Nat.lcm q₁ q₂ : ℝ) + 1) := by
        refine Finset.sum_le_sum fun q₁ hq₁ => Finset.sum_le_sum fun q₂ hq₂ => ?_
        exact card_crt_pair_le N q₁ q₂ (a q₁) (a q₂) (Finset.mem_Icc.mp hq₁).1 (Finset.mem_Icc.mp hq₂).1
      refine hle.trans (le_of_eq ?_)
      simp_rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
      have hcardQ : ((Q + 1 - 1 : ℕ) : ℝ) = (Q : ℝ) := by simp
      have hdiv : ∀ q₁ q₂ : ℕ, (N : ℝ) / (Nat.lcm q₁ q₂ : ℝ) = (N : ℝ) * ((1 : ℝ) / (Nat.lcm q₁ q₂ : ℝ)) := by
        intro q₁ q₂; ring
      simp_rw [hcardQ, hdiv, ← Finset.mul_sum]
      ring
    have hℓ1 : (1 : ℝ) ≤ 1 + Real.log (N : ℝ) := by linarith
    have hℓ3_le : (1 + Real.log (N : ℝ)) ^ 3 ≤ (1 + Real.log (N : ℝ)) ^ 4 := by
      rw [pow_succ]; nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ 1 + Real.log (N : ℝ)) 3]
    have h1_le_ℓ4 : (1 : ℝ) ≤ (1 + Real.log (N : ℝ)) ^ 4 := one_le_pow₀ hℓ1
    nlinarith
  -- Step 3: Cauchy–Schwarz
  have hcs : ∑ n ∈ Finset.Icc 1 N, (w n : ℝ) * ‖G n‖ ≤
      2 * (1 + Real.log (N : ℝ)) ^ 2 * Real.sqrt (N : ℝ) *
        Real.sqrt (∑ n ∈ Finset.Icc 1 N, ‖G n‖ ^ 2) := by
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 N) (fun n => (w n : ℝ)) (fun n => ‖G n‖)
    have hnn : 0 ≤ ∑ n ∈ Finset.Icc 1 N, (w n : ℝ) * ‖G n‖ :=
      Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)
    have hG_nn : 0 ≤ ∑ n ∈ Finset.Icc 1 N, ‖G n‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hprod : (∑ n ∈ Finset.Icc 1 N, (w n : ℝ) * ‖G n‖) ^ 2 ≤
        (4 * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 4) * (∑ n ∈ Finset.Icc 1 N, ‖G n‖ ^ 2) :=
      hsq.trans (mul_le_mul_of_nonneg_right hw2 hG_nn)
    rw [← Real.sqrt_sq hnn]
    calc Real.sqrt ((∑ n ∈ Finset.Icc 1 N, (w n : ℝ) * ‖G n‖) ^ 2)
        ≤ Real.sqrt ((4 * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 4) *
            (∑ n ∈ Finset.Icc 1 N, ‖G n‖ ^ 2)) := Real.sqrt_le_sqrt hprod
      _ = Real.sqrt (4 * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 4) *
            Real.sqrt (∑ n ∈ Finset.Icc 1 N, ‖G n‖ ^ 2) :=
          Real.sqrt_mul (by positivity) _
      _ = 2 * (1 + Real.log (N : ℝ)) ^ 2 * Real.sqrt (N : ℝ) *
            Real.sqrt (∑ n ∈ Finset.Icc 1 N, ‖G n‖ ^ 2) := by
          congr 1
          have h4 : 4 * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 4 =
              (2 * (1 + Real.log (N : ℝ)) ^ 2) ^ 2 * (N : ℝ) := by ring
          rw [h4, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  calc ∑ q ∈ Finset.Icc 1 Q, maxAPMod N q (sumAP (stdWeightVal f) G)
      ≤ (1 + Real.log (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, (w n : ℝ) * ‖G n‖ := hstep1
    _ ≤ (1 + Real.log (N : ℝ)) * (2 * (1 + Real.log (N : ℝ)) ^ 2 * Real.sqrt (N : ℝ) *
          Real.sqrt (∑ n ∈ Finset.Icc 1 N, ‖G n‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hcs (by linarith)
    _ = 2 * (1 + Real.log (N : ℝ)) ^ 3 * Real.sqrt (N : ℝ) *
          Real.sqrt (∑ n ∈ Finset.Icc 1 N, ‖G n‖ ^ 2) := by ring

end B7WireCore

#print axioms B7WireCore.spec1_middleBlock_of_weil
#print axioms B7WireCore.crt_l2_ap_bound
