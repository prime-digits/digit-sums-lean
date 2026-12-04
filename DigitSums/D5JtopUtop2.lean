import DigitSums.D5JtopUtop

/-!
# D5, Theorem `thm:jtop-Utop`, part 2: Lemmas 11* and 10* with (7) at the pairs they use

Copies of `UstarLemma11.inner_bound`, `cbound`, `lemma11`, `corL10`, `lemma10_lam0` (suffix `_w`)
in which the global hypothesis `InF γ 10 f` is replaced by (7) at the pairs the proof uses:
`(μ₀, λ)` (for (26), Parseval) and `(μ₀, λ + ρ₃)` with `ρ₃ ≥ 1`, `4ρ₃ + 2(μ₁ - μ₀) ≤ λ` (Step 5;
the bound on `ρ₃` is (26) at `λ`: `2ρ₃ ≤ γ(λ) - (μ₁ - μ₀) ≤ λ/2 - (μ₁ - μ₀)`).
At `λ₀ = 2ρ + 2ρ'` (Lemma 10*, `lemma10_lam0_w`) this is `ρ₃ ≤ (ρ - ρ')/2`, i.e. the paper's
`ρ₃ ≤ ½(γ_II(λ₀) - 2ρ') ≤ ρ/2`.

Status: Lean-checked (kernel); statement fidelity not yet refereed.
-/

namespace DigitSums.D5JtopUtop

open Finset Real DigitSums DigitSums.UstarDefs DigitSums.UstarTools ComplexConjugate
open DigitSums.UstarLemma11

/-- `UstarLemma11.inner_bound` with (7) only at `(μ₀, λ + ρ)`. -/
theorem inner_bound_w {γ : ℝ → ℝ} (hmono : Monotone γ) {f : ℕ → ℂ}
    {μ₀ d m ρ lam : ℕ} (hlam : lam = d + m) (hρ : 1 ≤ ρ)
    (hF : Fpair γ f μ₀ (lam + ρ)) (s : ℝ) {u₀ w : ℕ} (hu₀ : u₀ < 2 ^ d)
    (hw : w < 2 ^ ρ) :
    ‖∑ u₁ ∈ range (2 ^ m), phi f μ₀ s (2 ^ d * u₁ + u₀ + w * 2 ^ lam)‖ ≤
      2 ^ m * ((2 : ℝ) ^ ((ρ : ℝ) + d - γ lam) * (1 + Real.log ((2 : ℝ) ^ (m + ρ)))) := by
  obtain ⟨P', hP'⟩ : ∃ P' : ℕ, P' = 2 ^ (lam + ρ) := ⟨_, rfl⟩
  have hP'0 : 0 < P' := by rw [hP']; positivity
  have hP'R : (P' : ℝ) = (2 : ℝ) ^ d * 2 ^ (m + ρ) := by
    rw [hP', hlam]; push_cast; rw [← pow_add]; congr 1; ring
  -- the arguments stay below `P'`
  have hn : ∀ u₁ < 2 ^ m, 2 ^ d * u₁ + u₀ + w * 2 ^ lam < P' := by
    intro u₁ hu₁
    have h1 : 2 ^ d * u₁ + u₀ < 2 ^ lam := by
      have : 2 ^ d * u₁ + u₀ < 2 ^ d * (u₁ + 1) := by rw [mul_add, mul_one]; omega
      calc _ < 2 ^ d * (u₁ + 1) := this
        _ ≤ 2 ^ d * 2 ^ m := Nat.mul_le_mul_left _ hu₁
        _ = 2 ^ lam := by rw [hlam, pow_add]
    calc 2 ^ d * u₁ + u₀ + w * 2 ^ lam < 2 ^ lam + w * 2 ^ lam := by omega
      _ = (w + 1) * 2 ^ lam := by ring
      _ ≤ 2 ^ ρ * 2 ^ lam := Nat.mul_le_mul_right _ hw
      _ = P' := by rw [hP', pow_add, mul_comm]
  obtain ⟨B, hB⟩ : ∃ B : ℕ → ℂ,
      B = fun l : ℕ => (P' : ℂ)⁻¹ * ∑ u ∈ range P', phi f μ₀ s u * ee (-((u : ℝ) * l / P')) :=
    ⟨_, rfl⟩
  -- (ii) Fourier inversion and exchange
  have hinv : ∑ u₁ ∈ range (2 ^ m), phi f μ₀ s (2 ^ d * u₁ + u₀ + w * 2 ^ lam) =
      ∑ l ∈ range P', B l * ∑ u₁ ∈ range (2 ^ m),
        ee (((2 ^ d * u₁ + u₀ + w * 2 ^ lam : ℕ) : ℝ) * l / P') := by
    rw [sum_congr rfl (fun u₁ hu₁ => UstarLemma11.fourier_inv hP'0 (phi f μ₀ s) (hn u₁ (mem_range.1 hu₁))),
      sum_comm]
    refine sum_congr rfl (fun l _ => ?_)
    rw [hB]; exact (mul_sum _ _ _).symm
  -- (iii) the factor `B`
  have hBb : ∀ l, ‖B l‖ ≤ (2 : ℝ) ^ (-γ lam) := by
    intro l
    have e : B l = ((2 : ℂ) ^ (lam + ρ))⁻¹ * ∑ u ∈ range (2 ^ (lam + ρ)),
        f (u * 2 ^ μ₀) * ee (-((u : ℝ) * (s + l / P'))) := by
      have hc : (P' : ℂ) = (2 : ℂ) ^ (lam + ρ) := by rw [hP']; push_cast; ring
      rw [hB]
      dsimp only
      rw [hc, ← hP']
      refine congrArg (fun z => ((2 : ℂ) ^ (lam + ρ))⁻¹ * z) (sum_congr rfl (fun u _ => ?_))
      simp only [phi]
      rw [mul_assoc, ← ee_add]
      refine congrArg (fun x => f (u * 2 ^ μ₀) * ee x) ?_
      ring
    rw [e]
    refine (Fpair_norm hF _).trans ?_
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    apply neg_le_neg
    apply hmono
    exact_mod_cast Nat.le_add_right lam ρ
  -- (iv) the factor `A`
  have hAb : ∀ l, ‖∑ u₁ ∈ range (2 ^ m), ee (((2 ^ d * u₁ + u₀ + w * 2 ^ lam : ℕ) : ℝ) * l / P')‖ ≤
      minSin ((2 ^ m : ℕ) : ℝ) ((l : ℝ) / (2 : ℝ) ^ (m + ρ)) := by
    intro l
    have e : ∑ u₁ ∈ range (2 ^ m), ee (((2 ^ d * u₁ + u₀ + w * 2 ^ lam : ℕ) : ℝ) * l / P') =
        ee (((u₀ + w * 2 ^ lam : ℕ) : ℝ) * l / P') *
          ∑ u₁ ∈ range (2 ^ m), ee ((u₁ : ℝ) * ((l : ℝ) / (2 : ℝ) ^ (m + ρ))) := by
      rw [mul_sum]
      refine sum_congr rfl (fun u₁ _ => ?_)
      rw [← ee_add]; congr 1
      rw [hP'R]; push_cast; field_simp; ring
    rw [e, norm_mul, norm_ee, one_mul]
    exact geom_range_le _ _
  -- (v) the sum over `ℓ`
  have hper : ∑ l ∈ range P', minSin ((2 ^ m : ℕ) : ℝ) ((l : ℝ) / (2 : ℝ) ^ (m + ρ)) =
      2 ^ d * ∑ j ∈ range (2 ^ (m + ρ)), minSin ((2 ^ m : ℕ) : ℝ) ((j : ℝ) / (2 : ℝ) ^ (m + ρ)) := by
    have e : P' = 2 ^ (m + ρ) * 2 ^ d := by rw [hP', hlam, ← pow_add]; congr 1; ring
    rw [e, UstarLemma11.sum_range_mul_split]
    rw [sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => by
      rw [show (((2 ^ (m + ρ) * i + j : ℕ) : ℝ) / (2 : ℝ) ^ (m + ρ)) = (j : ℝ) / (2 : ℝ) ^ (m + ρ) +
        ((i : ℤ) : ℝ) by push_cast; field_simp; ring, minSin_add_int]))]
    rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
  have hms : ∑ j ∈ range (2 ^ (m + ρ)), minSin ((2 ^ m : ℕ) : ℝ) ((j : ℝ) / (2 : ℝ) ^ (m + ρ)) ≤
      (2 : ℝ) ^ (m + ρ) * (1 + Real.log ((2 : ℝ) ^ (m + ρ))) := by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hρ
    have := minsum_pow (m + r) (N := ((2 ^ m : ℕ) : ℝ)) (by positivity)
      (by push_cast; exact pow_le_pow_right₀ (by norm_num) (Nat.le_add_right m r))
    rw [show m + (1 + r) = m + r + 1 by ring]
    exact this
  have hmin0 : ∀ l : ℕ, 0 ≤ minSin ((2 ^ m : ℕ) : ℝ) ((l : ℝ) / (2 : ℝ) ^ (m + ρ)) :=
    fun l => minSin_nonneg (by positivity) _
  rw [hinv]
  calc ‖∑ l ∈ range P', B l * ∑ u₁ ∈ range (2 ^ m),
          ee (((2 ^ d * u₁ + u₀ + w * 2 ^ lam : ℕ) : ℝ) * l / P')‖
      ≤ ∑ l ∈ range P', ‖B l * ∑ u₁ ∈ range (2 ^ m),
          ee (((2 ^ d * u₁ + u₀ + w * 2 ^ lam : ℕ) : ℝ) * l / P')‖ := norm_sum_le _ _
    _ ≤ ∑ l ∈ range P', (2 : ℝ) ^ (-γ lam) *
          minSin ((2 ^ m : ℕ) : ℝ) ((l : ℝ) / (2 : ℝ) ^ (m + ρ)) := by
        refine sum_le_sum (fun l _ => ?_)
        rw [norm_mul]
        exact mul_le_mul (hBb l) (hAb l) (norm_nonneg _) (by positivity)
    _ = (2 : ℝ) ^ (-γ lam) * (2 ^ d *
          ∑ j ∈ range (2 ^ (m + ρ)), minSin ((2 ^ m : ℕ) : ℝ) ((j : ℝ) / (2 : ℝ) ^ (m + ρ))) := by
        rw [← mul_sum, hper]
    _ ≤ (2 : ℝ) ^ (-γ lam) * (2 ^ d * ((2 : ℝ) ^ (m + ρ) * (1 + Real.log ((2 : ℝ) ^ (m + ρ))))) := by
        gcongr
    _ = 2 ^ m * ((2 : ℝ) ^ ((ρ : ℝ) + d - γ lam) * (1 + Real.log ((2 : ℝ) ^ (m + ρ)))) := by
        rw [two_rpow_split, pow_add]; ring


/-- `UstarLemma11.cbound` with (7) only at `(μ₀, λ + ρ)`. -/
theorem cbound_w {γ : ℝ → ℝ} (hmono : Monotone γ) {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ = 1)
    {μ₀ μ₁ d m ρ lam : ℕ} (hμ₁ : μ₁ = μ₀ + d) (hlam : lam = d + m)
    (hρ : 1 ≤ ρ) (hF : Fpair γ f μ₀ (lam + ρ)) (s : ℝ) {w : ℕ} (hw : w < 2 ^ ρ) :
    ‖cl f μ₀ μ₁ lam ρ w s‖ ≤ (2 : ℝ) ^ ((ρ : ℝ) + d - γ lam) * (1 + Real.log ((2 : ℝ) ^ (m + ρ))) := by
  set X := (2 : ℝ) ^ ((ρ : ℝ) + d - γ lam) * (1 + Real.log ((2 : ℝ) ^ (m + ρ))) with hX
  set ω : ℂ := conj (f ((w * 2 ^ (μ₀ + lam)) % 2 ^ (μ₀ + lam + ρ))) * ee ((w : ℝ) * 2 ^ lam * s)
    with hω
  have hωn : ‖ω‖ = 1 := by rw [hω, norm_mul, RCLike.norm_conj, hf, norm_ee, one_mul]
  have hterm : ∀ u₁ < 2 ^ m, ∀ u₀ < 2 ^ d,
      f (((2 ^ d * u₁ + u₀) * 2 ^ μ₀ + w * 2 ^ (μ₀ + lam)) % 2 ^ (μ₀ + lam + ρ)) *
        conj (f ((w * 2 ^ (μ₀ + lam)) % 2 ^ (μ₀ + lam + ρ))) *
        conj (f (((2 ^ d * u₁ + u₀) * 2 ^ μ₀) % 2 ^ μ₁)) *
        ee (-(((2 ^ d * u₁ + u₀ : ℕ) : ℝ) * s)) =
      ω * conj (f ((u₀ * 2 ^ μ₀) % 2 ^ μ₁)) * phi f μ₀ s (2 ^ d * u₁ + u₀ + w * 2 ^ lam) := by
    intro u₁ hu₁ u₀ hu₀
    have hlt := n_lt hlam hu₀ hu₁ hw
    have e1 : ((2 ^ d * u₁ + u₀) * 2 ^ μ₀ + w * 2 ^ (μ₀ + lam)) % 2 ^ (μ₀ + lam + ρ) =
        (2 ^ d * u₁ + u₀ + w * 2 ^ lam) * 2 ^ μ₀ := by
      have : (2 ^ d * u₁ + u₀ + w * 2 ^ lam) * 2 ^ μ₀ < 2 ^ (μ₀ + lam + ρ) := by
        rw [show μ₀ + lam + ρ = (lam + ρ) + μ₀ by ring, pow_add]
        exact Nat.mul_lt_mul_of_pos_right hlt (by positivity)
      rw [← Nat.mod_eq_of_lt this, pow_add]; congr 1; ring
    have e2 : ((2 ^ d * u₁ + u₀) * 2 ^ μ₀) % 2 ^ μ₁ = (u₀ * 2 ^ μ₀) % 2 ^ μ₁ := by
      rw [show (2 ^ d * u₁ + u₀) * 2 ^ μ₀ = u₀ * 2 ^ μ₀ + u₁ * 2 ^ μ₁ by rw [hμ₁, pow_add]; ring,
        Nat.add_mul_mod_self_right]
    rw [e1, e2, hω]
    simp only [phi]
    have e3 : ee (-(((2 ^ d * u₁ + u₀ : ℕ) : ℝ) * s)) =
        ee (-(((2 ^ d * u₁ + u₀ + w * 2 ^ lam : ℕ) : ℝ) * s)) * ee ((w : ℝ) * 2 ^ lam * s) := by
      rw [← ee_add]; congr 1; push_cast; ring
    rw [e3]; ring
  have hsplit : cl f μ₀ μ₁ lam ρ w s = ((2 : ℂ) ^ lam)⁻¹ * ∑ u₀ ∈ range (2 ^ d),
      ω * conj (f ((u₀ * 2 ^ μ₀) % 2 ^ μ₁)) *
        ∑ u₁ ∈ range (2 ^ m), phi f μ₀ s (2 ^ d * u₁ + u₀ + w * 2 ^ lam) := by
    unfold cl
    rw [show 2 ^ lam = 2 ^ d * 2 ^ m by rw [hlam, pow_add], UstarLemma11.sum_range_mul_split]
    rw [← show 2 ^ lam = 2 ^ d * 2 ^ m by rw [hlam, pow_add]]
    congr 1
    rw [sum_congr rfl (fun u₁ hu₁ => sum_congr rfl (fun u₀ hu₀ =>
      hterm u₁ (mem_range.1 hu₁) u₀ (mem_range.1 hu₀))), sum_comm]
    refine sum_congr rfl (fun u₀ _ => ?_)
    rw [mul_sum]
  rw [hsplit, norm_two_pow_inv_mul]
  have hb : ∀ u₀ ∈ range (2 ^ d), ‖ω * conj (f ((u₀ * 2 ^ μ₀) % 2 ^ μ₁)) *
      ∑ u₁ ∈ range (2 ^ m), phi f μ₀ s (2 ^ d * u₁ + u₀ + w * 2 ^ lam)‖ ≤ 2 ^ m * X := by
    intro u₀ hu₀
    rw [norm_mul, norm_mul, hωn, RCLike.norm_conj, hf, one_mul, one_mul]
    exact inner_bound_w hmono hlam hρ hF s (mem_range.1 hu₀) hw
  calc ((2 : ℝ) ^ lam)⁻¹ * ‖∑ u₀ ∈ range (2 ^ d), ω * conj (f ((u₀ * 2 ^ μ₀) % 2 ^ μ₁)) *
        ∑ u₁ ∈ range (2 ^ m), phi f μ₀ s (2 ^ d * u₁ + u₀ + w * 2 ^ lam)‖
      ≤ ((2 : ℝ) ^ lam)⁻¹ * ∑ u₀ ∈ range (2 ^ d), (2 ^ m * X) := by
        gcongr
        exact (norm_sum_le _ _).trans (sum_le_sum hb)
    _ = X := by
        rw [sum_const, card_range, nsmul_eq_mul, hlam, pow_add]; push_cast
        field_simp


/-- **Lemma 11*** with (7) only at `(μ₀, λ)` and at `(μ₀, λ + r)`, `r ≥ 1`, `4r + 2(μ₁ - μ₀) ≤ λ`
(copy of `UstarLemma11.lemma11`). -/
theorem lemma11_w {C : ℝ} (hC : 1 ≤ C) {γ : ℝ → ℝ} (hmono : Monotone γ) {f : ℕ → ℂ}
    (hf : ∀ n, ‖f n‖ = 1) (hcarry : CarryConst C f) {μ₀ μ₁ μ₂ lam : ℕ}
    (h01 : μ₀ ≤ μ₁) (h12 : μ₁ ≤ μ₂) (ha1 : μ₁ - μ₀ ≤ lam) (ha2 : 5 * lam ≤ 4 * (μ₂ - μ₀))
    (hb : μ₀ ≤ 10 * lam) (hF0 : Fpair γ f μ₀ lam)
    (hFr : ∀ r : ℕ, 1 ≤ r → 4 * r + 2 * (μ₁ - μ₀) ≤ lam → Fpair γ f μ₀ (lam + r)) (t : ℝ) :
    ∑ k ∈ range (2 ^ (μ₂ - μ₀ - lam)),
        ‖ghat (μ₂ - μ₀) (fun u => fmu12 f μ₁ μ₂ ((u : ℤ) * 2 ^ μ₀)) ((k : ℝ) + t)‖ ^ 2 ≤
      18 * C * (1 + Real.log ((2 : ℝ) ^ (μ₂ - μ₁))) ^ 2 * (2 : ℝ) ^ (-((γ lam - μ₁ + μ₀) / 2)) := by
  obtain ⟨d, hd⟩ : ∃ d, μ₁ = μ₀ + d := ⟨μ₁ - μ₀, by omega⟩
  obtain ⟨m, hlam⟩ : ∃ m, lam = d + m := ⟨lam - d, by omega⟩
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, μ₂ - μ₀ = lam + Λ := ⟨μ₂ - μ₀ - lam, by omega⟩
  have hμ₂ : μ₂ = μ₀ + lam + Λ := by omega
  have hk : μ₂ - μ₀ - lam = Λ := by omega
  have h21 : μ₂ - μ₁ = m + Λ := by omega
  set L := 1 + Real.log ((2 : ℝ) ^ (μ₂ - μ₁)) with hL
  set e := (γ lam - μ₁ + μ₀) / 2 with he
  have hlog0 : 0 ≤ Real.log ((2 : ℝ) ^ (μ₂ - μ₁)) := Real.log_nonneg (one_le_pow₀ (by norm_num))
  have hL1 : 1 ≤ L := by linarith
  have hC0 : 0 ≤ C := by linarith
  have hg1 : ∀ u, ‖(fun u : ℕ => fmu12 f μ₁ μ₂ ((u : ℤ) * 2 ^ μ₀)) u‖ = 1 :=
    fun u => norm_fmu12 hf _ _ _
  have hbase : 2 ≤ 18 * C * L ^ 2 := by nlinarith
  rw [hk, hΛ]
  by_cases he1 : e < 1
  · -- Case `e < 1`: the trivial bound via (92)
    have h1 : ∑ k ∈ range (2 ^ Λ),
        ‖ghat (lam + Λ) (fun u => fmu12 f μ₁ μ₂ ((u : ℤ) * 2 ^ μ₀)) ((k : ℝ) + t)‖ ^ 2 ≤ 1 := by
      rw [← UstarTools.parseval_unimodular (lam + Λ) (fun u _ => hg1 u) t]
      exact sum_le_sum_of_subset_of_nonneg
        (range_mono (pow_le_pow_right₀ (by norm_num) (by omega))) (fun _ _ _ => by positivity)
    have h2 : (1 : ℝ) ≤ 2 * (2 : ℝ) ^ (-e) := by
      have : (2 : ℝ) ^ (-(1 : ℝ)) ≤ (2 : ℝ) ^ (-e) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      rw [Real.rpow_neg_one] at this; linarith
    calc _ ≤ (1 : ℝ) := h1
      _ ≤ 2 * (2 : ℝ) ^ (-e) := h2
      _ ≤ 18 * C * L ^ 2 * (2 : ℝ) ^ (-e) := by gcongr
  · -- Case `e ≥ 1`: `ρ₃ = ⌊e⌋`
    push Not at he1
    set ρ := ⌊e⌋₊ with hρdef
    have he0 : 0 ≤ e := by linarith
    have hρ1 : 1 ≤ ρ := Nat.le_floor (by exact_mod_cast he1)
    have hρe : (ρ : ℝ) ≤ e := Nat.floor_le he0
    have heρ : e < ρ + 1 := Nat.lt_floor_add_one e
    have hγhalf := gamma_le_half_pair hf hF0
    have hd' : (μ₁ : ℝ) = μ₀ + d := by rw [hd]; push_cast; ring
    have he' : e = (γ lam - d) / 2 := by rw [he, hd']; ring
    -- admissibility (95)
    have h4ρ : 4 * ρ ≤ lam := by
      have : (4 * ρ : ℝ) ≤ lam := by
        have : (d : ℝ) ≥ 0 := by positivity
        rw [he'] at hρe; linarith
      exact_mod_cast this
    have hρΛ : ρ ≤ Λ := by omega
    have hFρ : Fpair γ f μ₀ (lam + ρ) := by
      refine hFr ρ hρ1 ?_
      have h1 : (4 * ρ + 2 * d : ℝ) ≤ lam := by rw [he'] at hρe; linarith
      have h2 : μ₁ - μ₀ = d := by omega
      rw [h2]; exact_mod_cast h1
    -- the decomposition
    have hsplit : ∀ k : ℕ, ‖ghat (lam + Λ) (fun u => fmu12 f μ₁ μ₂ ((u : ℤ) * 2 ^ μ₀))
        ((k : ℝ) + t)‖ ^ 2 ≤ 2 * ‖ghat (lam + Λ) (a1 f μ₀ μ₁ lam ρ) ((k : ℝ) + t)‖ ^ 2 +
          2 * ‖ghat (lam + Λ) (a2 f μ₀ μ₁ lam ρ) ((k : ℝ) + t)‖ ^ 2 := by
      intro k
      rw [ghat_add_of_eq (g := fun u => fmu12 f μ₁ μ₂ ((u : ℤ) * 2 ^ μ₀))
        (a := a1 f μ₀ μ₁ lam ρ) (b := a2 f μ₀ μ₁ lam ρ)
        (fun w hw => gfun_eq (μ₀ := μ₀) (μ₁ := μ₁) (ρ := ρ) hf (by omega) hμ₂ hw)]
      exact norm_add_sq_le _ _
    set Bst := (2 : ℝ) ^ ((ρ : ℝ) + d - γ lam) * (1 + Real.log ((2 : ℝ) ^ (m + ρ))) with hBst
    have hG1 := G1_abstract Λ ρ (Fv := Fv f μ₀ lam) (fun v => hf _)
      (fun t' w => cl f μ₀ μ₁ lam ρ w (t' / 2 ^ (lam + Λ))) (Bst := Bst)
      (fun t' w hw => cbound_w hmono hf hd hlam hρ1 hFρ _ hw)
      (ghat (lam + Λ) (a1 f μ₀ μ₁ lam ρ)) (fun t' => G1_form f μ₀ μ₁ lam Λ ρ t') t
    have hG2 := G2_bound hC0 hf hcarry (μ₀ := μ₀) (μ₁ := μ₁) (lam := lam) hρΛ t
    have hBL : Bst ≤ (2 : ℝ) ^ ((ρ : ℝ) + d - γ lam) * L := by
      rw [hBst, hL]
      gcongr
      · exact one_le_two
      · rw [h21]; omega
    have hB0 : 0 ≤ Bst := by
      rw [hBst]; have : 0 ≤ Real.log ((2 : ℝ) ^ (m + ρ)) := Real.log_nonneg (one_le_pow₀ (by norm_num))
      positivity
    -- exponent bookkeeping
    have hexp1 : (2 : ℝ) ^ ρ * ((2 : ℝ) ^ ((ρ : ℝ) + d - γ lam)) ^ 2 ≤ (2 : ℝ) ^ (-e) := by
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_add (by norm_num)]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      rw [he'] at hρe ⊢; push_cast; linarith
    have hexp2 : (2 : ℝ) ^ (-(ρ : ℝ)) ≤ 2 * (2 : ℝ) ^ (-e) := by
      have : (2 : ℝ) ^ (-(ρ : ℝ)) ≤ (2 : ℝ) ^ (1 + -e) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      rwa [Real.rpow_add (by norm_num), Real.rpow_one] at this
    have hPe : 0 < (2 : ℝ) ^ (-e) := by positivity
    calc ∑ k ∈ range (2 ^ Λ),
          ‖ghat (lam + Λ) (fun u => fmu12 f μ₁ μ₂ ((u : ℤ) * 2 ^ μ₀)) ((k : ℝ) + t)‖ ^ 2
        ≤ ∑ k ∈ range (2 ^ Λ), (2 * ‖ghat (lam + Λ) (a1 f μ₀ μ₁ lam ρ) ((k : ℝ) + t)‖ ^ 2 +
          2 * ‖ghat (lam + Λ) (a2 f μ₀ μ₁ lam ρ) ((k : ℝ) + t)‖ ^ 2) := sum_le_sum (fun k _ => hsplit k)
      _ = 2 * ∑ k ∈ range (2 ^ Λ), ‖ghat (lam + Λ) (a1 f μ₀ μ₁ lam ρ) ((k : ℝ) + t)‖ ^ 2 +
          2 * ∑ k ∈ range (2 ^ Λ), ‖ghat (lam + Λ) (a2 f μ₀ μ₁ lam ρ) ((k : ℝ) + t)‖ ^ 2 := by
        rw [sum_add_distrib, mul_sum, mul_sum]
      _ ≤ 2 * (2 ^ ρ * Bst ^ 2) + 2 * (4 * C * (2 : ℝ) ^ (-(ρ : ℝ))) := by gcongr
      _ ≤ 2 * (2 ^ ρ * ((2 : ℝ) ^ ((ρ : ℝ) + d - γ lam) * L) ^ 2) +
          2 * (4 * C * (2 * (2 : ℝ) ^ (-e))) := by gcongr
      _ = 2 * L ^ 2 * ((2 : ℝ) ^ ρ * ((2 : ℝ) ^ ((ρ : ℝ) + d - γ lam)) ^ 2) +
          16 * C * (2 : ℝ) ^ (-e) := by ring
      _ ≤ 2 * L ^ 2 * (2 : ℝ) ^ (-e) + 16 * C * (2 : ℝ) ^ (-e) := by gcongr
      _ = (2 * L ^ 2 + 16 * C) * (2 : ℝ) ^ (-e) := by ring
      _ ≤ 18 * C * L ^ 2 * (2 : ℝ) ^ (-e) := by
        have hL2 : 1 ≤ L ^ 2 := by nlinarith
        have h1 : 2 * L ^ 2 ≤ 2 * C * L ^ 2 := by nlinarith
        have h2 : 16 * C ≤ 16 * C * L ^ 2 := by nlinarith
        exact mul_le_mul_of_nonneg_right (by linarith) hPe.le


/-- Corollary L10* with (7) at the pairs of `lemma11_w`. -/
theorem corL10_w {C : ℝ} (hC : 1 ≤ C) {γ : ℝ → ℝ} (hmono : Monotone γ) {f : ℕ → ℂ}
    (hf : ∀ n, ‖f n‖ = 1) (hcarry : CarryConst C f) {μ₀ μ₁ μ₂ lam : ℕ}
    (h01 : μ₀ ≤ μ₁) (h12 : μ₁ ≤ μ₂) (ha1 : μ₁ - μ₀ ≤ lam) (ha2 : 5 * lam ≤ 4 * (μ₂ - μ₀))
    (hb : μ₀ ≤ 10 * lam) (hF0 : Fpair γ f μ₀ lam)
    (hFr : ∀ r : ℕ, 1 ≤ r → 4 * r + 2 * (μ₁ - μ₀) ≤ lam → Fpair γ f μ₀ (lam + r)) :
    ∑ h ∈ range (2 ^ (μ₂ - μ₀)), ∑ k ∈ range (2 ^ (μ₂ - μ₀ - lam)),
        ‖ghat (μ₂ - μ₀) (fun u => fmu12 f μ₁ μ₂ ((u : ℤ) * 2 ^ μ₀)) ((h : ℝ) + k) *
          ghat (μ₂ - μ₀) (fun u => fmu12 f μ₁ μ₂ ((u : ℤ) * 2 ^ μ₀)) h‖ ^ 2 ≤
      18 * C * (1 + Real.log ((2 : ℝ) ^ (μ₂ - μ₁))) ^ 2 * (2 : ℝ) ^ (-((γ lam - μ₁ + μ₀) / 2)) := by
  set g := fun u : ℕ => fmu12 f μ₁ μ₂ ((u : ℤ) * 2 ^ μ₀) with hg
  set X := 18 * C * (1 + Real.log ((2 : ℝ) ^ (μ₂ - μ₁))) ^ 2 *
    (2 : ℝ) ^ (-((γ lam - μ₁ + μ₀) / 2)) with hX
  have hpar := UstarTools.parseval_unimodular (μ₂ - μ₀) (g := g) (fun u _ => norm_fmu12 hf _ _ _) 0
  simp only [add_zero] at hpar
  calc ∑ h ∈ range (2 ^ (μ₂ - μ₀)), ∑ k ∈ range (2 ^ (μ₂ - μ₀ - lam)),
        ‖ghat (μ₂ - μ₀) g ((h : ℝ) + k) * ghat (μ₂ - μ₀) g h‖ ^ 2
      = ∑ h ∈ range (2 ^ (μ₂ - μ₀)), ‖ghat (μ₂ - μ₀) g h‖ ^ 2 *
          ∑ k ∈ range (2 ^ (μ₂ - μ₀ - lam)), ‖ghat (μ₂ - μ₀) g ((k : ℝ) + h)‖ ^ 2 := by
        refine sum_congr rfl (fun h _ => ?_)
        rw [mul_sum]
        refine sum_congr rfl (fun k _ => ?_)
        rw [norm_mul, mul_pow, add_comm (h : ℝ)]; ring
    _ ≤ ∑ h ∈ range (2 ^ (μ₂ - μ₀)), ‖ghat (μ₂ - μ₀) g h‖ ^ 2 * X := by
        gcongr with h hh
        exact lemma11_w hC hmono hf hcarry h01 h12 ha1 ha2 hb hF0 hFr h
    _ = X := by rw [← sum_mul, hpar, one_mul]


/-- **Lemma 10* at `λ₀ = 2ρ + 2ρ'`** with (7) only at `(μ₀, λ₀)` and `(μ₀, λ₀ + r)`,
`1 ≤ r`, `4r + 4ρ' ≤ λ₀` (copy of `UstarLemma11.lemma10_lam0`). -/
theorem lemma10_lam0_w {C : ℝ} (hC : 1 ≤ C) {γ : ℝ → ℝ} (hmono : Monotone γ) {f : ℕ → ℂ}
    (hf : ∀ n, ‖f n‖ = 1) (hcarry : CarryConst C f)
    {μ ρ ρ' μ₀ μ₁ μ₂ : ℕ} (hρ : 2 ≤ ρ) (hρ' : ρ' ≤ ρ)
    (hμ₂ : μ₂ = μ + 2 * ρ) (hμ₁ : μ₁ + 2 * ρ = μ) (hμ₀ : μ₀ + 2 * ρ' = μ₁)
    (hS2 : μ ≤ 15 * ρ + 14) (hF0 : Fpair γ f μ₀ (2 * ρ + 2 * ρ'))
    (hFr : ∀ r : ℕ, 1 ≤ r → 4 * r + 4 * ρ' ≤ 2 * ρ + 2 * ρ' →
      Fpair γ f μ₀ (2 * ρ + 2 * ρ' + r)) :
    ∑ h ∈ range (2 ^ (μ₂ - μ₀)), ∑ k ∈ range (2 ^ (2 * ρ)),
        ‖ghat (μ₂ - μ₀) (fun u => fmu12 f μ₁ μ₂ ((u : ℤ) * 2 ^ μ₀)) ((h : ℝ) + k) *
          ghat (μ₂ - μ₀) (fun u => fmu12 f μ₁ μ₂ ((u : ℤ) * 2 ^ μ₀)) h‖ ^ 2 ≤
      36 * C * (2 : ℝ) ^ (-((γ ((2 * ρ + 2 * ρ' : ℕ) : ℝ) - μ₁ + μ₀) / 2)) *
        Real.log ((2 : ℝ) ^ (μ₂ - μ₁)) ^ 2 := by
  have h01 : μ₀ ≤ μ₁ := by omega
  have h12 : μ₁ ≤ μ₂ := by omega
  have h4 : 4 ≤ μ₂ - μ₁ := by omega
  have hk : μ₂ - μ₀ - (2 * ρ + 2 * ρ') = 2 * ρ := by omega
  have h := corL10_w hC hmono hf hcarry (lam := 2 * ρ + 2 * ρ') h01 h12 (by omega) (by omega)
    (by omega) hF0 (fun r hr h => hFr r hr (by omega))
  rw [hk] at h
  refine h.trans ?_
  have hP : 0 < (2 : ℝ) ^ (-((γ ((2 * ρ + 2 * ρ' : ℕ) : ℝ) - μ₁ + μ₀) / 2)) := by positivity
  have := L_sq_le h4
  have hC0 : 0 ≤ C := by linarith
  calc 18 * C * (1 + Real.log ((2 : ℝ) ^ (μ₂ - μ₁))) ^ 2 *
        (2 : ℝ) ^ (-((γ ((2 * ρ + 2 * ρ' : ℕ) : ℝ) - μ₁ + μ₀) / 2))
      ≤ 18 * C * (2 * Real.log ((2 : ℝ) ^ (μ₂ - μ₁)) ^ 2) *
          (2 : ℝ) ^ (-((γ ((2 * ρ + 2 * ρ' : ℕ) : ℝ) - μ₁ + μ₀) / 2)) := by gcongr
    _ = _ := by ring



end DigitSums.D5JtopUtop

#print axioms DigitSums.D5JtopUtop.inner_bound_w
#print axioms DigitSums.D5JtopUtop.cbound_w
#print axioms DigitSums.D5JtopUtop.lemma11_w
#print axioms DigitSums.D5JtopUtop.corL10_w
#print axioms DigitSums.D5JtopUtop.lemma10_lam0_w
