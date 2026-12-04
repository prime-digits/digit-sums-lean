import DigitSums.D1Main

/-!
# D1 (three primes): wiring Lemma 6.1 into Proposition 6.3, Lemma 6.2, the tail identity,
# `eq:trunc`, and Theorem 1 from fewer hypotheses

Paper: `papers/D1-three-primes/digit_sums_three_primes.tex`, Sections 1.1, 2, 3, 6, 7.
Builds on `DigitSums.D1Main` (not edited).

* Part A: `expansion` (`Σ* ∏ w̃_i = Σ c₁c₂c₃ 𝒥*`), `toProp63Data` (Lemma 6.1 (i), (ii) for the
  concrete `𝒥*`, from P2 and P5, wired into `D1Main.Prop63Data`).
* Part B: `lemma62_first` (Lemma 6.2, first statement, from Lemma 6.1).
* Part C: `fourier_pdist`, `eq_kernel`, `eq_tail`, `eta_ell_cond`, `tail_identity` (the tail
  identity of Section 7).
* Part D: `sg_eq_sum_digit`, `eq_trunc` (display `eq:trunc`), `count_of_defs`.
* `C4_eventually` ((C4) for large `L`), `P4` (Vaaler, stated only).
* Part E: `thm_main_from_inputs`.
Not formalized here: the proof of `eq:reduced` (P1, detection integral, non-resonant bound),
Lemma 5.1 (a)–(d) from P4, Lemma 6.2's bounds for `ρ_i`, `V_i`, and (C0)–(C3) for large `L`.
-/

namespace DigitSums.D1Wiring

open Finset Real ArithmeticFunction DigitSums DigitSums.D1Main
open scoped Interval

/-! ## Part A: the frequency sum `𝒥*` in `Prop63Data` is the concrete one -/

/-- The `i`-th coordinate of a triple. -/
def cmp (u : ℕ × ℕ × ℕ) : Fin 3 → ℕ := ![u.1, u.2.1, u.2.2]

/-- The approximant `w̃_i(u_i) = Σ_{ϑ ∈ T_i} c_i(ϑ) e(ϑ u_i)` of Lemma 5.1. -/
noncomputable def wtil (T : Fin 3 → Finset ℝ) (c : Fin 3 → ℝ → ℂ) (i : Fin 3)
    (u : ℕ × ℕ × ℕ) : ℂ :=
  ∑ x ∈ T i, c i x * ee (x * cmp u i)

/-- The objects of Lemma 5.1 for one `β` (frequency grids `T_i`, coefficients `c_i`, errors
`ρ_i`, `V_i`), with the conclusions of Lemma 5.1 (a), (b), (e)–(g), the grid spacing
(`eq:grid` + (C1)), the parameter facts `ε₀ ≤ 1/4`, `δ ≤ 4Gη`, and the bounds of Lemma 6.2 for
`ρ_i`, `V_i`. Compared with `D1Main.Prop63Data`, the frequency sum `J`, its properties
(Lemma 6.1 (i), (ii)) and the expansion of `Σ* ∏ w̃_i` are **not** fields: `w̃_i` is the
trigonometric polynomial `wtil T c i` itself, and `J = 𝒥*` is supplied by `toProp63Data`. -/
structure L51Data (U : Finset (ℕ × ℕ × ℕ)) (w : Fin 3 → ℕ × ℕ × ℕ → ℂ) (Φ : Fin 3 → ℂ)
    (L Z H B G η : ℝ) (K : ℕ) where
  ρ : Fin 3 → ℕ × ℕ × ℕ → ℝ
  V : Fin 3 → ℕ × ℕ × ℕ → ℝ
  T : Fin 3 → Finset ℝ
  s : ℝ
  ε : ℝ
  δ : ℝ
  ε₀ : ℝ
  c : Fin 3 → ℝ → ℂ
  hρ0 : ∀ i u, 0 ≤ ρ i u
  hV0 : ∀ i u, 0 ≤ V i u
  ha5 : ∀ i, ∀ u ∈ U, ‖w i u - wtil T c i u‖ ≤ ρ i u + V i u
  h0T : ∀ i, (0 : ℝ) ∈ T i
  hsε : 2 * ε < s
  hsep : ∀ i, ∀ x ∈ T i, ∀ y ∈ T i, x ≠ y → s ≤ |x - y|
  hsep0 : ∀ i, ∀ x ∈ T i, x ≠ 0 → s ≤ |x|
  hδ0 : 0 ≤ δ
  hδG : δ ≤ 4 * G * η
  hε₀ : 0 ≤ ε₀
  hε₀4 : ε₀ ≤ 1 / 4
  hε₀def : ε₀ ≤ 2 / L ^ 4 + 4 * (K : ℝ) ^ 2 * Z ^ (2 * K) / (H + 1)
  hb : ∀ i, ∑ x ∈ T i, ‖c i x‖ ≤ 2 * K * Z ^ (2 * K)
  he : ∀ i, ‖c i 0 - Φ i‖ ≤ ε₀
  hΦ : ∀ i, ‖Φ i‖ ≤ 1
  hf : ∀ i, ∑ x ∈ T i, ‖c i x‖ ^ 2 ≤ 4
  hg : ∀ x ∈ T 0, x ≠ 0 → ‖c 0 x‖ ≤ δ
  hρ : ∀ i, ∀ N : ℕ, 1 ≤ N → N ≤ 3 → ∑ u ∈ U, wt3 u * ρ i u ^ N ≤
    2 / L ^ (4 * N) * (∑ u ∈ U, wt3 u) + 12 * K * Z ^ (6 * K) * ((∑ u ∈ U, wt3 u) / (H + 1) + B)
  hV : ∀ i, ∀ N : ℕ, 1 ≤ N → N ≤ 3 → ∑ u ∈ U, wt3 u * V i u ^ N ≤
    64 * (K : ℝ) ^ 6 * Z ^ (6 * K) * ((∑ u ∈ U, wt3 u) / (H + 1) + B)

theorem sum3_mul {α : Type*} (A B C : Finset α) (f g h : α → ℂ) :
    (∑ x ∈ A, f x) * (∑ y ∈ B, g y) * (∑ z ∈ C, h z) =
      ∑ p ∈ A ×ˢ B ×ˢ C, f p.1 * g p.2.1 * h p.2.2 := by
  rw [sum_mul_sum, sum_mul, sum_product]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_mul_sum, sum_product]

/-- The expansion `Σ* ∏ w̃_i(u_i) = Σ_ϑ c₁(ϑ₁)c₂(ϑ₂)c₃(ϑ₃) 𝒥*(ϑ)` (Proposition 6.3, "The sum of
`∏ w̃_i`"), proved. -/
theorem expansion (U : Finset (ℕ × ℕ × ℕ)) (T : Fin 3 → Finset ℝ) (c : Fin 3 → ℝ → ℂ) :
    ∑ u ∈ U, (wt3 u : ℂ) * (wtil T c 0 u * wtil T c 1 u * wtil T c 2 u) =
      ∑ p ∈ T 0 ×ˢ T 1 ×ˢ T 2, c 0 p.1 * c 1 p.2.1 * c 2 p.2.2 * Js U p := by
  unfold Js
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  unfold wtil
  rw [sum3_mul, mul_sum]
  refine sum_congr rfl fun p _ => ?_
  have : ee (p.1 * cmp u 0) * ee (p.2.1 * cmp u 1) * ee (p.2.2 * cmp u 2) =
      ee (p.1 * u.1 + p.2.1 * u.2.1 + p.2.2 * u.2.2) := by
    rw [ee_add, ee_add]; simp [cmp]
  rw [← this]; ring

/-- **Wiring of Lemma 6.1 (i), (ii) into Proposition 6.3.** For the concrete solution set
`S = {a₁u₁ + a₂u₂ + a₃u₃ = n, u_i ∈ J_i, u_i ≡ k_i (mod D_i)}` (`SolA a n (D1Main.Aset x y Dd kk)`) with
weights `Λ(u₁)Λ(u₂)Λ(u₃)` and `J = 𝒥*`, the data of Lemma 5.1 (`L51Data`) give a full
`Prop63Data`: `hJ0`, `hJR` are `lemma61_i`, `hJB` is `lemma61_ii` (from P2 and P5), and `hexp` is
`expansion`. Extra hypotheses: the frequencies have `|ϑ| ≤ F`, the closeness radius `ε` of the
data is at least `2AP/X`, the parameter conditions of `lemma61_ii` ((C0): `1 ≤ P ≤ X`,
`P ≤ X^{2/5}`; (C1) in the form `2AF + 2AP/X < ⌊GP⌋⁻²`), and `B ≥ 9C₂X²L⁵P^{-1/2}` with
`L = ⌊log₂X⌋ + 1`. -/
noncomputable def toProp63Data {C₂ : ℝ} (h2 : P2K C₂) (hC₂ : 0 ≤ C₂) (h5 : P5) (a : Fin 3 → ℤ)
    (ha : ∀ i, a i ≠ 0) (n : ℤ) (x y Dd : Fin 3 → ℕ) (kk : Fin 3 → ℤ) {X : ℕ} {P G A F : ℝ}
    (hP : 1 ≤ P) (hPX : P ≤ X) (hP25 : P ≤ (X : ℝ) ^ (2 / 5 : ℝ)) (hxy : ∀ i, x i ≤ y i)
    (hyX : ∀ i, y i ≤ X) (hD : ∀ i, 1 ≤ Dd i) (hDG : ∀ i, (Dd i : ℝ) ≤ G)
    (hA : ∀ i, |(a i : ℝ)| ≤ A)
    (hC1 : 2 * A * F + 2 * A * (P / X) < 1 / ((⌊G * P⌋₊ : ℕ) : ℝ) ^ 2)
    {w : Fin 3 → ℕ × ℕ × ℕ → ℂ} {Φ : Fin 3 → ℂ} {L Z H B η : ℝ} {K : ℕ}
    (hB : 9 * C₂ * X ^ 2 * (Lof X : ℝ) ^ 5 / Real.sqrt P ≤ B)
    (d : L51Data (SolA a n (D1Main.Aset x y Dd kk)) w Φ L Z H B G η K)
    (hTF : ∀ i, ∀ t ∈ d.T i, |t| ≤ F) (hε : 2 * A * (P / X) ≤ d.ε) :
    Prop63Data (SolA a n (D1Main.Aset x y Dd kk)) wt3 w Φ a L Z H B (X : ℝ) G η K where
  wt := wtil d.T d.c
  ρ := d.ρ
  V := d.V
  T := d.T
  s := d.s
  ε := d.ε
  δ := d.δ
  ε₀ := d.ε₀
  c := d.c
  J := Js (SolA a n (D1Main.Aset x y Dd kk))
  hρ0 := d.hρ0
  hV0 := d.hV0
  ha5 := d.ha5
  h0T := d.h0T
  hsε := d.hsε
  hsep := d.hsep
  hsep0 := d.hsep0
  hδ0 := d.hδ0
  hδG := d.hδG
  hε₀ := d.hε₀
  hε₀4 := d.hε₀4
  hε₀def := d.hε₀def
  hexp := by
    have := expansion (SolA a n (D1Main.Aset x y Dd kk)) d.T d.c
    simpa using this
  hJ0 := by simpa [R0s] using (lemma61_i (SolA a n (D1Main.Aset x y Dd kk))).1
  hJR := fun p => by simpa [R0s] using (lemma61_i (SolA a n (D1Main.Aset x y Dd kk))).2 p
  hJB := by
    intro p hp _ hnc
    set ϑ : Fin 3 → ℝ := ![p.1, p.2.1, p.2.2] with hϑdef
    simp only [mem_product] at hp
    have hϑ : ∀ i, |ϑ i| ≤ F := by
      intro i; fin_cases i
      · exact hTF 0 _ hp.1
      · exact hTF 1 _ hp.2.1
      · exact hTF 2 _ hp.2.2
    have hfar : ∃ i j, i ≠ j ∧ 2 * A * (P / X) < |(a j : ℝ) * ϑ i - a i * ϑ j| := by
      by_contra hcon
      push Not at hcon
      apply hnc
      refine ⟨?_, ?_, ?_⟩
      · have := hcon 0 1 (by decide); simp [hϑdef] at this; linarith
      · have := hcon 0 2 (by decide); simp [hϑdef] at this; linarith
      · have := hcon 1 2 (by decide); simp [hϑdef] at this; linarith
    have := lemma61_ii h2 hC₂ h5 a ha n x y Dd kk hP hPX hP25 hxy hyX hD hDG hA ϑ hϑ hC1 hfar
    have hp' : (ϑ 0, ϑ 1, ϑ 2) = p := by simp [hϑdef]
    rw [hp'] at this
    exact this.trans hB
  hb := d.hb
  he := d.he
  hΦ := d.hΦ
  hf := d.hf
  hg := d.hg
  hρ := d.hρ
  hV := d.hV

/-! ## Part B: Lemma 6.2 (`lem:single`), first statement -/

/-- The frequency triple with `θ` in slot `i` and `0` elsewhere. -/
noncomputable def slot (i : Fin 3) (θ : ℝ) : Fin 3 → ℝ := fun j => if j = i then θ else 0

theorem Js_slot (S : Finset (ℕ × ℕ × ℕ)) (i : Fin 3) (θ : ℝ) :
    Js S (slot i θ 0, slot i θ 1, slot i θ 2) = ∑ u ∈ S, (wt3 u : ℂ) * ee (θ * cmp u i) := by
  unfold Js
  refine sum_congr rfl fun u _ => ?_
  fin_cases i <;> simp [slot, cmp]

/-- **Lemma 6.2 (`lem:single`), first statement.** Paper: D1 §6, Lemma `lem:single`.
Let `F(u) = Σ_{ϑ ∈ T} f(ϑ) e(ϑu)` with every `ϑ ∈ T` in `g_i^{-λ_i} ℤ` (`ϑ = m/gl`, `gl = g^λ`)
and `|ϑ| ≤ F`. Then `|Σ* F(u_i) - f(0) R₀*| ≤ B Σ_ϑ |f(ϑ)|`, for the concrete `Σ*` and
`B ≥ 9C₂X²L⁵P^{-1/2}`. Proved from Lemma 6.1 (i), (ii), (iii) (so from P2, P5), under
(`eq:grid`) `gl ≤ X/2^μ`, (C1) (`4AP < 2^μ` and `2AF + 2AP/X < ⌊GP⌋⁻²`) and (C0) (`1 ≤ P ≤ X`,
`P ≤ X^{2/5}`). We assume `0 ∈ T` (add it with coefficient `0` if necessary). Fully covered for
integer `X`. -/
theorem lemma62_first {C₂ : ℝ} (h2 : P2K C₂) (hC₂ : 0 ≤ C₂) (h5 : P5) (a : Fin 3 → ℤ)
    (ha : ∀ i, a i ≠ 0) (n : ℤ) (x y Dd : Fin 3 → ℕ) (kk : Fin 3 → ℤ) {X : ℕ} {P G A F B : ℝ}
    (hP : 1 ≤ P) (hPX : P ≤ X) (hP25 : P ≤ (X : ℝ) ^ (2 / 5 : ℝ)) (hxy : ∀ i, x i ≤ y i)
    (hyX : ∀ i, y i ≤ X) (hD : ∀ i, 1 ≤ Dd i) (hDG : ∀ i, (Dd i : ℝ) ≤ G)
    (hA : ∀ i, |(a i : ℝ)| ≤ A)
    (hC1 : 2 * A * F + 2 * A * (P / X) < 1 / ((⌊G * P⌋₊ : ℕ) : ℝ) ^ 2)
    (hB : 9 * C₂ * X ^ 2 * (Lof X : ℝ) ^ 5 / Real.sqrt P ≤ B)
    {μ' gl : ℝ} (hgl : 0 < gl) (hgrid : gl ≤ X / μ') (hμ' : 0 < μ') (hC1a : 4 * A * P < μ')
    (i0 : Fin 3) (T : Finset ℝ) (h0 : (0 : ℝ) ∈ T) (f : ℝ → ℂ)
    (hTgrid : ∀ t ∈ T, ∃ m : ℤ, t = m / gl) (hTF : ∀ t ∈ T, |t| ≤ F) :
    ‖∑ u ∈ SolA a n (D1Main.Aset x y Dd kk), (wt3 u : ℂ) * ∑ t ∈ T, f t * ee (t * cmp u i0) -
        f 0 * R0s (SolA a n (D1Main.Aset x y Dd kk))‖ ≤ B * ∑ t ∈ T, ‖f t‖ := by
  set S := SolA a n (D1Main.Aset x y Dd kk) with hS
  have hX0 : (0 : ℝ) < X := by linarith
  have hswap : ∑ u ∈ S, (wt3 u : ℂ) * ∑ t ∈ T, f t * ee (t * cmp u i0) =
      ∑ t ∈ T, f t * Js S (slot i0 t 0, slot i0 t 1, slot i0 t 2) := by
    simp_rw [Js_slot, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun t _ => sum_congr rfl fun u _ => by ring
  have hJ0 : Js S (slot i0 0 0, slot i0 0 1, slot i0 0 2) = R0s S := by
    rw [Js_slot]; simp [R0s]
  rw [hswap, ← add_sum_erase T _ h0, hJ0, add_sub_cancel_left]
  have hB' : ∀ t ∈ T.erase 0, ‖Js S (slot i0 t 0, slot i0 t 1, slot i0 t 2)‖ ≤ B := by
    intro t ht
    obtain ⟨ht0, htT⟩ := mem_erase.1 ht
    obtain ⟨m, rfl⟩ := hTgrid t htT
    have hm : m ≠ 0 := by rintro rfl; simp at ht0
    have hF0 : 0 ≤ F := (abs_nonneg _).trans (hTF 0 h0)
    have hϑ : ∀ i, |slot i0 ((m : ℝ) / gl) i| ≤ F := by
      intro i; unfold slot; split_ifs
      · exact hTF _ htT
      · simpa using hF0
    set j : Fin 3 := i0 + 1 with hj
    have hji : j ≠ i0 := by fin_cases i0 <;> decide
    have hfar : ∃ i j, i ≠ j ∧ 2 * A * (P / X) <
        |(a j : ℝ) * slot i0 ((m : ℝ) / gl) i - a i * slot i0 ((m : ℝ) / gl) j| := by
      refine ⟨j, i0, hji, ?_⟩
      have := lemma61_iii_pair (aj := a i0) (ha j) hgl hX0 hm hgrid hμ' hC1a
      simp only [slot, hji, ↓reduceIte]
      rw [show 2 * A * (P / X) = 2 * A * P / X by ring]
      exact this
    exact (lemma61_ii h2 hC₂ h5 a ha n x y Dd kk hP hPX hP25 hxy hyX hD hDG hA _ hϑ hC1
      hfar).trans hB
  refine (norm_sum_le _ _).trans ?_
  calc ∑ t ∈ T.erase 0, ‖f t * Js S (slot i0 t 0, slot i0 t 1, slot i0 t 2)‖
      ≤ ∑ t ∈ T.erase 0, B * ‖f t‖ := sum_le_sum fun t ht => by
        rw [norm_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (hB' t ht) (norm_nonneg _)
    _ = B * ∑ t ∈ T.erase 0, ‖f t‖ := by rw [mul_sum]
    _ ≤ B * ∑ t ∈ T, ‖f t‖ := by
        have hB0 : 0 ≤ B := by
          have : 0 ≤ 9 * C₂ * X ^ 2 * (Lof X : ℝ) ^ 5 / Real.sqrt P := by positivity
          linarith
        exact mul_le_mul_of_nonneg_left
          (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun _ _ _ => norm_nonneg _) hB0

/-! ## Part C: the tail identity of Section 7, with `eq:kernel` and `eq:tail` -/

/-- `p_{g,ℓ}(k)`: the probability that a sum of `ℓ` independent variables uniform on
`{0, …, g-1}` equals `k` (Section 1.1). -/
noncomputable def pdist (g ℓ : ℕ) (k : ℤ) : ℝ :=
  ((univ.filter fun f : Fin ℓ → Fin g => ((∑ j, (f j : ℕ) : ℕ) : ℤ) = k).card : ℝ) /
    (g : ℝ) ^ ℓ

/-- `(g - 1)/2`, so that `m_i = ℓ_i (g_i - 1)/2 = ℓ_i * cst g_i`. -/
noncomputable def cst (g : ℕ) : ℝ := ((g : ℝ) - 1) / 2

/-- `Φ(β) = E w(U) = ((1/g) Σ_{d<g} e(β(d - (g-1)/2)))^ℓ` (Lemma 5.1 (e); this is the paper's
`(sin(πgβ)/(g sin πβ))^ℓ`, written as the expectation through which the paper uses it). -/
noncomputable def PhiE (g ℓ : ℕ) (β : ℝ) : ℂ :=
  ((1 / (g : ℂ)) * ∑ d ∈ range g, ee (β * ((d : ℝ) - cst g))) ^ ℓ

theorem continuous_PhiE (g ℓ : ℕ) : Continuous (PhiE g ℓ) := by
  unfold PhiE
  exact (continuous_const.mul (continuous_finsetSum _ fun d _ =>
    continuous_ee.comp (by fun_prop))).pow ℓ

theorem ee_finsum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ee (∑ i ∈ s, f i) = ∏ i ∈ s, ee (f i) := by
  unfold ee; rw [← Complex.exp_sum]; congr 1; push_cast; rw [mul_sum]

/-- Orthogonality on `[-1/2, 1/2]`. -/
theorem integral_ee_int_half (n : ℤ) :
    ∫ β in (-(1 / 2) : ℝ)..(1 / 2), ee (β * n) = if n = 0 then 1 else 0 := by
  split_ifs with hn
  · subst hn; norm_num
  · have hc : (2 * π * Complex.I * n : ℂ) ≠ 0 := by
      have : (n : ℂ) ≠ 0 := by exact_mod_cast hn
      have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      simp [hpi, Complex.I_ne_zero, this]
    have e : ∀ β : ℝ, ee (β * n) = Complex.exp ((2 * π * Complex.I * n) * β) := by
      intro β; unfold ee; congr 1; push_cast; ring
    simp_rw [e]
    rw [integral_exp_mul_complex hc]
    have h1 : Complex.exp (2 * π * Complex.I * n * ((1 / 2 : ℝ) : ℂ)) =
        Complex.exp (2 * π * Complex.I * n * ((-(1 / 2) : ℝ) : ℂ)) := by
      rw [Complex.exp_eq_exp_iff_exists_int]; exact ⟨n, by push_cast; ring⟩
    rw [h1, sub_self, zero_div]

/-- `Φ(β) e(-β(k - m)) = E e(β(S - k))` with `S` the sum of `ℓ` uniform digits. -/
theorem PhiE_mul_ee (g ℓ : ℕ) (k : ℤ) (β : ℝ) :
    PhiE g ℓ β * ee (-(β * (k - ℓ * cst g))) =
      (1 / (g : ℂ) ^ ℓ) * ∑ f : Fin ℓ → Fin g,
        ee (β * (((((∑ j, (f j : ℕ) : ℕ) : ℤ) - k : ℤ)) : ℝ)) := by
  unfold PhiE
  rw [mul_pow, ← Fin.sum_univ_eq_sum_range (fun d => ee (β * ((d : ℝ) - cst g))) g,
    show (∑ i : Fin g, ee (β * (((i : ℕ) : ℝ) - cst g))) ^ ℓ =
      ∏ _j : Fin ℓ, ∑ i : Fin g, ee (β * (((i : ℕ) : ℝ) - cst g)) from (Fin.prod_const ℓ _).symm,
    Fintype.prod_sum, one_div_pow, mul_assoc, sum_mul]
  congr 1
  refine sum_congr rfl fun f _ => ?_
  rw [← ee_finsum, ← ee_add]
  congr 1
  push_cast
  rw [← mul_sum, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Fourier inversion for the digit-sum distribution:
`∫_{-1/2}^{1/2} Φ(β) e(-β(k - m)) dβ = p(k)` (Section 7). -/
theorem fourier_pdist (g ℓ : ℕ) (hg : 0 < g) (k : ℤ) :
    ∫ β in (-(1 / 2) : ℝ)..(1 / 2), PhiE g ℓ β * ee (-(β * (k - ℓ * cst g))) =
      (pdist g ℓ k : ℂ) := by
  simp_rw [PhiE_mul_ee]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum]
  swap
  · intro f _
    exact (continuous_ee.comp (continuous_id.mul continuous_const)).intervalIntegrable _ _
  simp_rw [integral_ee_int_half, sub_eq_zero]
  rw [sum_boole]
  unfold pdist
  have : (g : ℂ) ≠ 0 := by exact_mod_cast hg.ne'
  push_cast
  field_simp

theorem pdist_nonneg (g ℓ : ℕ) (k : ℤ) : 0 ≤ pdist g ℓ k := by
  unfold pdist; positivity

theorem pdist_le_one (g ℓ : ℕ) (hg : 0 < g) (k : ℤ) : pdist g ℓ k ≤ 1 := by
  unfold pdist
  rw [div_le_one (by positivity)]
  have h := card_filter_le (univ : Finset (Fin ℓ → Fin g))
    (fun f : Fin ℓ → Fin g => ((∑ j, (f j : ℕ) : ℕ) : ℤ) = k)
  rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at h
  exact_mod_cast h

/-- `cos(πβ) ≤ 1 - 2β²` for `|β| ≤ 1/2` (from `sin x ≥ 2x/π`). -/
theorem cos_pi_le (β : ℝ) (hβ : |β| ≤ 1 / 2) : Real.cos (π * β) ≤ 1 - 2 * β ^ 2 := by
  set y := π * |β| / 2 with hy
  have hy0 : 0 ≤ y := by positivity
  have hy1 : y ≤ π / 2 := by
    have := Real.pi_pos; rw [hy]; nlinarith
  have hs : |β| ≤ Real.sin y := by
    have := Real.mul_le_sin hy0 hy1
    have hpi := Real.pi_pos
    calc |β| = 2 / π * y := by rw [hy]; field_simp
      _ ≤ _ := this
  have hs2 : β ^ 2 ≤ Real.sin y ^ 2 := by
    rw [← sq_abs β]; exact pow_le_pow_left₀ (abs_nonneg _) hs 2
  have hc : Real.cos (π * β) = 1 - 2 * Real.sin y ^ 2 := by
    rw [← Real.cos_abs, abs_mul, abs_of_pos Real.pi_pos,
      show π * |β| = 2 * y by rw [hy]; ring, Real.cos_two_mul]
    have := Real.sin_sq_add_cos_sq y
    linarith
  rw [hc]; linarith

/-- **Display (`eq:kernel`)**: `|(1/g) Σ_{d<g} e(βd)| ≤ 1 - 4β²/g ≤ exp(-4β²/g)` for `|β| ≤ 1/2`.
Paper: D1 §3, (`eq:kernel`). Fully covered. -/
theorem eq_kernel (g : ℕ) (hg : 2 ≤ g) {β : ℝ} (hβ : |β| ≤ 1 / 2) :
    ‖(1 / (g : ℂ)) * ∑ d ∈ range g, ee (β * d)‖ ≤ Real.exp (-(4 * β ^ 2 / g)) := by
  obtain ⟨g', rfl⟩ : ∃ g', g = g' + 2 := ⟨g - 2, by omega⟩
  rw [sum_range_succ', sum_range_succ']
  have hgR : (0 : ℝ) < ((g' + 2 : ℕ) : ℝ) := by positivity
  have h1 : ‖∑ i ∈ range g', ee (β * ((i + 1 + 1 : ℕ) : ℝ))‖ ≤ g' := by
    refine (norm_sum_le _ _).trans ?_
    simp [norm_ee]
  have h2 : ‖ee (β * ((0 + 1 : ℕ) : ℝ)) + ee (β * ((0 : ℕ) : ℝ))‖ ≤ 2 * (1 - 2 * β ^ 2) := by
    rw [norm_ee_add_ee]
    have hc0 : 0 ≤ Real.cos (π * β) := by
      apply Real.cos_nonneg_of_neg_pi_div_two_le_of_le
      · have := neg_abs_le β; have := Real.pi_pos; nlinarith
      · have := le_abs_self β; have := Real.pi_pos; nlinarith
    have : Real.cos (π * (β * ((0 : ℕ) : ℝ) - β * ((0 + 1 : ℕ) : ℝ))) = Real.cos (π * β) := by
      rw [← Real.cos_neg]; congr 1; push_cast; ring
    rw [this, abs_of_nonneg hc0]
    linarith [cos_pi_le β hβ]
  rw [norm_mul, add_assoc]
  have hn : ‖(1 / ((g' + 2 : ℕ) : ℂ))‖ = 1 / ((g' + 2 : ℕ) : ℝ) := by
    rw [norm_div, norm_one, Complex.norm_natCast]
  rw [hn]
  have h3 := (norm_add_le _ _).trans (add_le_add h1 h2)
  calc 1 / ((g' + 2 : ℕ) : ℝ) * ‖_‖ ≤ 1 / ((g' + 2 : ℕ) : ℝ) * (g' + 2 * (1 - 2 * β ^ 2)) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = -(4 * β ^ 2 / ((g' + 2 : ℕ) : ℝ)) + 1 := by push_cast; field_simp; ring
    _ ≤ _ := Real.add_one_le_exp _

theorem norm_PhiE_le (g ℓ : ℕ) (hg : 2 ≤ g) {β : ℝ} (hβ : |β| ≤ 1 / 2) :
    ‖PhiE g ℓ β‖ ≤ Real.exp (-(4 * β ^ 2 / g)) ^ ℓ := by
  unfold PhiE
  rw [norm_pow]
  refine pow_le_pow_left₀ (norm_nonneg _) (le_trans (le_of_eq ?_) (eq_kernel g hg hβ)) ℓ
  have : ∑ d ∈ range g, ee (β * ((d : ℝ) - cst g)) = ee (-(β * cst g)) * ∑ d ∈ range g, ee (β * d) := by
    rw [mul_sum]; refine sum_congr rfl fun d _ => ?_; rw [← ee_add]; congr 1; ring
  rw [this, norm_mul, norm_mul, norm_mul, norm_ee, one_mul]

/-- **Display (`eq:tail`)**: `|Φ(β)| ≤ L⁻⁴` for `η ≤ |β| ≤ 1/2`, under `g ln L ≤ ℓ η²` (which
follows from (C0) and the choice of `K₂`, see `eta_ell_cond`). Paper: D1 §3, (`eq:tail`). -/
theorem eq_tail (g ℓ : ℕ) (hg : 2 ≤ g) {η L β : ℝ} (hL : 1 ≤ L) (hη0 : 0 ≤ η)
    (hηℓ : g * Real.log L ≤ ℓ * η ^ 2) (h1 : η ≤ |β|) (h2 : |β| ≤ 1 / 2) :
    ‖PhiE g ℓ β‖ ≤ 1 / L ^ 4 := by
  refine (norm_PhiE_le g ℓ hg h2).trans ?_
  have hg2 : (2 : ℝ) ≤ g := by exact_mod_cast hg
  have hgR : (0 : ℝ) < g := by linarith
  rw [← Real.exp_natCast_mul]
  have hL0 : 0 < L := by linarith
  have hLe : 1 / L ^ 4 = Real.exp (-(4 * Real.log L)) := by
    rw [Real.exp_neg, show (4 : ℝ) * Real.log L = ((4 : ℕ) : ℝ) * Real.log L by norm_num,
      ← Real.log_pow, Real.exp_log (by positivity)]; ring
  rw [hLe, Real.exp_le_exp]
  have hb2 : η ^ 2 ≤ β ^ 2 := by rw [← sq_abs β]; exact pow_le_pow_left₀ hη0 h1 2
  have : Real.log L ≤ ℓ * β ^ 2 / g := by
    rw [le_div_iff₀ hgR]
    have : (ℓ : ℝ) * η ^ 2 ≤ ℓ * β ^ 2 := mul_le_mul_of_nonneg_left hb2 (Nat.cast_nonneg _)
    linarith
  have e : (ℓ : ℝ) * -(4 * β ^ 2 / g) = -(4 * (ℓ * β ^ 2 / g)) := by ring
  rw [e]; linarith

/-- (C0) `ℓ ≥ L/(2 log₂ g)` and the choice `K₂² ≥ 2G log₂ G`, `η = K₂ √(ln L/L)` give
`g ln L ≤ ℓ η²` (the step "With (C0) and `K₂² ≥ 2G log₂ G`" before `eq:tail`). -/
theorem eta_ell_cond {g ℓ : ℕ} {G K₂ L η : ℝ} (hg : 2 ≤ g) (hgG : (g : ℝ) ≤ G) (hL : 1 ≤ L)
    (hℓ : L / (2 * Real.logb 2 g) ≤ ℓ) (hK₂ : 2 * G * Real.logb 2 G ≤ K₂ ^ 2)
    (hη : η = K₂ * Real.sqrt (Real.log L / L)) : g * Real.log L ≤ ℓ * η ^ 2 := by
  have hg2 : (2 : ℝ) ≤ g := by exact_mod_cast hg
  have hL0 : 0 < L := by linarith
  have hlogL : 0 ≤ Real.log L := Real.log_nonneg hL
  have hlb : 0 < Real.logb 2 g := Real.logb_pos (by norm_num) (by linarith)
  have hlbG : Real.logb 2 g ≤ Real.logb 2 G :=
    Real.logb_le_logb_of_le (by norm_num) (by linarith) hgG
  have hgl : 2 * g * Real.logb 2 g ≤ K₂ ^ 2 := by
    have : (g : ℝ) * Real.logb 2 g ≤ G * Real.logb 2 G :=
      mul_le_mul hgG hlbG hlb.le (by linarith)
    linarith
  have hη2 : η ^ 2 = K₂ ^ 2 * (Real.log L / L) := by
    rw [hη, mul_pow, Real.sq_sqrt (div_nonneg hlogL hL0.le)]
  rw [hη2]
  have hℓ' : L ≤ 2 * Real.logb 2 g * ℓ := by
    rwa [div_le_iff₀ (by positivity), mul_comm] at hℓ
  -- `ℓ K₂² ≥ ℓ 2 g log₂ g ≥ g L`
  have h1 : (g : ℝ) * L ≤ ℓ * K₂ ^ 2 := by
    have : (ℓ : ℝ) * (2 * g * Real.logb 2 g) ≤ ℓ * K₂ ^ 2 :=
      mul_le_mul_of_nonneg_left hgl (Nat.cast_nonneg _)
    nlinarith
  have : (g : ℝ) * Real.log L = (g * L) * (Real.log L / L) := by field_simp
  rw [this, show (ℓ : ℝ) * (K₂ ^ 2 * (Real.log L / L)) = (ℓ * K₂ ^ 2) * (Real.log L / L) by ring]
  exact mul_le_mul_of_nonneg_right h1 (div_nonneg hlogL hL0.le)

/-- **The tail identity of Section 7.** Paper: D1 §7, "`∫_{-η}^{η} Φ_i(β) e(-β(k_i - m_i)) dβ =
p_i(k_i) - t_i`, `|t_i| ≤ ∫_{η ≤ |β| ≤ 1/2} |Φ_i| ≤ L⁻⁴`". Here `m = ℓ(g-1)/2`, `k ∈ ℤ`, and
the hypotheses are `0 ≤ η ≤ 1/2`, `L ≥ 1` and `g ln L ≤ ℓη²` (`eta_ell_cond`). Fully covered. -/
theorem tail_identity (g ℓ : ℕ) (hg : 2 ≤ g) (k : ℤ) {η L : ℝ} (hL : 1 ≤ L) (hη0 : 0 ≤ η)
    (hη2 : η ≤ 1 / 2) (hηℓ : g * Real.log L ≤ ℓ * η ^ 2) :
    ∃ t : ℂ, ‖t‖ ≤ 1 / L ^ 4 ∧
      ∫ β in -η..η, PhiE g ℓ β * ee (-(β * (k - ℓ * cst g))) = pdist g ℓ k - t := by
  set h : ℝ → ℂ := fun β => PhiE g ℓ β * ee (-(β * (k - ℓ * cst g))) with hh
  have hc : Continuous h := (continuous_PhiE g ℓ).mul (continuous_ee.comp (by fun_prop))
  have hi : ∀ a b : ℝ, IntervalIntegrable h MeasureTheory.volume a b :=
    fun a b => hc.intervalIntegrable a b
  refine ⟨(∫ β in (-(1 / 2) : ℝ)..(-η), h β) + ∫ β in η..(1 / 2), h β, ?_, ?_⟩
  · have hpt : ∀ β : ℝ, η ≤ |β| → |β| ≤ 1 / 2 → ‖h β‖ ≤ 1 / L ^ 4 := by
      intro β h1 h2
      simp only [hh]; rw [norm_mul, norm_ee, mul_one]
      exact eq_tail g ℓ hg hL hη0 hηℓ h1 h2
    have i1 : ‖∫ β in (-(1 / 2) : ℝ)..(-η), h β‖ ≤ 1 / L ^ 4 * |-η - -(1 / 2)| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun β hβ => ?_
      rw [Set.uIoc_of_le (by linarith)] at hβ
      obtain ⟨hb1, hb2⟩ := hβ
      exact hpt β (by rw [abs_of_nonpos (by linarith)]; linarith)
        (by rw [abs_of_nonpos (by linarith)]; linarith)
    have i2 : ‖∫ β in η..(1 / 2), h β‖ ≤ 1 / L ^ 4 * |1 / 2 - η| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun β hβ => ?_
      rw [Set.uIoc_of_le (by linarith)] at hβ
      obtain ⟨hb1, hb2⟩ := hβ
      exact hpt β (by rw [abs_of_nonneg (by linarith)]; linarith)
        (by rw [abs_of_nonneg (by linarith)]; linarith)
    rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ -η - -(1 / 2))] at i1
    rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 / 2 - η)] at i2
    have hL4 : 0 ≤ 1 / L ^ 4 := by
      have : 0 < L := by linarith
      positivity
    refine (norm_add_le _ _).trans ?_
    nlinarith
  · have e1 := intervalIntegral.integral_add_adjacent_intervals (hi (-(1 / 2)) (-η)) (hi (-η) η)
    have e2 := intervalIntegral.integral_add_adjacent_intervals (hi (-(1 / 2)) η) (hi η (1 / 2))
    have hf := fourier_pdist g ℓ (by omega) k
    rw [← e2, ← e1] at hf
    rw [← hf]; ring

/-! ## Part D: display (`eq:trunc`) -/

/-- The digit of `u` at position `j` in base `g`: `δ_j(u) = ⌊u/g^j⌋ mod g`. -/
def digit (g j u : ℕ) : ℕ := u / g ^ j % g

/-- The middle digit sum `s_I(u) = Σ_{j ∈ [lo, hi)} δ_j(u)` (paper: `I_i = {μ_i, …, λ_i - 1}`). -/
def sMid (g lo hi u : ℕ) : ℕ := ∑ j ∈ Ico lo hi, digit g j u

theorem digit_le (g j u : ℕ) (hg : 0 < g) : digit g j u ≤ g - 1 := by
  unfold digit; have := Nat.mod_lt (u / g ^ j) hg; omega

/-- `s_g(u) = Σ_{j < N} δ_j(u)` when `u < g^N`. -/
theorem sg_eq_sum_digit (g : ℕ) (hg : 2 ≤ g) (N : ℕ) :
    ∀ u, u < g ^ N → sg g u = ∑ j ∈ range N, digit g j u := by
  induction N with
  | zero => intro u hu; simp at hu; subst hu; simp [sg]
  | succ N ih =>
    intro u hu
    rcases Nat.eq_zero_or_pos u with rfl | hu0
    · simp [sg, digit]
    rw [sum_range_succ']
    have hsg : sg g u = u % g + sg g (u / g) := by
      unfold sg; rw [Nat.digits_def' (by omega) hu0, List.sum_cons]
    have hlt : u / g < g ^ N := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]; rwa [pow_succ] at hu
    rw [hsg, ih _ hlt]
    simp only [digit, pow_zero, Nat.div_one, pow_succ', ← Nat.div_div_eq_div_mul]
    ring

/-- **Display (`eq:trunc`)**, digit-position form. If `u < g^N` and `lo ≤ hi ≤ N`, then
`0 ≤ s_g(u) - s_I(u) ≤ (g-1)(lo + (N - hi))`: the digits outside `[lo, hi)` are at most `lo`
digits below `lo` and `N - hi` digits at or above `hi`. -/
theorem trunc_digits (g : ℕ) (hg : 2 ≤ g) {lo hi N u : ℕ} (hlo : lo ≤ hi) (hhi : hi ≤ N)
    (hu : u < g ^ N) :
    sMid g lo hi u ≤ sg g u ∧ sg g u - sMid g lo hi u ≤ (g - 1) * (lo + (N - hi)) := by
  rw [sg_eq_sum_digit g hg N u hu, ← sum_range_add_sum_Ico _ (hlo.trans hhi),
    ← sum_Ico_consecutive _ hlo hhi]
  unfold sMid
  have h1 : ∑ j ∈ range lo, digit g j u ≤ lo * (g - 1) := by
    have := sum_le_sum (s := range lo) fun j _ => digit_le g j u (by omega)
    simpa using this
  have h2 : ∑ j ∈ Ico hi N, digit g j u ≤ (N - hi) * (g - 1) := by
    have := sum_le_sum (s := Ico hi N) fun j _ => digit_le g j u (by omega)
    simpa using this
  constructor
  · omega
  · have : (g - 1) * (lo + (N - hi)) = lo * (g - 1) + (N - hi) * (g - 1) := by ring
    omega

/-- **Display (`eq:trunc`)** of Section 3: `0 ≤ s^{(i)}(u) - s^{(i)}_I(u) ≤ (G-1)(2μ+3)` for
`u ≤ X`, with `I = [μ_i, λ_i)`. The count of digit positions outside `I` that a number `u ≤ X` can
use is taken in the form `μ_i + (⌊log_g X⌋ + 1 - λ_i) ≤ 2μ + 3` (the paper's "together these are
at most `2μ + 3` digits"), with `μ_i ≤ λ_i`. Paper: D1 §3 (`eq:trunc`). -/
theorem eq_trunc (g : ℕ) (hg : 2 ≤ g) {G : ℝ} (hgG : (g : ℝ) ≤ G) {μ μi lami X u : ℕ}
    (hμlam : μi ≤ lami) (hcount : μi + (Nat.log g X + 1 - lami) ≤ 2 * μ + 3) (hu : u ≤ X) :
    0 ≤ (sg g u : ℝ) - sMid g μi lami u ∧
      (sg g u : ℝ) - sMid g μi lami u ≤ (G - 1) * (2 * μ + 3) := by
  set N := max (Nat.log g X + 1) lami with hN
  have huN : u < g ^ N := lt_of_le_of_lt hu ((Nat.lt_pow_succ_log_self (by omega) X).trans_le
    (Nat.pow_le_pow_right (by omega) (le_max_left _ _)))
  obtain ⟨h1, h2⟩ := trunc_digits g hg hμlam (le_max_right _ _) huN
  have hc : μi + (N - lami) ≤ 2 * μ + 3 := by
    rcases le_total (Nat.log g X + 1) lami with h | h
    · rw [hN, max_eq_right h]; omega
    · rw [hN, max_eq_left h]; exact hcount
  have h3 : sg g u - sMid g μi lami u ≤ (g - 1) * (2 * μ + 3) :=
    h2.trans (Nat.mul_le_mul_left _ hc)
  have hcast : ((sg g u - sMid g μi lami u : ℕ) : ℝ) = (sg g u : ℝ) - sMid g μi lami u :=
    Nat.cast_sub h1
  refine ⟨by rw [← hcast]; positivity, ?_⟩
  rw [← hcast]
  have h4 : ((sg g u - sMid g μi lami u : ℕ) : ℝ) ≤ ((g - 1 : ℕ) : ℝ) * (2 * μ + 3) := by
    exact_mod_cast h3
  have h5 : ((g - 1 : ℕ) : ℝ) ≤ G - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; linarith
  exact h4.trans (mul_le_mul_of_nonneg_right h5 (by positivity))


/-- The digit-position count behind (`eq:trunc`), from the paper's definitions
`μ_i = ⌈μ / log₂ g⌉` and `λ_i = ⌊log_g(X 2^{-μ})⌋`: a number `u ≤ X` has at most
`μ_i + (⌊log_g X⌋ + 1 - λ_i) ≤ 2μ + 3` digits outside `I = [μ_i, λ_i)` (Section 3, before
(`eq:trunc`)). -/
theorem count_of_defs (g : ℕ) (hg : 2 ≤ g) (μ X : ℕ) (hX : 1 ≤ X) :
    ⌈(μ : ℝ) / Real.logb 2 g⌉₊ + (Nat.log g X + 1 - ⌊Real.logb g ((X : ℝ) / 2 ^ μ)⌋₊) ≤
      2 * μ + 3 := by
  have hg2 : (2 : ℝ) ≤ g := by exact_mod_cast hg
  have hg1 : (1 : ℝ) < g := by linarith
  have hX0 : (0 : ℝ) < X := by exact_mod_cast hX
  have hlb1 : 1 ≤ Real.logb 2 g := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith)]; simpa using hg2
  have hlb0 : 0 < Real.logb 2 g := by linarith
  set r := (μ : ℝ) / Real.logb 2 g with hr
  have hr0 : 0 ≤ r := by positivity
  have hrμ : r ≤ μ := by rw [hr, div_le_iff₀ hlb0]; nlinarith [(Nat.cast_nonneg μ : (0 : ℝ) ≤ μ)]
  have h1 : (⌈r⌉₊ : ℝ) < r + 1 := Nat.ceil_lt_add_one hr0
  -- `log_g(X 2^{-μ}) = log_g X - r`
  have hlog : Real.logb g ((X : ℝ) / 2 ^ μ) = Real.logb g X - r := by
    rw [Real.logb_div hX0.ne' (by positivity), Real.logb_pow, hr,
      show Real.logb g 2 = (Real.logb 2 g)⁻¹ from (Real.inv_logb 2 g).symm]
    ring
  have h2 : Real.logb g X - r < ⌊Real.logb g ((X : ℝ) / 2 ^ μ)⌋₊ + 1 := by
    rw [← hlog]; exact Nat.lt_floor_add_one _
  -- `⌊log_g X⌋ ≤ log_g X`
  have h3 : (Nat.log g X : ℝ) ≤ Real.logb g X := by
    have hp : g ^ Nat.log g X ≤ X := Nat.pow_log_le_self g (by omega)
    have hpR : ((g : ℝ) ^ Nat.log g X) ≤ X := by exact_mod_cast hp
    have := Real.logb_le_logb_of_le hg1 (by positivity) hpR
    rwa [Real.logb_pow, Real.logb_self_eq_one hg1, mul_one] at this
  set lam := ⌊Real.logb g ((X : ℝ) / 2 ^ μ)⌋₊
  set m := ⌈r⌉₊
  have key : (m : ℝ) + (Nat.log g X + 1) < 2 * μ + 3 + lam + 1 := by linarith
  have key' : m + (Nat.log g X + 1) < 2 * μ + 3 + lam + 1 := by exact_mod_cast key
  have hm : (m : ℝ) < μ + 1 := by linarith
  have hm' : m < μ + 1 := by exact_mod_cast hm
  omega

/-- `μ = ⌈(log₂ L)³⌉` gives `μ ≤ (log₂ L)³ + 1` (used in `explicit_le_shape`). -/
theorem mu_le_of_def {L : ℝ} (hL : 1 ≤ L) :
    ((⌈Real.logb 2 L ^ 3⌉₊ : ℕ) : ℝ) ≤ Real.logb 2 L ^ 3 + 1 :=
  (Nat.ceil_lt_add_one (pow_nonneg (Real.logb_nonneg (by norm_num) hL) 3)).le


/-- Part of "`L₀` exists" (Section 3): condition (C4), `η ≤ 1/(2G)` and `144η³ ≤ 1`, holds for all
large `L`, for `η = K₂ √(ln L / L)` with `K₂ ≥ 0`, `G > 0`. The other conditions (C0)–(C3) for
large `L` are not proved here. -/
theorem C4_eventually {K₂ G : ℝ} (hK₂ : 0 ≤ K₂) (hG : 0 < G) :
    ∃ L₀ : ℝ, ∀ L ≥ L₀, K₂ * Real.sqrt (Real.log L / L) ≤ 1 / (2 * G) ∧
      144 * (K₂ * Real.sqrt (Real.log L / L)) ^ 3 ≤ 1 := by
  have h0 : Filter.Tendsto (fun L : ℝ => Real.log L ^ 1 / (1 * L + 0)) Filter.atTop (nhds 0) :=
    Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have h1 : Filter.Tendsto (fun L : ℝ => K₂ * Real.sqrt (Real.log L / L)) Filter.atTop
      (nhds 0) := by
    have := ((Real.continuous_sqrt.tendsto 0).comp h0).const_mul K₂
    simpa using this
  have hε : (0 : ℝ) < min (1 / (2 * G)) (1 / 6) := lt_min (by positivity) (by norm_num)
  obtain ⟨L₀, hL₀⟩ := Filter.eventually_atTop.1 ((tendsto_order.1 h1).2 _ hε)
  refine ⟨L₀, fun L hL => ⟨(hL₀ L hL).le.trans (min_le_left _ _), ?_⟩⟩
  have hle : K₂ * Real.sqrt (Real.log L / L) ≤ 1 / 6 := (hL₀ L hL).le.trans (min_le_right _ _)
  have h0' : 0 ≤ K₂ * Real.sqrt (Real.log L / L) := by positivity
  have := pow_le_pow_left₀ h0' hle 3
  nlinarith


/-! ## Vaaler's polynomials (P4), stated only -/

/-- **P4** (Vaaler [V]). Paper, Section 2: "For `α ∈ [0,1]` and an integer `H ≥ 1` there are
trigonometric polynomials `A_{α,H}(x) = Σ_{|h| ≤ H} a_h e(hx)` and `B_{α,H}(x) = Σ_{|h| ≤ H} b_h e(hx)`
with `|1_{[0,α)}({x}) - A_{α,H}(x)| ≤ B_{α,H}(x)`, `a_0 = α`, `|a_h| ≤ 1/(π|h|)`,
`|b_h| ≤ (1/(H+1))(1 - |h|/(H+1))`." (`B` is real-valued; the bound on `b_h` is for `|h| ≤ H`, the degree of `B` — as first written for all `h` it was unsatisfiable. It is proved in `DigitSums.Vaaler.P4_holds`.) Stated as a classical input; it is
**not** used in this file: Lemma 5.1 (a)–(d), which is derived from it in the paper, is not
formalized here and enters through `L51Data`. -/
def P4 : Prop :=
  ∀ α : ℝ, 0 ≤ α → α ≤ 1 → ∀ H : ℕ, 1 ≤ H → ∃ ah bh : ℤ → ℂ,
    ah 0 = α ∧ (∀ h : ℤ, h ≠ 0 → ‖ah h‖ ≤ 1 / (π * |(h : ℝ)|)) ∧
    (∀ h : ℤ, |h| ≤ H → ‖bh h‖ ≤ 1 / ((H : ℝ) + 1) * (1 - |(h : ℝ)| / ((H : ℝ) + 1))) ∧
    ∀ x : ℝ, (∑ h ∈ Icc (-(H : ℤ)) H, bh h * ee (h * x)).im = 0 ∧
      ‖((if Int.fract x < α then 1 else 0 : ℝ) : ℂ) - ∑ h ∈ Icc (-(H : ℤ)) H, ah h * ee (h * x)‖ ≤
        (∑ h ∈ Icc (-(H : ℤ)) H, bh h * ee (h * x)).re

/-! ## Part E: Theorem 1 from fewer hypotheses -/

/-- The concrete `Σ*` solution set: `a₁u₁ + a₂u₂ + a₃u₃ = n`, `u_i ∈ J_i = (x_i, y_i]`,
`u_i ≡ k_i (mod g_i - 1)`. -/
def Sstar (gb : Fin 3 → ℕ) (a : Fin 3 → ℤ) (n : ℤ) (x y : Fin 3 → ℕ) (kk : Fin 3 → ℤ) :
    Finset (ℕ × ℕ × ℕ) :=
  SolA a n (D1Main.Aset x y (fun i => gb i - 1) kk)

/-- The concrete `R_k = Σ_{a·u = n, u_i ∈ J_i, s_{g_i}(u_i) = k_i} Λ(u₁)Λ(u₂)Λ(u₃)`. -/
noncomputable def Rk (gb : Fin 3 → ℕ) (a : Fin 3 → ℤ) (n : ℤ) (x y : Fin 3 → ℕ)
    (kk : Fin 3 → ℤ) : ℝ :=
  ∑ u ∈ (SolA a n (fun i => Ioc (x i) (y i))).filter
    (fun u => ∀ i, (sg (gb i) (cmp u i) : ℤ) = kk i), wt3 u

/-- `s^{(i)}(u_i)`. -/
def sdig (gb : Fin 3 → ℕ) (i : Fin 3) (u : ℕ × ℕ × ℕ) : ℝ := sg (gb i) (cmp u i)

/-- `s^{(i)}_I(u_i)`, `I_i = [μ_i, λ_i)`. -/
def smid (gb μi lami : Fin 3 → ℕ) (i : Fin 3) (u : ℕ × ℕ × ℕ) : ℝ :=
  sMid (gb i) (μi i) (lami i) (cmp u i)

/-- `ℓ_i = λ_i - μ_i`. -/
def ell (μi lami : Fin 3 → ℕ) (i : Fin 3) : ℕ := lami i - μi i

/-- `m_i = ℓ_i (g_i - 1)/2`. -/
noncomputable def mm (gb μi lami : Fin 3 → ℕ) (i : Fin 3) : ℝ := ell μi lami i * cst (gb i)

theorem mem_Sstar_le {gb : Fin 3 → ℕ} {a : Fin 3 → ℤ} {n : ℤ} {x y : Fin 3 → ℕ}
    {kk : Fin 3 → ℤ} {X : ℕ} (hyX : ∀ i, y i ≤ X) {u : ℕ × ℕ × ℕ}
    (hu : u ∈ Sstar gb a n x y kk) (i : Fin 3) : cmp u i ≤ X := by
  simp only [Sstar, SolA, D1Main.Aset, mem_filter, mem_product, mem_Ioc] at hu
  fin_cases i
  · exact hu.1.1.1.2.trans (hyX 0)
  · exact hu.1.2.1.1.2.trans (hyX 1)
  · exact hu.1.2.2.1.2.trans (hyX 2)

/-- **Theorem 1 (`thm:main`) from the inputs P2, P5, eq:reduced, Lemma 5.1 and the Lemma 6.2
bounds for `ρ_i`, `V_i`, and the parameter conditions.** Paper: D1 §1.1, Theorem `thm:main`;
proof in §§3–7.

All objects are the paper's: `R_k` (`Rk`), `Σ*` and `R₀*` (`Sstar`, `R0s`), `D = ∏(g_i - 1)`,
`L = ⌊log₂ X⌋ + 1` (`Lof X`), digit sums `s_{g_i}` (`sdig`), middle digit sums on
`I_i = [μ_i, λ_i)` (`smid`), `ℓ_i = λ_i - μ_i`, `m_i = ℓ_i(g_i-1)/2`, `Φ_i` (`PhiE`), and
`p_i(k_i)` (`pdist`, the distribution of a sum of `ℓ_i` uniform digits). Compared with
`D1Main.thm_main`, the following are now **proved** instead of assumed: Lemma 6.1 (i), (ii)
for the concrete `𝒥*` (from P2, P5) and the expansion of `Σ* ∏ w̃_i` (`toProp63Data`);
(`eq:trunc`) (`eq_trunc`); the tail identity of §7 with (`eq:kernel`), (`eq:tail`)
(`tail_identity`); continuity of `Φ_i`; `0 ≤ p_i ≤ 1`.

Remaining hypotheses: P2 (`h2`), P5 (`h5`); `hred` = (`eq:reduced`) for the concrete `R_k`
(its proof needs P1, the detection integral and the non-resonant bound); `h51` = for each
`β ∈ 𝒞` the objects of Lemma 5.1 with conclusions (a), (b), (e)–(g) and the Lemma 6.2 bounds for
`ρ_i`, `V_i` (`L51Data`), with frequencies of size `≤ F` and closeness radius `ε ≥ 2AP/X`;
and the parameter conditions (C0) (`P ≤ X^{2/5}`, `ℓ_i ≥ L/(2 log₂ g_i)`, `L ≥ 3`), (C1) (in the
form `2AF + 2AP/X < ⌊GP⌋⁻²`), (C3), (C4), `K₂ ≥ 0`, `K₂² ≥ 2G log₂ G`, `K ≥ 1`, `Z ≥ 1`,
`K₁ ≥ 0`. The parameters `μ, μ_i, λ_i, P, B, η` are given by the paper's definitions. The
existence of `L₀` (that the conditions hold for all large `L`) is not proved here, except (C4)
(`C4_eventually`). -/
theorem thm_main_from_inputs {C₂ : ℝ} (h2 : P2K C₂) (hC₂ : 0 ≤ C₂) (h5 : P5)
    (gb : Fin 3 → ℕ) (hgb : ∀ i, 2 ≤ gb i) (a : Fin 3 → ℤ) (ha : ∀ i, a i ≠ 0) (n : ℤ)
    {X : ℕ} (x y : Fin 3 → ℕ) (hxy : ∀ i, x i ≤ y i) (hyX : ∀ i, y i ≤ X) (kk : Fin 3 → ℤ)
    (μ : ℕ) (μi lami : Fin 3 → ℕ) {G A F P K₁ K₂ η Z H B : ℝ} {K : ℕ}
    (hG : ∀ i, (gb i : ℝ) ≤ G) (hA : ∀ i, |(a i : ℝ)| ≤ A)
    (hL3 : 3 ≤ (Lof X : ℝ))
    (hK₂0 : 0 ≤ K₂) (hηdef : η = K₂ * Real.sqrt (Real.log (Lof X) / Lof X))
    (hK₂ : 2 * G * Real.logb 2 G ≤ K₂ ^ 2)
    (hμdef : μ = ⌈Real.logb 2 (Lof X) ^ 3⌉₊)
    (hμi : ∀ i, μi i = ⌈(μ : ℝ) / Real.logb 2 (gb i)⌉₊)
    (hlami : ∀ i, lami i = ⌊Real.logb (gb i) ((X : ℝ) / 2 ^ μ)⌋₊)
    (hK₁ : 0 ≤ K₁) (hK : 1 ≤ K) (hZ : 1 ≤ Z) (hH : 0 < H + 1)
    (hPdef : P = (2 : ℝ) ^ ((μ : ℝ) / 8))
    (hBdef : B = 9 * C₂ * X ^ 2 * (Lof X : ℝ) ^ 5 * (2 : ℝ) ^ (-(μ : ℝ) / 16))
    -- (C0)
    (hP25 : P ≤ (X : ℝ) ^ (2 / 5 : ℝ))
    (hℓ : ∀ i, (Lof X : ℝ) / (2 * Real.logb 2 (gb i)) ≤ (ell μi lami i : ℝ))
    -- (C1), in the form used by Lemma 6.1 (ii)
    (hC1 : 2 * A * F + 2 * A * (P / X) < 1 / ((⌊G * P⌋₊ : ℕ) : ℝ) ^ 2)
    -- (C3)
    (hC3 : 2200 * (K : ℝ) ^ 6 * Z ^ (6 * K) * (1 / (H + 1) + B / (X : ℝ) ^ 2) ≤
      1 / (Lof X : ℝ) ^ 4)
    -- (C4)
    (hC4a : η ≤ 1 / (2 * G)) (hC4 : 144 * η ^ 3 ≤ 1)
    -- (`eq:reduced`)
    (hred : ∃ ξ : ℝ, |ξ| ≤ 1 ∧ (Rk gb a n x y kk : ℂ) =
      (((gb 0 : ℝ) - 1) * ((gb 1 : ℝ) - 1) * ((gb 2 : ℝ) - 1) : ℝ) *
        box3 η (fun b1 b2 b3 => ∑ u ∈ Sstar gb a n x y kk, (wt3 u : ℂ) *
          ee (b1 * (sdig gb 0 u - kk 0) + b2 * (sdig gb 1 u - kk 1) +
            b3 * (sdig gb 2 u - kk 2))) +
        ((ξ * (0.4 * K₁ * (X : ℝ) ^ 2 / (Lof X : ℝ) ^ 2) : ℝ) : ℂ))
    -- Lemma 5.1 (a), (b), (e)–(g) and the Lemma 6.2 bounds for `ρ_i`, `V_i`, for each `β ∈ 𝒞`
    (h51 : ∀ b1 b2 b3 : ℝ, |b1| ≤ η → |b2| ≤ η → |b3| ≤ η →
      ∃ d : L51Data (Sstar gb a n x y kk)
        (fun i u => ee (![b1, b2, b3] i * (smid gb μi lami i u - mm gb μi lami i)))
        ![PhiE (gb 0) (ell μi lami 0) b1, PhiE (gb 1) (ell μi lami 1) b2,
          PhiE (gb 2) (ell μi lami 2) b3] (Lof X) Z H B G η K,
        (∀ i, ∀ t ∈ d.T i, |t| ≤ F) ∧ 2 * A * (P / X) ≤ d.ε) :
    |Rk gb a n x y kk - ((gb 0 : ℝ) - 1) * ((gb 1 : ℝ) - 1) * ((gb 2 : ℝ) - 1) *
        R0s (Sstar gb a n x y kk) * (pdist (gb 0) (ell μi lami 0) (kk 0) *
          pdist (gb 1) (ell μi lami 1) (kk 1) * pdist (gb 2) (ell μi lami 2) (kk 2))| ≤
      ((((gb 0 : ℝ) - 1) * ((gb 1 : ℝ) - 1) * ((gb 2 : ℝ) - 1)) *
          (96 * π * G * K₂ ^ 4 * (1 / Real.log 2 ^ 3 + 3) + 5) + 0.4 * K₁ +
          ((gb 0 : ℝ) - 1) * ((gb 1 : ℝ) - 1) * ((gb 2 : ℝ) - 1)) *
        (Real.log (Lof X) ^ 5 / (Lof X : ℝ) ^ 2) * R0s (Sstar gb a n x y kk) +
      ((((gb 0 : ℝ) - 1) * ((gb 1 : ℝ) - 1) * ((gb 2 : ℝ) - 1)) *
          (96 * π * G * K₂ ^ 4 * (1 / Real.log 2 ^ 3 + 3) + 5) + 0.4 * K₁ +
          ((gb 0 : ℝ) - 1) * ((gb 1 : ℝ) - 1) * ((gb 2 : ℝ) - 1)) *
        (X : ℝ) ^ 2 / (Lof X : ℝ) ^ 2 := by
  have hg2 : ∀ i, (2 : ℝ) ≤ gb i := fun i => by exact_mod_cast hgb i
  have hP : 1 ≤ P := by rw [hPdef]; exact Real.one_le_rpow (by norm_num) (by positivity)
  have hX1 : (1 : ℝ) ≤ X := by
    by_contra h
    have hX0 : X = 0 := by
      have : (X : ℝ) < 1 := lt_of_not_ge h
      exact_mod_cast (show X < 1 by exact_mod_cast this) |> Nat.lt_one_iff.1
    rw [hX0, Nat.cast_zero, Real.zero_rpow (by norm_num)] at hP25
    linarith
  have hPX : P ≤ X := hP25.trans (by
    calc (X : ℝ) ^ (2 / 5 : ℝ) ≤ (X : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
      _ = X := Real.rpow_one _)
  have hB : 9 * C₂ * X ^ 2 * (Lof X : ℝ) ^ 5 / Real.sqrt P ≤ B := by
    have hs : Real.sqrt P = (2 : ℝ) ^ ((μ : ℝ) / 16) := by
      rw [hPdef, Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num)]; congr 1; ring
    rw [hs, hBdef, div_eq_mul_inv, ← Real.rpow_neg (by norm_num), neg_div]
  have hG2 : 2 ≤ G := (hg2 0).trans (hG 0)
  have hL1 : (1 : ℝ) ≤ Lof X := by linarith
  have hX0 : (0 : ℝ) < X := by linarith
  have hη0 : 0 ≤ η := by rw [hηdef]; positivity
  have hη2 : η ≤ 1 / 2 := hC4a.trans (by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith)
  have hD0 : 0 ≤ ((gb 0 : ℝ) - 1) * ((gb 1 : ℝ) - 1) * ((gb 2 : ℝ) - 1) := by
    have := hg2 0; have := hg2 1; have := hg2 2
    apply mul_nonneg (mul_nonneg _ _) _ <;> linarith
  -- the tail identity
  have htl := fun i => tail_identity (gb i) (ell μi lami i) (hgb i) (kk i) hL1 hη0 hη2
    (eta_ell_cond (hgb i) (hG i) hL1 (hℓ i) hK₂ hηdef)
  choose t ht htail using htl
  -- `eq:trunc`
  have hμlam : ∀ i, μi i ≤ lami i := by
    intro i
    have hlb : 0 < Real.logb 2 (gb i) := Real.logb_pos (by norm_num) (by linarith [hg2 i])
    have h1 : (0 : ℝ) < (Lof X : ℝ) / (2 * Real.logb 2 (gb i)) := by positivity
    have h2 : (0 : ℝ) < ell μi lami i := h1.trans_le (hℓ i)
    have h3 : 0 < ell μi lami i := by exact_mod_cast h2
    unfold ell at h3; omega
  have hcount : ∀ i, μi i + (Nat.log (gb i) X + 1 - lami i) ≤ 2 * μ + 3 := by
    intro i
    rw [hμi i, hlami i]
    exact count_of_defs (gb i) (hgb i) μ X (by exact_mod_cast hP.trans hPX)
  have htr : ∀ i, ∀ u ∈ Sstar gb a n x y kk, 0 ≤ sdig gb i u - smid gb μi lami i u ∧
      sdig gb i u - smid gb μi lami i u ≤ (G - 1) * (2 * (μ : ℝ) + 3) := by
    intro i u hu
    exact eq_trunc (gb i) (hgb i) (hG i) (hμlam i) (hcount i) (mem_Sstar_le hyX hu i)
  have hDd : ∀ i, 1 ≤ gb i - 1 := fun i => by have := hgb i; omega
  have hDG : ∀ i, ((gb i - 1 : ℕ) : ℝ) ≤ G := fun i => by
    rw [Nat.cast_sub (by have := hgb i; omega)]; push_cast; linarith [hG i]
  refine thm_main a ha (Sstar gb a n x y kk) (sdig gb) (smid gb μi lami) (fun i => (kk i : ℝ))
    (mm gb μi lami) (fun i => PhiE (gb i) (ell μi lami i))
    (fun i => pdist (gb i) (ell μi lami i) (kk i)) t hD0 hη0 hC4 (by linarith) (by positivity)
    hL3 hK₁ hK hZ hH ((le_trans (by positivity) hB)) hX0 hC3 hηdef
    (by rw [hμdef]; exact mu_le_of_def hL1)
    (fun i => continuous_PhiE _ _) htr hred ?_ ?_ ht
    (fun i => ⟨pdist_nonneg _ _ _, pdist_le_one _ _ (by have := hgb i; omega) _⟩)
  · intro b1 b2 b3 h1 h2' h3
    obtain ⟨d, hTF, hε⟩ := h51 b1 b2 b3 h1 h2' h3
    exact ⟨toProp63Data h2 hC₂ h5 a ha n x y (fun i => gb i - 1) kk hP hPX hP25 hxy hyX hDd hDG
      hA hC1 hB d hTF hε⟩
  · intro i
    exact htail i

end DigitSums.D1Wiring

#print axioms DigitSums.D1Wiring.expansion
#print axioms DigitSums.D1Wiring.toProp63Data
#print axioms DigitSums.D1Wiring.lemma62_first
#print axioms DigitSums.D1Wiring.fourier_pdist
#print axioms DigitSums.D1Wiring.eq_kernel
#print axioms DigitSums.D1Wiring.eq_tail
#print axioms DigitSums.D1Wiring.eta_ell_cond
#print axioms DigitSums.D1Wiring.tail_identity
#print axioms DigitSums.D1Wiring.sg_eq_sum_digit
#print axioms DigitSums.D1Wiring.eq_trunc
#print axioms DigitSums.D1Wiring.count_of_defs
#print axioms DigitSums.D1Wiring.C4_eventually
#print axioms DigitSums.D1Wiring.thm_main_from_inputs
