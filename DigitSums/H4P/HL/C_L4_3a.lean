import DigitSums.H4P.HL.C_L4_5

/-!
# Node L4.3a (Duet C), analytic part: the base case `r_deg = 1` up to the Weyl input

Blueprint node **L4.3a** (paper v3, lines 439–443; `BLUEPRINT.md` §1d): "Expanding
`G₁(z + A₁m' + c₀) = ∫_𝕋 Ĝ₁(ξ) e(ξ(z + A₁m' + c₀)) dξ` and applying Cauchy–Schwarz and Parseval
in `z ∈ [Z']` gives `η₀² Z' ≤ ∫_𝕋 |Ĝ₁(ξ)|² |E_{m'} e(R(m') + ξA₁m')|² dξ`. Let
`Ω = {ξ : |E_{m'} …| ≥ η₀/2}`; since `∫|Ĝ₁|² ≤ Z'`, the contribution of `𝕋 \ Ω` is at most
`η₀²Z'/4`, leaving `∫_Ω |Ĝ₁|² ≥ (3/4) η₀² Z'`."

Formalized here (`𝕋 = (0, 1]`, all indices in `ℕ`, `Ĝ(ξ) = ∑_{n∈S} G(n) e(−nξ)`):
* `fourier_inv`: `G(k) = ∫_0^1 Ĝ(ξ) e(kξ) dξ` for `G` supported on `S`;
* `base_case_cs`: for `Σ = ∑_{z∈Zs} b(z) ∑_{m∈Ms} c(m) G(z + A m + c₀)`,
  `|Σ|² ≤ (∫_0^1 |Ĝ(ξ)|² |E(ξ)|² dξ) · ∑_z |b(z)|²` with
  `E(ξ) = ∑_m c(m) e((A m + c₀) ξ)` (the paper's `E_{m'} e(R(m') + ξ A₁ m')` up to the unimodular
  factor `e(c₀ξ)`, with `c(m) = e(R(m))/M'`);
* `omega_step`: if `η² Z ≤ ∫_𝕋 F |E|²`, `∫_𝕋 F ≤ Z`, `F ≥ 0`, `|E| ≤ 1` (all continuous), then
  `∫_𝕋 1_Ω F ≥ (3/4) η² Z` for `Ω = {|E| ≥ η/2}`;
* `base_case_omega`: the combination: if `|Σ| ≥ η₀ #Zs`, `|b| ≤ 1`, `∑ |G|² ≤ #Zs` and
  `∑ |c| ≤ 1`, then `∫_𝕋 1_Ω |Ĝ|² ≥ (3/4) η₀² #Zs`.
Not formalized: the all-coefficient Weyl inequality (in-repo Lemma `inv`) applied at each
`ξ ∈ Ω`, and the Fejér covering of the resulting neighbourhoods.
-/

open Finset MeasureTheory

namespace DigitSums.H4P.HL.C

open H4P.SpecHL

/-- `Ĝ(ξ) = ∑_{n∈S} G(n) e(−nξ)`. -/
noncomputable def ghat (G : ℕ → ℂ) (S : Finset ℕ) (ξ : ℝ) : ℂ := ∑ n ∈ S, G n * e (-(n * ξ))

lemma continuous_ghat (G : ℕ → ℂ) (S : Finset ℕ) : Continuous (ghat G S) := by
  unfold ghat
  exact continuous_finsetSum _ (fun n _ =>
    continuous_const.mul (continuous_e.comp (continuous_const.mul continuous_id).neg))

lemma continuous_expSum (c : ℕ → ℂ) (s : Finset ℕ) (f : ℕ → ℕ) :
    Continuous (fun ξ : ℝ => ∑ m ∈ s, c m * e ((f m : ℝ) * ξ)) :=
  continuous_finsetSum _ (fun _ _ =>
    continuous_const.mul (continuous_e.comp (continuous_const.mul continuous_id)))

/-- **Fourier inversion** on `𝕋` for finitely supported `G`. -/
theorem fourier_inv (G : ℕ → ℂ) (S : Finset ℕ) (hG : ∀ n ∉ S, G n = 0) (k : ℕ) :
    ∫ ξ in (0 : ℝ)..1, ghat G S ξ * e (k * ξ) = G k := by
  have h1 : ∀ ξ : ℝ, ghat G S ξ * e (k * ξ) =
      ∑ n ∈ S, G n * e (((k : ℤ) - n : ℤ) * ξ) := by
    intro ξ; unfold ghat; rw [sum_mul]; apply sum_congr rfl; intro n _
    rw [mul_assoc, ← e_add]; congr 2; push_cast; ring
  simp_rw [h1]
  rw [intervalIntegral.integral_finsetSum]
  · have h2 : ∀ n ∈ S, ∫ ξ in (0 : ℝ)..1, G n * e (((k : ℤ) - n : ℤ) * ξ) =
        if n = k then G k else 0 := by
      intro n _
      rw [intervalIntegral.integral_const_mul]
      have := integral_e_int ((k : ℤ) - n) 0
      rw [zero_add] at this
      rw [this]
      by_cases hnk : n = k
      · subst hnk; simp
      · have : (k : ℤ) - n ≠ 0 := by omega
        simp [this, hnk]
    rw [sum_congr rfl h2, sum_ite_eq']
    split_ifs with hk
    · rfl
    · exact (hG k hk).symm
  · intro n _
    exact (continuous_const.mul (continuous_e.comp (continuous_const.mul
      continuous_id))).intervalIntegrable _ _

/-- **L4.3a, Cauchy–Schwarz + Parseval in `z`.** -/
theorem base_case_cs (G : ℕ → ℂ) (S : Finset ℕ) (hG : ∀ n ∉ S, G n = 0)
    (Zs Ms : Finset ℕ) (b c : ℕ → ℂ) (A c₀ : ℕ) :
    ‖∑ z ∈ Zs, b z * ∑ m ∈ Ms, c m * G (z + A * m + c₀)‖ ^ 2 ≤
      (∫ ξ in (0 : ℝ)..1, ‖ghat G S ξ‖ ^ 2 *
          ‖∑ m ∈ Ms, c m * e (((A * m + c₀ : ℕ) : ℝ) * ξ)‖ ^ 2) *
        ∑ z ∈ Zs, ‖b z‖ ^ 2 := by
  set E : ℝ → ℂ := fun ξ => ∑ m ∈ Ms, c m * e (((A * m + c₀ : ℕ) : ℝ) * ξ) with hE
  set B : ℝ → ℂ := fun ξ => ∑ z ∈ Zs, b z * e ((z : ℝ) * ξ) with hB
  have hEc : Continuous E := continuous_expSum c Ms (fun m => A * m + c₀)
  have hBc : Continuous B := continuous_expSum b Zs (fun z => z)
  have hgc := continuous_ghat G S
  -- `Σ = ∫ Ĝ B E`
  have hrep : ∑ z ∈ Zs, b z * ∑ m ∈ Ms, c m * G (z + A * m + c₀) =
      ∫ ξ in (0 : ℝ)..1, ghat G S ξ * (B ξ * E ξ) := by
    have hexp : ∀ ξ : ℝ, ghat G S ξ * (B ξ * E ξ) = ∑ z ∈ Zs, ∑ m ∈ Ms,
        b z * c m * (ghat G S ξ * e (((z + A * m + c₀ : ℕ) : ℝ) * ξ)) := by
      intro ξ
      simp only [hB, hE]
      rw [sum_mul_sum, mul_sum]; apply sum_congr rfl; intro z _
      rw [mul_sum]; apply sum_congr rfl; intro m _
      have : e ((z : ℝ) * ξ) * e (((A * m + c₀ : ℕ) : ℝ) * ξ) =
          e (((z + A * m + c₀ : ℕ) : ℝ) * ξ) := by
        rw [← e_add]; congr 1; push_cast; ring
      rw [← this]; ring
    simp_rw [hexp]
    rw [intervalIntegral.integral_finsetSum]
    · apply sum_congr rfl; intro z _
      rw [intervalIntegral.integral_finsetSum]
      · rw [mul_sum]; apply sum_congr rfl; intro m _
        rw [intervalIntegral.integral_const_mul, fourier_inv G S hG]; ring
      · intro m _
        exact (continuous_const.mul (hgc.mul (continuous_e.comp (continuous_const.mul
          continuous_id)))).intervalIntegrable _ _
    · intro z _
      exact (continuous_finsetSum _ (fun m _ => continuous_const.mul (hgc.mul
        (continuous_e.comp (continuous_const.mul continuous_id))))).intervalIntegrable _ _
  rw [hrep]
  have hn : ‖∫ ξ in (0 : ℝ)..1, ghat G S ξ * (B ξ * E ξ)‖ ≤
      ∫ ξ in (0 : ℝ)..1, (‖ghat G S ξ‖ * ‖E ξ‖) * ‖B ξ‖ := by
    refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans (le_of_eq ?_)
    apply intervalIntegral.integral_congr; intro ξ _; simp only
    rw [norm_mul, norm_mul]; ring
  have hcs := integral_mul_sq_le (fun ξ => ‖ghat G S ξ‖ * ‖E ξ‖) (fun ξ => ‖B ξ‖)
    (hgc.norm.mul hEc.norm) hBc.norm 0
  rw [zero_add] at hcs
  have hpar : ∫ ξ in (0 : ℝ)..1, ‖B ξ‖ ^ 2 = ∑ z ∈ Zs, ‖b z‖ ^ 2 := by
    have := parseval_torus Zs b 0; rw [zero_add] at this; exact this
  have hI0 : 0 ≤ ∫ ξ in (0 : ℝ)..1, (‖ghat G S ξ‖ * ‖E ξ‖) * ‖B ξ‖ :=
    intervalIntegral.integral_nonneg zero_le_one (fun _ _ => by positivity)
  calc ‖∫ ξ in (0 : ℝ)..1, ghat G S ξ * (B ξ * E ξ)‖ ^ 2
      ≤ (∫ ξ in (0 : ℝ)..1, (‖ghat G S ξ‖ * ‖E ξ‖) * ‖B ξ‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hn 2
    _ ≤ (∫ ξ in (0 : ℝ)..1, (‖ghat G S ξ‖ * ‖E ξ‖) ^ 2) * ∫ ξ in (0 : ℝ)..1, ‖B ξ‖ ^ 2 := hcs
    _ = _ := by
        rw [hpar]; congr 1
        apply intervalIntegral.integral_congr; intro ξ _; simp only; ring

/-- **L4.3a, the `Ω` step.** With `Ω = {ξ : |E(ξ)| ≥ η/2}`:
`η² Z ≤ ∫_𝕋 F |E|²`, `∫_𝕋 F ≤ Z`, `F ≥ 0`, `|E| ≤ 1` give `∫_𝕋 1_Ω F ≥ (3/4) η² Z`. -/
theorem omega_step (F : ℝ → ℝ) (E : ℝ → ℂ) (hF : Continuous F) (hE : Continuous E)
    (hF0 : ∀ ξ, 0 ≤ F ξ) (hE1 : ∀ ξ, ‖E ξ‖ ≤ 1) (η Z : ℝ)
    (hlow : η ^ 2 * Z ≤ ∫ ξ in Set.Ioc (0 : ℝ) 1, F ξ * ‖E ξ‖ ^ 2)
    (hup : ∫ ξ in Set.Ioc (0 : ℝ) 1, F ξ ≤ Z) :
    3 / 4 * (η ^ 2 * Z) ≤
      ∫ ξ in Set.Ioc (0 : ℝ) 1, Set.indicator {ξ | η / 2 ≤ ‖E ξ‖} F ξ := by
  set I := Set.Ioc (0 : ℝ) 1
  set Ω := {ξ : ℝ | η / 2 ≤ ‖E ξ‖} with hΩ
  have hΩm : MeasurableSet Ω := measurableSet_le measurable_const hE.norm.measurable
  have hint : ∀ g : ℝ → ℝ, Continuous g → IntegrableOn g I := fun g hg =>
    (hg.integrableOn_Icc (a := 0) (b := 1)).mono_set Set.Ioc_subset_Icc_self
  have hFE : Continuous (fun ξ => F ξ * ‖E ξ‖ ^ 2) := hF.mul (hE.norm.pow 2)
  have hind : IntegrableOn (Ω.indicator F) I := (hint F hF).indicator hΩm
  have hpt : ∀ ξ ∈ I, F ξ * ‖E ξ‖ ^ 2 ≤ Ω.indicator F ξ + (η / 2) ^ 2 * F ξ := by
    intro ξ _
    by_cases hξ : ξ ∈ Ω
    · rw [Set.indicator_of_mem hξ]
      have : ‖E ξ‖ ^ 2 ≤ 1 := by
        have := hE1 ξ; nlinarith [norm_nonneg (E ξ)]
      nlinarith [hF0 ξ, sq_nonneg (η / 2)]
    · rw [Set.indicator_of_notMem hξ, zero_add]
      have hlt : ‖E ξ‖ < η / 2 := not_le.mp hξ
      have : ‖E ξ‖ ^ 2 ≤ (η / 2) ^ 2 := by nlinarith [norm_nonneg (E ξ)]
      nlinarith [hF0 ξ]
  have hmono : ∫ ξ in I, F ξ * ‖E ξ‖ ^ 2 ≤ ∫ ξ in I, (Ω.indicator F ξ + (η / 2) ^ 2 * F ξ) :=
    setIntegral_mono_on (hint _ hFE) (hind.add ((hint F hF).const_mul _)) measurableSet_Ioc hpt
  rw [integral_add hind ((hint F hF).const_mul _), integral_const_mul] at hmono
  have h3 : (η / 2) ^ 2 * ∫ ξ in I, F ξ ≤ (η / 2) ^ 2 * Z :=
    mul_le_mul_of_nonneg_left hup (sq_nonneg _)
  nlinarith

/-- **L4.3a, base case up to Weyl.** If `|∑_{z∈Zs} b(z) ∑_m c(m) G(z + Am + c₀)| ≥ η₀ #Zs` with
`|b| ≤ 1`, `∑_n |G(n)|² ≤ #Zs` and `∑_m |c(m)| ≤ 1`, then
`∫_𝕋 1_Ω |Ĝ|² ≥ (3/4) η₀² #Zs`, `Ω = {ξ : |E(ξ)| ≥ η₀/2}`. -/
theorem base_case_omega (G : ℕ → ℂ) (S : Finset ℕ) (hG : ∀ n ∉ S, G n = 0)
    (Zs Ms : Finset ℕ) (b c : ℕ → ℂ) (A c₀ : ℕ) (η₀ : ℝ) (hη : 0 ≤ η₀)
    (hb : ∀ z, ‖b z‖ ≤ 1) (hGs : ∑ n ∈ S, ‖G n‖ ^ 2 ≤ Zs.card)
    (hc : ∑ m ∈ Ms, ‖c m‖ ≤ 1)
    (hS : η₀ * Zs.card ≤ ‖∑ z ∈ Zs, b z * ∑ m ∈ Ms, c m * G (z + A * m + c₀)‖) :
    3 / 4 * (η₀ ^ 2 * Zs.card) ≤
      ∫ ξ in Set.Ioc (0 : ℝ) 1,
        Set.indicator {ξ | η₀ / 2 ≤ ‖∑ m ∈ Ms, c m * e (((A * m + c₀ : ℕ) : ℝ) * ξ)‖}
          (fun ξ => ‖ghat G S ξ‖ ^ 2) ξ := by
  set E : ℝ → ℂ := fun ξ => ∑ m ∈ Ms, c m * e (((A * m + c₀ : ℕ) : ℝ) * ξ) with hE
  have hEc : Continuous E := continuous_expSum c Ms (fun m => A * m + c₀)
  have hE1 : ∀ ξ, ‖E ξ‖ ≤ 1 := by
    intro ξ
    refine (norm_sum_le _ _).trans (le_trans (le_of_eq ?_) hc)
    apply sum_congr rfl; intro m _; rw [norm_mul, norm_e, mul_one]
  have hZ : (0 : ℝ) ≤ Zs.card := Nat.cast_nonneg _
  have hcs := base_case_cs G S hG Zs Ms b c A c₀
  have hbsum : ∑ z ∈ Zs, ‖b z‖ ^ 2 ≤ Zs.card := by
    calc ∑ z ∈ Zs, ‖b z‖ ^ 2 ≤ ∑ _z ∈ Zs, (1 : ℝ) :=
          sum_le_sum fun z _ => by
            have := hb z; nlinarith [norm_nonneg (b z)]
      _ = Zs.card := by rw [sum_const, nsmul_eq_mul, mul_one]
  set J := ∫ ξ in (0 : ℝ)..1, ‖ghat G S ξ‖ ^ 2 * ‖E ξ‖ ^ 2 with hJ
  have hJ0 : 0 ≤ J := intervalIntegral.integral_nonneg zero_le_one (fun _ _ => by positivity)
  -- `η₀² #Zs ≤ J`
  have hlow : η₀ ^ 2 * Zs.card ≤ J := by
    rcases eq_or_lt_of_le hZ with h0 | hpos
    · rw [← h0]; simp [hJ0]
    · have h1 : (η₀ * Zs.card) ^ 2 ≤ J * Zs.card := by
        calc (η₀ * Zs.card) ^ 2 ≤ ‖∑ z ∈ Zs, b z * ∑ m ∈ Ms, c m * G (z + A * m + c₀)‖ ^ 2 :=
              pow_le_pow_left₀ (by positivity) hS 2
          _ ≤ J * ∑ z ∈ Zs, ‖b z‖ ^ 2 := hcs
          _ ≤ J * Zs.card := mul_le_mul_of_nonneg_left hbsum hJ0
      have : η₀ ^ 2 * Zs.card * Zs.card ≤ J * Zs.card := by nlinarith
      exact le_of_mul_le_mul_right this hpos
  have hupar : ∫ ξ in Set.Ioc (0 : ℝ) 1, ‖ghat G S ξ‖ ^ 2 ≤ Zs.card := by
    rw [← intervalIntegral.integral_of_le zero_le_one]
    have hconj : ∀ ξ : ℝ, ‖ghat G S ξ‖ = ‖∑ n ∈ S, (starRingEnd ℂ) (G n) * e (n * ξ)‖ := by
      intro ξ
      have hc : (starRingEnd ℂ) (ghat G S ξ) = ∑ n ∈ S, (starRingEnd ℂ) (G n) * e (n * ξ) := by
        unfold ghat; rw [map_sum]; apply sum_congr rfl; intro n _
        rw [map_mul, conj_e, neg_neg]
      rw [← hc, Complex.norm_conj]
    rw [intervalIntegral.integral_congr (g := fun ξ : ℝ =>
      ‖∑ n ∈ S, (starRingEnd ℂ) (G n) * e (n * ξ)‖ ^ 2) (fun ξ _ => by
        simp only; rw [hconj ξ])]
    have h := parseval_torus S (fun n => (starRingEnd ℂ) (G n)) 0
    rw [zero_add] at h
    rw [h]
    refine le_trans (le_of_eq ?_) hGs
    apply sum_congr rfl; intro n _; rw [Complex.norm_conj]
  have hJI : J = ∫ ξ in Set.Ioc (0 : ℝ) 1, ‖ghat G S ξ‖ ^ 2 * ‖E ξ‖ ^ 2 := by
    rw [hJ, intervalIntegral.integral_of_le zero_le_one]
  rw [hJI] at hlow
  exact omega_step (fun ξ => ‖ghat G S ξ‖ ^ 2) E ((continuous_ghat G S).norm.pow 2) hEc
    (fun _ => by positivity) hE1 η₀ Zs.card hlow hupar

end DigitSums.H4P.HL.C

#print axioms DigitSums.H4P.HL.C.fourier_inv
#print axioms DigitSums.H4P.HL.C.base_case_cs
#print axioms DigitSums.H4P.HL.C.omega_step
#print axioms DigitSums.H4P.HL.C.base_case_omega
