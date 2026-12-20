import Mathlib
import DigitSums.H1.D1220.RQSpec

/-!
# D1220 — non-circular assembly of `thm:real-quad` (Thm 1.5)

`thm_real_quad_assembly`: `ThmRealQuad κ exc` from
* `Lit_Leng2212_09635v3_Thm2 exc` (Leng, arXiv:2212.09635v3, Thm 2),
* `N_passes exc`  (three-pass inverse step; consumes `prop:rq-col`, `prop:rq-res`),
* `N_boxCS`       (box Cauchy–Schwarz on `ℤ/Nℤ`),
* `N_siegelRough κ exc`, `N_roughZQ κ` (Siegel removal / effective `W_{Z₀}` comparison).
None of these nodes mentions `intervalExpAvg` with an *upper* bound for `Λ − Λ_S`: the first bound
is obtained by contradiction (Leng + box-CS against the inverse node) plus a finite-`n` constant.
Also: `lit_leng_to_v36a` (the new `Lit_` implies the repo's `LengU3PrimeInput`), and reuse of
`V36a.Item6.thm1_rough_of_siegel_bound` (via `RealQuadTransfer`'s wiring pattern) for the second bound.
-/

noncomputable section

namespace DigitSums.H1.D1220.RQ

open scoped BigOperators Classical
open Real Complex
open DigitSums.H1.Spec DigitSums.H1.SpecHeadline DigitSums.H1.V36a.Item6

private lemma norm_e' (t : ℝ) : ‖e t‖ = 1 := by
  unfold e
  have h : (2 : ℂ) * Real.pi * Complex.I * (t : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

/-- Trivial bound `|E 1_I g e(G)| ≤ E_{x<2^n} |g|`. -/
theorem norm_intervalExpAvg_le (n L U : ℕ) (g : ℕ → ℂ) (a : ℝ) (l : Fin n → ℝ)
    (A : Fin n → Fin n → ℝ) :
    ‖intervalExpAvg n L U g a l A‖ ≤ (1 / (2 ^ n : ℝ)) * ∑ x ∈ Finset.range (2 ^ n), ‖g x‖ := by
  unfold intervalExpAvg
  rw [norm_mul]
  have h1 : ‖(1 / ((2 ^ n : ℕ) : ℂ))‖ = 1 / (2 ^ n : ℝ) := by
    rw [norm_div, norm_one, Complex.norm_natCast]; push_cast; ring
  rw [h1]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun x _ => ?_)
  split_ifs
  · rw [norm_mul, norm_e', mul_one]
  · rw [norm_zero]; exact norm_nonneg _

private lemma intervalExpAvg_sub' (n L U : ℕ) (g₁ g₂ : ℕ → ℂ)
    (a : ℝ) (l : Fin n → ℝ) (A : Fin n → Fin n → ℝ) :
    intervalExpAvg n L U (fun x => g₁ x - g₂ x) a l A =
      intervalExpAvg n L U g₁ a l A - intervalExpAvg n L U g₂ a l A := by
  unfold intervalExpAvg
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  split_ifs <;> ring

/-- The new literature input implies the repo's `V36a.Item6.LengU3PrimeInput` (which is weaker:
there `exc` may depend on `n` and only `‖χ‖ ≤ 1`, `0 < σ < 1` is required). -/
theorem lit_leng_to_v36a (exc : ℕ → Option ((ℕ → ℂ) × ℝ))
    (hS : ∀ n, 1 ≤ n → IsSiegelData n (exc n)) (h : Lit_Leng2212_09635v3_Thm2 exc) :
    LengU3PrimeInput := by
  obtain ⟨ρ, hρ, K, hK, hL⟩ := h
  refine ⟨ρ, hρ, K, hK, fun n hn => ⟨exc n, ?_, hL n hn⟩⟩
  have hD := hS n hn
  generalize exc n = o at hD ⊢
  rcases o with _ | ⟨χ, σ⟩
  · trivial
  · obtain ⟨⟨f, -, -, -, hcop, hncop, -, -⟩, hσ1, hσ2⟩ := hD
    refine ⟨fun x => ?_, by linarith, hσ2⟩
    by_cases hx : Nat.Coprime x f
    · rcases hcop x hx with h1 | h1 <;> simp [h1]
    · simp [hncop x hx]

/-- Eventual domination `K e^{−n^ρ} < e^{−n^{ρ/2}}`. -/
private lemma eventually_dom {ρ K : ℝ} (hρ : 0 < ρ) (hK : 0 < K) :
    ∃ n₁ : ℕ, ∀ n ≥ n₁, K * Real.exp (-(n : ℝ) ^ ρ) < Real.exp (-(n : ℝ) ^ (ρ / 2)) := by
  have ht : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ (ρ / 2)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop
  obtain ⟨n₁, hn₁⟩ := Filter.eventually_atTop.mp
    (ht.eventually_ge_atTop (max 2 (Real.log K + 2)))
  refine ⟨n₁, fun n hn => ?_⟩
  have htn := hn₁ n hn
  set t := (n : ℝ) ^ (ρ / 2) with htdef
  have ht2 : 2 ≤ t := le_trans (le_max_left _ _) htn
  have htK : Real.log K + 2 ≤ t := le_trans (le_max_right _ _) htn
  have hsq : (n : ℝ) ^ ρ = t ^ 2 := by
    rw [htdef, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
    congr 1; push_cast; ring
  rw [hsq]
  have hKe : K = Real.exp (Real.log K) := (Real.exp_log hK).symm
  rw [hKe, ← Real.exp_add, Real.exp_lt_exp]
  nlinarith

/-- **First bound of `eq:rq-main` from Leng + box-CS + the inverse node.** -/
theorem first_of_nodes (exc : ℕ → Option ((ℕ → ℂ) × ℝ))
    (hLeng : Lit_Leng2212_09635v3_Thm2 exc) (hbox : N_boxCS) (hpass : N_passes exc) :
    ThmRealQuad_first exc := by
  obtain ⟨ρ, hρ, K, hK, hL⟩ := hLeng
  obtain ⟨c₀, hc₀, n₀, hP⟩ := hpass (ρ / 2) (by positivity)
  obtain ⟨n₁, hn₁⟩ := eventually_dom hρ hK
  set n₂ := max (max n₀ n₁) 1
  set S : ℕ → ℝ := fun n => (1 / (2 ^ n : ℝ)) * ∑ x ∈ Finset.range (2 ^ n), ‖gRQ exc n x‖
  have hS0 : ∀ n, 0 ≤ S n := fun n => by
    simp only [S]; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  set K₁ : ℝ := 1 + ∑ n ∈ Finset.range n₂, S n * Real.exp ((n : ℝ) ^ c₀)
  have hsum0 : 0 ≤ ∑ n ∈ Finset.range n₂, S n * Real.exp ((n : ℝ) ^ c₀) :=
    Finset.sum_nonneg fun n _ => mul_nonneg (hS0 n) (Real.exp_pos _).le
  refine ⟨c₀, hc₀, K₁, by linarith, ?_⟩
  intro n hn L U hLU hU a l A
  by_cases hsmall : n < n₂
  · have h1 := norm_intervalExpAvg_le n L U (gRQ exc n) a l A
    have h2 : S n * Real.exp ((n : ℝ) ^ c₀) ≤ K₁ := by
      have := Finset.single_le_sum (f := fun n => S n * Real.exp ((n : ℝ) ^ c₀))
        (fun n _ => mul_nonneg (hS0 n) (Real.exp_pos _).le) (Finset.mem_range.mpr hsmall)
      linarith
    have h3 : S n = S n * Real.exp ((n : ℝ) ^ c₀) * Real.exp (-(n : ℝ) ^ c₀) := by
      rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    calc ‖intervalExpAvg n L U (gRQ exc n) a l A‖ ≤ S n := h1
      _ = S n * Real.exp ((n : ℝ) ^ c₀) * Real.exp (-(n : ℝ) ^ c₀) := h3
      _ ≤ K₁ * Real.exp (-(n : ℝ) ^ c₀) :=
          mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
  · push Not at hsmall
    have hn0 : n₀ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hsmall
    have hn1 : n₁ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hsmall
    have hmain : ‖intervalExpAvg n L U (gRQ exc n) a l A‖ ≤ Real.exp (-(n : ℝ) ^ c₀) := by
      by_contra hcon
      push Not at hcon
      obtain ⟨F₁, F₂, F₃, hF₁, hF₂, hF₃, hcorr⟩ := hP n hn0 L U hLU hU a l A hcon.le
      have hb := hbox (8 * 2 ^ n) (fRQ exc n) F₁ F₂ F₃ (by positivity) hF₁ hF₂ hF₃
      have hg := hL n hn
      have hle8 := le_trans hb hg
      have hX : 0 ≤ K * Real.exp (-(n : ℝ) ^ ρ) := by positivity
      have hle := (pow_le_pow_iff_left₀ (norm_nonneg _) hX (by norm_num : (8 : ℕ) ≠ 0)).mp hle8
      have := hn₁ n hn1
      linarith
    calc _ ≤ Real.exp (-(n : ℝ) ^ c₀) := hmain
      _ = 1 * Real.exp (-(n : ℝ) ^ c₀) := (one_mul _).symm
      _ ≤ K₁ * Real.exp (-(n : ℝ) ^ c₀) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le

/-- **Second bound** from the first and the Siegel-removal node, through the repo's
`V36a.Item6.thm1_rough_of_siegel_bound`. -/
theorem second_of_nodes (κ : ℝ) (exc : ℕ → Option ((ℕ → ℂ) × ℝ))
    (h1 : ThmRealQuad_first exc) (hsieg : N_siegelRough κ exc) : ThmRealQuad_second κ := by
  intro useZ B hB
  obtain ⟨c, hc, K₁, hK₁, h1a⟩ := h1
  obtain ⟨K₂, hK₂, hSW⟩ := hsieg useZ B hB
  exact thm1_rough_of_siegel_bound κ useZ exc hc hK₁ h1a hB hK₂ hSW

/-- **SZ clause** (Siegel-free world): `W_{Q₀}` bound is the first bound; `W_{Z₀}` adds `N_roughZQ`. -/
theorem sz_of_nodes (κ : ℝ) (h1 : ThmRealQuad_first (fun _ => none)) (hZQ : N_roughZQ κ) :
    ThmRealQuad_SZ κ := by
  intro useZ
  obtain ⟨c, hc, K₁, hK₁, hA⟩ := h1
  cases useZ
  · exact ⟨c, hc, K₁, hK₁, fun n hn L U hLU hU a l A => hA n hn L U hLU hU a l A⟩
  · obtain ⟨c', hc', K₂, hK₂, hB⟩ := hZQ
    refine ⟨min c c', lt_min hc hc', K₁ + K₂, by linarith, ?_⟩
    intro n hn L U hLU hU a l A
    have hsplit : intervalExpAvg n L U (fun x => vonMangoldtC x - WY κ true n x) a l A =
        intervalExpAvg n L U (gRQ (fun _ => none) n) a l A +
        intervalExpAvg n L U (fun x => WQ0 n x - WZ κ n x) a l A := by
      have e1 : (fun x => vonMangoldtC x - WY κ true n x) =
          fun x => (vonMangoldtC x - WQ0 n x) + (WQ0 n x - WZ κ n x) := by
        funext x; simp [WY]
      rw [e1]
      have e2 := intervalExpAvg_sub' n L U (fun x => vonMangoldtC x - WQ0 n x + (WQ0 n x - WZ κ n x))
        (fun x => WQ0 n x - WZ κ n x) a l A
      have e3 : (fun x => vonMangoldtC x - WQ0 n x + (WQ0 n x - WZ κ n x) - (WQ0 n x - WZ κ n x)) =
          gRQ (fun _ => none) n := by
        funext x; simp [gRQ, siegelCorrectedModel]
      rw [e3] at e2
      rw [e2]; ring
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hmono : ∀ d, min c c' ≤ d →
        Real.exp (-(n : ℝ) ^ d) ≤ Real.exp (-(n : ℝ) ^ (min c c')) := fun d hd => by
      rw [Real.exp_le_exp, neg_le_neg_iff]
      exact Real.rpow_le_rpow_of_exponent_le hn1 hd
    rw [hsplit]
    calc _ ≤ ‖intervalExpAvg n L U (gRQ (fun _ => none) n) a l A‖ +
          ‖intervalExpAvg n L U (fun x => WQ0 n x - WZ κ n x) a l A‖ := norm_add_le _ _
      _ ≤ K₁ * Real.exp (-(n : ℝ) ^ c) + K₂ * Real.exp (-(n : ℝ) ^ c') :=
          add_le_add (hA n hn L U hLU hU a l A) (hB n hn L U hLU hU a l A)
      _ ≤ K₁ * Real.exp (-(n : ℝ) ^ (min c c')) + K₂ * Real.exp (-(n : ℝ) ^ (min c c')) :=
          add_le_add (mul_le_mul_of_nonneg_left (hmono c (min_le_left _ _)) hK₁.le)
            (mul_le_mul_of_nonneg_left (hmono c' (min_le_right _ _)) hK₂.le)
      _ = (K₁ + K₂) * Real.exp (-(n : ℝ) ^ (min c c')) := by ring

/-- **`thm:real-quad` (Thm 1.5), assembled.** `prop:rq-col` enters through `hpassesOf`
(the three-pass node is the consumer of `prop:rq-col`/`prop:rq-res`; `prop:rq-res` has no Lean
statement, see `RQSpec`). The SZ clause uses Leng's input in the Siegel-free case. -/
theorem thm_real_quad_assembly (κ : ℝ) (exc : ℕ → Option ((ℕ → ℂ) × ℝ))
    (hLeng : ∀ e : ℕ → Option ((ℕ → ℂ) × ℝ), e = exc ∨ e = (fun _ => none) →
      Lit_Leng2212_09635v3_Thm2 e)
    (hcol : RQ_col)
    (hpassesOf : RQ_col → ∀ e : ℕ → Option ((ℕ → ℂ) × ℝ), Lit_Leng2212_09635v3_Thm2 e → N_passes e)
    (hbox : N_boxCS) (hsieg : N_siegelRough κ exc) (hZQ : N_roughZQ κ) :
    ThmRealQuad κ exc := by
  have h1 := first_of_nodes exc (hLeng exc (Or.inl rfl)) hbox
    (hpassesOf hcol exc (hLeng exc (Or.inl rfl)))
  refine ⟨h1, second_of_nodes κ exc h1 hsieg, fun hnone => ?_⟩
  have hL0 := hLeng _ (Or.inr rfl)
  exact sz_of_nodes κ (first_of_nodes _ hL0 hbox (hpassesOf hcol _ hL0)) hZQ

end DigitSums.H1.D1220.RQ

#print axioms DigitSums.H1.D1220.RQ.norm_intervalExpAvg_le
#print axioms DigitSums.H1.D1220.RQ.lit_leng_to_v36a
#print axioms DigitSums.H1.D1220.RQ.first_of_nodes
#print axioms DigitSums.H1.D1220.RQ.second_of_nodes
#print axioms DigitSums.H1.D1220.RQ.sz_of_nodes
#print axioms DigitSums.H1.D1220.RQ.thm_real_quad_assembly
