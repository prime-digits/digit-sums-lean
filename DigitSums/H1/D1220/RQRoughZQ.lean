import Mathlib
import DigitSums.H1.D1220.RQBoxCS

/-!
# D1220 — `N_roughZQ` reduced to a `U³` node and the three-pass node for `W_{Q₀} − W_{Z₀}`

Paper 1 v4.3, completion of the proof of `thm:real-quad`, stage (1) (l. 2754): "A direct
mixed-moment cube calculation gives `‖W_{Z₀} − W_{Q₀}‖_{U³(ℋ)} ≪ Q₀^{-1/8} + e^{-c'√n}`", and the SZ
clause feeds this through "the same passes" (stages (2)–(4)).

* `truncU g n` — `1_{[1,2^n)} g` (the shape of `fRQ`).
* `N_passesG g` — the three-pass inverse node (`N_passes`) for an arbitrary family `g n`;
  `N_passes exc` is literally `N_passesG (gRQ exc)` (`n_passes_iff`).
* `first_generic` — `first_of_nodes` for an arbitrary family: a stretched-exponential `U³` bound on
  `ℋ = ℤ/(8·2^n)ℤ` plus `N_passesG g` give `|E 1_I g e(G)| ≪ e^{-n^c}` (box-CS is now a theorem).
* `N_U3ZQ κ` — the mixed-moment cube node, stretched-exponential form.
* `roughZQ_of_nodes : N_U3ZQ κ → N_passesG (W_{Q₀} − W_{Z₀}) → N_roughZQ κ`.

Spec remark: for `κ ≤ 0`, `Z₀ = exp(κ√n) ≤ 1`, so `W_{Z₀} ≡ 1` on `x ≥ 1` and `N_roughZQ κ`,
`N_U3ZQ κ`, and the `useZ = true` clauses of `ThmRealQuad κ` are false (correlation of
`W_{Q₀} − 1` with `(−1)^x = e(x₀/2)` is `≈ −1`); the paper fixes `κ₀ > 0` (l. 200).
-/

noncomputable section

namespace DigitSums.H1.D1220.RQ

open scoped BigOperators Classical
open Real Complex
open DigitSums.H1.Spec DigitSums.H1.SpecHeadline DigitSums.H1.V36a.Item6

/-- `1_{[1,2^n)} g`. -/
def truncU (g : ℕ → ℕ → ℂ) (n : ℕ) (x : ℕ) : ℂ := if 1 ≤ x ∧ x < 2 ^ n then g n x else 0

/-- Three-pass inverse node for an arbitrary family `g` (same shape as `N_passes`). -/
def N_passesG (g : ℕ → ℕ → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ L U : ℕ, L ≤ U → U ≤ 2 ^ n → ∀ (a : ℝ) (l : Fin n → ℝ) (A : Fin n → Fin n → ℝ),
      Real.exp (-(n : ℝ) ^ c₀) ≤ ‖intervalExpAvg n L U (g n) a l A‖ →
      ∃ F₁ F₂ F₃ : ℕ → ℕ → ℂ,
        (∀ u v, ‖F₁ u v‖ ≤ 1) ∧ (∀ u v, ‖F₂ u v‖ ≤ 1) ∧ (∀ u v, ‖F₃ u v‖ ≤ 1) ∧
        Real.exp (-(n : ℝ) ^ ε) ≤
          ‖(1 / ((8 * 2 ^ n : ℕ) : ℂ) ^ 3) *
            ∑ y₁ ∈ Finset.range (8 * 2 ^ n), ∑ y₂ ∈ Finset.range (8 * 2 ^ n),
              ∑ y₃ ∈ Finset.range (8 * 2 ^ n),
                truncU g n ((y₁ + y₂ + y₃) % (8 * 2 ^ n)) * F₁ y₂ y₃ * F₂ y₁ y₃ * F₃ y₁ y₂‖

theorem n_passes_iff (exc : ℕ → Option ((ℕ → ℂ) × ℝ)) : N_passes exc ↔ N_passesG (gRQ exc) :=
  Iff.rfl

/-- Stretched-exponential `U³(ℤ/8·2^nℤ)` bound for `1_{[1,2^n)} g`. -/
def U3Small (g : ℕ → ℕ → ℂ) : Prop :=
  ∃ ρ : ℝ, 0 < ρ ∧ ∃ K : ℝ, 0 < K ∧
    ∀ n : ℕ, 1 ≤ n → gowersU3Norm8 (8 * 2 ^ n) (truncU g n) ≤ (K * Real.exp (-(n : ℝ) ^ ρ)) ^ 8

/-- **Mixed-moment cube node** (paper l. 2754): `‖1_{[1,2^n)}(W_{Q₀} − W_{Z₀})‖_{U³(ℋ)} ≪ e^{-n^ρ}`
(the paper's `Q₀^{-1/8} + e^{-c'√n}` is of this form with `ρ < 1/10`). Only plausible for `κ > 0`. -/
def N_U3ZQ (κ : ℝ) : Prop := U3Small (fun n x => WQ0 n x - WZ κ n x)

private lemma eventually_dom' {ρ K : ℝ} (hρ : 0 < ρ) (hK : 0 < K) :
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

/-- **Generic first bound**: `U3Small g` and `N_passesG g` give `|E 1_I g e(G)| ≪ e^{-n^c}`. -/
theorem first_generic (g : ℕ → ℕ → ℂ) (hU3 : U3Small g) (hpass : N_passesG g) :
    ∃ c : ℝ, 0 < c ∧ ∃ K : ℝ, 0 < K ∧
      ∀ n : ℕ, 1 ≤ n → ∀ L U : ℕ, L ≤ U → U ≤ 2 ^ n →
        ∀ (a : ℝ) (l : Fin n → ℝ) (A : Fin n → Fin n → ℝ),
          ‖intervalExpAvg n L U (g n) a l A‖ ≤ K * Real.exp (-(n : ℝ) ^ c) := by
  obtain ⟨ρ, hρ, K, hK, hL⟩ := hU3
  obtain ⟨c₀, hc₀, n₀, hP⟩ := hpass (ρ / 2) (by positivity)
  obtain ⟨n₁, hn₁⟩ := eventually_dom' hρ hK
  set n₂ := max (max n₀ n₁) 1
  set S : ℕ → ℝ := fun n => (1 / (2 ^ n : ℝ)) * ∑ x ∈ Finset.range (2 ^ n), ‖g n x‖
  have hS0 : ∀ n, 0 ≤ S n := fun n => by
    simp only [S]; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  set K₁ : ℝ := 1 + ∑ n ∈ Finset.range n₂, S n * Real.exp ((n : ℝ) ^ c₀)
  have hsum0 : 0 ≤ ∑ n ∈ Finset.range n₂, S n * Real.exp ((n : ℝ) ^ c₀) :=
    Finset.sum_nonneg fun n _ => mul_nonneg (hS0 n) (Real.exp_pos _).le
  refine ⟨c₀, hc₀, K₁, by linarith, ?_⟩
  intro n hn L U hLU hU a l A
  by_cases hsmall : n < n₂
  · have h1 := norm_intervalExpAvg_le n L U (g n) a l A
    have h2 : S n * Real.exp ((n : ℝ) ^ c₀) ≤ K₁ := by
      have := Finset.single_le_sum (f := fun n => S n * Real.exp ((n : ℝ) ^ c₀))
        (fun n _ => mul_nonneg (hS0 n) (Real.exp_pos _).le) (Finset.mem_range.mpr hsmall)
      linarith
    have h3 : S n = S n * Real.exp ((n : ℝ) ^ c₀) * Real.exp (-(n : ℝ) ^ c₀) := by
      rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    calc ‖intervalExpAvg n L U (g n) a l A‖ ≤ S n := h1
      _ = S n * Real.exp ((n : ℝ) ^ c₀) * Real.exp (-(n : ℝ) ^ c₀) := h3
      _ ≤ K₁ * Real.exp (-(n : ℝ) ^ c₀) :=
          mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
  · push Not at hsmall
    have hn0 : n₀ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hsmall
    have hn1 : n₁ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hsmall
    have hmain : ‖intervalExpAvg n L U (g n) a l A‖ ≤ Real.exp (-(n : ℝ) ^ c₀) := by
      by_contra hcon
      push Not at hcon
      obtain ⟨F₁, F₂, F₃, hF₁, hF₂, hF₃, hcorr⟩ := hP n hn0 L U hLU hU a l A hcon.le
      have hb := BoxCS.n_boxCS (8 * 2 ^ n) (truncU g n) F₁ F₂ F₃ (by positivity) hF₁ hF₂ hF₃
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

/-- **`N_roughZQ` from the mixed-moment `U³` node and the passes for `W_{Q₀} − W_{Z₀}`.** -/
theorem roughZQ_of_nodes (κ : ℝ) (hU3 : N_U3ZQ κ)
    (hpass : N_passesG (fun n x => WQ0 n x - WZ κ n x)) : N_roughZQ κ :=
  first_generic _ hU3 hpass

/-- `thm:real-quad` with `N_boxCS` discharged and `N_roughZQ` reduced. -/
theorem thm_real_quad_assembly'' (κ : ℝ) (exc : ℕ → Option ((ℕ → ℂ) × ℝ))
    (hLeng : ∀ e : ℕ → Option ((ℕ → ℂ) × ℝ), e = exc ∨ e = (fun _ => none) →
      Lit_Leng2212_09635v3_Thm2 e)
    (hcol : RQ_col)
    (hpassesOf : RQ_col → ∀ e : ℕ → Option ((ℕ → ℂ) × ℝ), Lit_Leng2212_09635v3_Thm2 e → N_passes e)
    (hsieg : N_siegelRough κ exc) (hU3 : N_U3ZQ κ)
    (hpassZQ : N_passesG (fun n x => WQ0 n x - WZ κ n x)) :
    ThmRealQuad κ exc :=
  thm_real_quad_assembly' κ exc hLeng hcol hpassesOf hsieg (roughZQ_of_nodes κ hU3 hpassZQ)

end DigitSums.H1.D1220.RQ

#print axioms DigitSums.H1.D1220.RQ.first_generic
#print axioms DigitSums.H1.D1220.RQ.roughZQ_of_nodes
#print axioms DigitSums.H1.D1220.RQ.thm_real_quad_assembly''
