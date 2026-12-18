import DigitSums.H4P.SpecHL

/-!
# HL2b_Holder — blueprint node T0a (`L^s` from `L²`: the Hölder steps)

Paper: `notes/duet/inputs-h4-paper/H4-reframed-v3-r10362.tex` (v3), Section 3, line 263:
"by Hölder's inequality, `‖g‖_{L^s}^s ≤ ‖g‖_{L^2} ‖g‖_{L^{2s-2}}^{s-1}` for `s > 2`. … Thus it
suffices to prove `eq:HL-moment` for `s = 2`."

Norms are those of `eq:HL-moment` (reading R2 of `SpecHL`): normalised counting measure on
`{1, …, H}`, `‖g‖_{L^s(h≤H)}^s = avgPow H s g = H⁻¹ ∑_{1≤h≤H} |g h|^s`.

PROVED (complete proofs, no axioms beyond the standard three):
* `holder_step` : the paper's inequality, `avgPow H s g ≤ ‖g‖₂ · ‖g‖_{2s-2}^{s-1}`, for every
  real `s > 1` (the paper states `s > 2`; the proof is Cauchy–Schwarz and needs only `s > 1`).
* `holder_step_sqrt` : the same in the form `avgPow H s g ≤ √(avgPow H 2 g) · √(avgPow H (2s-2) g)`.
* `avgPow_le_two` : monotonicity for `0 < s ≤ 2`, `avgPow H s g ≤ (avgPow H 2 g)^{s/2}` (power
  mean inequality). The paper uses this implicitly for `1 ≤ s < 2` in "it suffices to prove
  `s = 2`".
* `tendsto_avgPow_of_two` : the reduction "it suffices to prove `s = 2`" in the exact form used:
  if `avgPow (H X) 2 (g X) → 0` and every moment `avgPow (H X) t (g X)` (`t ≥ 2`) is eventually
  bounded, then `avgPow (H X) s (g X) → 0` for every `s ≥ 1` (indeed every `s > 0`). The moment
  bounds are a hypothesis here; in the paper they come from the Selberg sieve (node T0b) and the
  singular-series moments (node T0c, file `HL2b_SingularMoments.lean`).
-/

open Finset Filter Real

namespace H4P.HL2b

open H4P.SpecHL

/-- `‖g‖_{L^s(h≤H)} = (avgPow H s g)^{1/s}`. -/
noncomputable def lpNorm (H : ℕ) (s : ℝ) (g : ℕ → ℝ) : ℝ := avgPow H s g ^ (1 / s)

theorem avgPow_nonneg (H : ℕ) (s : ℝ) (g : ℕ → ℝ) : 0 ≤ avgPow H s g := by
  unfold avgPow
  exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => rpow_nonneg (abs_nonneg _) _)

/-- Cauchy–Schwarz form of the Hölder step: for `s ≥ 1`,
`avgPow H s g ≤ √(avgPow H 2 g) · √(avgPow H (2s-2) g)`. -/
theorem holder_step_sqrt (H : ℕ) (s : ℝ) (hs : 1 ≤ s) (g : ℕ → ℝ) :
    avgPow H s g ≤ √(avgPow H 2 g) * √(avgPow H (2 * s - 2) g) := by
  unfold avgPow
  set c : ℝ := 1 / (H : ℝ) with hc
  have hc0 : 0 ≤ c := by positivity
  -- termwise: |g|^s = |g| * |g|^(s-1), and (|g|^(s-1))^2 = |g|^(2s-2)
  have hterm : ∀ h, |g h| ^ s = |g h| * |g h| ^ (s - 1) := by
    intro h
    have hs0 : (1 : ℝ) + (s - 1) ≠ 0 := by linarith
    calc |g h| ^ s = |g h| ^ ((1 : ℝ) + (s - 1)) := by ring_nf
      _ = |g h| ^ (1 : ℝ) * |g h| ^ (s - 1) := rpow_add' (abs_nonneg _) hs0
      _ = |g h| * |g h| ^ (s - 1) := by rw [rpow_one]
  have hsq1 : ∀ h, |g h| ^ (2 : ℝ) = |g h| ^ 2 := fun h => rpow_two _
  have hsq2 : ∀ h, |g h| ^ (2 * s - 2) = (|g h| ^ (s - 1)) ^ 2 := by
    intro h
    rw [← rpow_natCast, ← rpow_mul (abs_nonneg _)]
    congr 1
    push_cast; ring
  have hCS := sum_mul_le_sqrt_mul_sqrt (Icc 1 H) (fun h => |g h|) (fun h => |g h| ^ (s - 1))
  rw [show ∑ h ∈ Icc 1 H, |g h| ^ s = ∑ h ∈ Icc 1 H, |g h| * |g h| ^ (s - 1) from
    sum_congr rfl fun h _ => hterm h]
  simp_rw [hsq1, hsq2]
  rw [sqrt_mul hc0, sqrt_mul hc0]
  have hcc : √c * √c = c := mul_self_sqrt hc0
  calc c * ∑ h ∈ Icc 1 H, |g h| * |g h| ^ (s - 1)
      ≤ c * (√(∑ h ∈ Icc 1 H, |g h| ^ 2) * √(∑ h ∈ Icc 1 H, (|g h| ^ (s - 1)) ^ 2)) :=
        mul_le_mul_of_nonneg_left hCS hc0
    _ = √c * √(∑ h ∈ Icc 1 H, |g h| ^ 2) * (√c * √(∑ h ∈ Icc 1 H, (|g h| ^ (s - 1)) ^ 2)) := by
        nth_rewrite 1 [← hcc]; ring

/-- **T0a, paper form (line 263).** For `s > 1` (the paper: `s > 2`),
`‖g‖_{L^s}^s ≤ ‖g‖_{L^2} ‖g‖_{L^{2s-2}}^{s-1}`. -/
theorem holder_step (H : ℕ) (s : ℝ) (hs : 1 < s) (g : ℕ → ℝ) :
    avgPow H s g ≤ lpNorm H 2 g * lpNorm H (2 * s - 2) g ^ (s - 1) := by
  have h1 := holder_step_sqrt H s hs.le g
  have hA := avgPow_nonneg H 2 g
  have hB := avgPow_nonneg H (2 * s - 2) g
  unfold lpNorm
  rw [← sqrt_eq_rpow, ← rpow_mul hB]
  have : 1 / (2 * s - 2) * (s - 1) = 1 / 2 := by
    field_simp
  rw [this, ← sqrt_eq_rpow]
  exact h1

/-- **Monotonicity for `0 < s ≤ 2`:** `avgPow H s g ≤ (avgPow H 2 g)^{s/2}`. -/
theorem avgPow_le_two (H : ℕ) (s : ℝ) (hs0 : 0 < s) (hs2 : s ≤ 2) (g : ℕ → ℝ) :
    avgPow H s g ≤ avgPow H 2 g ^ (s / 2) := by
  rcases Nat.eq_zero_or_pos H with rfl | hH
  · simp only [avgPow, CharP.cast_eq_zero, div_zero, zero_mul]
    exact rpow_nonneg le_rfl _
  have hHr : (0 : ℝ) < H := by exact_mod_cast hH
  have hcard : ((Icc 1 H).card : ℝ) = H := by simp
  set w : ℕ → ℝ := fun _ => 1 / (H : ℝ)
  have hw : ∀ i ∈ Icc 1 H, 0 ≤ w i := fun _ _ => by positivity
  have hw' : ∑ i ∈ Icc 1 H, w i = 1 := by
    simp only [w, sum_const, nsmul_eq_mul, hcard]; field_simp
  have hp : 1 ≤ 2 / s := by rw [le_div_iff₀ hs0]; linarith
  have hz : ∀ i ∈ Icc 1 H, 0 ≤ |g i| ^ s := fun _ _ => rpow_nonneg (abs_nonneg _) _
  have key := rpow_arith_mean_le_arith_mean_rpow (Icc 1 H) w (fun i => |g i| ^ s) hw hw' hz hp
  have hrw : ∀ i, (|g i| ^ s) ^ (2 / s) = |g i| ^ (2 : ℝ) := by
    intro i
    rw [← rpow_mul (abs_nonneg _)]
    congr 1; field_simp
  simp only [hrw] at key
  have hL : avgPow H s g = ∑ i ∈ Icc 1 H, w i * |g i| ^ s := by
    simp only [avgPow, w, mul_sum]
  have hR : avgPow H 2 g = ∑ i ∈ Icc 1 H, w i * |g i| ^ (2 : ℝ) := by
    simp only [avgPow, w, mul_sum]
  rw [hL, hR]
  have hnn : 0 ≤ ∑ i ∈ Icc 1 H, w i * |g i| ^ s :=
    sum_nonneg fun i hi => mul_nonneg (hw i hi) (hz i hi)
  calc ∑ i ∈ Icc 1 H, w i * |g i| ^ s
      = ((∑ i ∈ Icc 1 H, w i * |g i| ^ s) ^ (2 / s)) ^ (s / 2) := by
        rw [← rpow_mul hnn]
        have : 2 / s * (s / 2) = 1 := by field_simp
        rw [this, rpow_one]
    _ ≤ (∑ i ∈ Icc 1 H, w i * |g i| ^ (2 : ℝ)) ^ (s / 2) :=
        rpow_le_rpow (rpow_nonneg hnn _) key (by positivity)

/-- **The reduction "it suffices to prove `s = 2`" (line 263).** Let `g X` be a family of
functions and `H X` a family of scales. If the `L²` moment tends to `0` and every moment
`t ≥ 2` is eventually bounded, then every moment `s > 0` (in particular every `1 ≤ s < ∞`)
tends to `0`. -/
theorem tendsto_avgPow_of_two {ι : Type*} {l : Filter ι} (H : ι → ℕ) (g : ι → ℕ → ℝ)
    (h2 : Tendsto (fun X => avgPow (H X) 2 (g X)) l (nhds 0))
    (hbdd : ∀ t : ℝ, 2 ≤ t → ∃ B : ℝ, ∀ᶠ X in l, avgPow (H X) t (g X) ≤ B)
    (s : ℝ) (hs : 0 < s) :
    Tendsto (fun X => avgPow (H X) s (g X)) l (nhds 0) := by
  rcases le_or_gt s 2 with hs2 | hs2
  · -- `0 < s ≤ 2`: monotonicity
    have hlim : Tendsto (fun X => avgPow (H X) 2 (g X) ^ (s / 2)) l (nhds 0) := by
      have := h2.rpow_const (p := s / 2) (Or.inr (by positivity))
      simpa [zero_rpow (by positivity : s / 2 ≠ 0)] using this
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun X => avgPow_nonneg _ _ _) (fun X => avgPow_le_two _ _ hs hs2 _)
  · -- `s > 2`: Cauchy–Schwarz with the bounded `(2s-2)`-th moment
    obtain ⟨B, hB⟩ := hbdd (2 * s - 2) (by linarith)
    have hlim : Tendsto (fun X => √(avgPow (H X) 2 (g X)) * √(max B 0)) l (nhds 0) := by
      have := (h2.sqrt).mul_const (√(max B 0))
      simpa using this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun X => avgPow_nonneg _ _ _) ?_
    filter_upwards [hB] with X hX
    refine (holder_step_sqrt _ s (by linarith) _).trans ?_
    exact mul_le_mul_of_nonneg_left (sqrt_le_sqrt (hX.trans (le_max_left _ _)))
      (sqrt_nonneg _)

end H4P.HL2b

#print axioms H4P.HL2b.holder_step_sqrt
#print axioms H4P.HL2b.holder_step
#print axioms H4P.HL2b.avgPow_le_two
#print axioms H4P.HL2b.tendsto_avgPow_of_two
