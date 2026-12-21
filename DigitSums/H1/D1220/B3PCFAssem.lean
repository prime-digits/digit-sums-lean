import DigitSums.H1.D1220.B3PCFFejG
import DigitSums.H1.D1220.B3PCFejerParts
import DigitSums.H1.D1220.B3PCFShape

/-!
# D1220 / (b3): PCF-7a, the pointwise product assembly of `Node_PCFejer`

`pcf_approx`: for one well-formed cylinder `f` (interior to the collar `l`), a Fejér order `N` with `2N ≤ b^l` and
an exact-DFT threshold `Dth ≤ N`, there is a product `Θ = ∏ Θ_ρ` of per-factor trigonometric sums (phases of
the runs, exact DFT for `r0 b^(j-l) ≤ Dth`, Fejér means otherwise) with
* `massT Θ ≤ (r0 (3 + 2 log N))^(#pres + 2 #runs)`;
* every frequency of every factor list is `c / (r0 b^j)`, `|c| ≤ r0 N`, `l ≤ j ≤ n - l`;
* `‖f.eval m - Σ p.1 expCell p.2 m‖ ≤ 1_cell(m) Σ_ρ err_ρ(m)` with `err_ρ = 0` (exact factors) and
  `err_ρ = 2π δ + 2/(N δ)` if `m` is `δ`-far from the jumps at scale `j_ρ`, `2` otherwise.
-/

namespace D1220.B3

open SpecB1B5
open scoped BigOperators Classical
open Finset

theorem prod_telescope {α : Type*} (fs : List α) (g F : α → ℂ)
    (h : ∀ p ∈ fs, ‖g p‖ ≤ 1 ∧ ‖F p‖ ≤ 1) :
    ‖(fs.map g).prod - (fs.map F).prod‖ ≤ (fs.map fun p => ‖g p - F p‖).sum := by
  have := list_prod_sub_le (fs.map fun p => (g p, F p)) (by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
    exact h p hp)
  rw [List.map_map, List.map_map, List.map_map] at this
  exact this

theorem list_prod_le_pow {α : Type*} (fs : List α) (h : α → ℝ) (M : ℝ)
    (h0 : ∀ p ∈ fs, 0 ≤ h p) (hM : ∀ p ∈ fs, h p ≤ M) :
    (fs.map h).prod ≤ M ^ fs.length := by
  induction fs with
  | nil => simp
  | cons p fs ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ]
    have h1 := ih (fun q hq => h0 q (List.mem_cons_of_mem _ hq)) (fun q hq => hM q (List.mem_cons_of_mem _ hq))
    have hp0 := h0 p List.mem_cons_self
    have hpM := hM p List.mem_cons_self
    have hp : 0 ≤ (fs.map h).prod := List.prod_nonneg (by
      intro x hx; obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx; exact h0 q (List.mem_cons_of_mem _ hq))
    calc h p * (fs.map h).prod ≤ M * M ^ fs.length := mul_le_mul hpM h1 hp (hp0.trans hpM)
      _ = M ^ fs.length * M := mul_comm _ _

/-- phase of one run as a one-term list. -/
noncomputable def phaseList (b r0 : ℕ) (x : ℕ × ℕ × ℤ) : List (ℂ × ℝ) :=
  [((1 : ℂ), ((x.2.2 % (r0 : ℤ) : ℤ) : ℝ) / ((r0 : ℝ) * (b : ℝ) ^ x.1))]

theorem phase_prod (b r0 : ℕ) (m : ℕ) :
    ∀ rs : List (ℕ × ℕ × ℤ),
      ((rs.map (phaseList b r0)).map fun A => evalT A (m : ℝ)).prod = ep (theta0 b r0 rs * m) := by
  intro rs
  induction rs with
  | nil => simp [theta0, ep]
  | cons x rs ih =>
    simp only [List.map_cons, List.prod_cons, ih]
    unfold theta0
    rw [List.map_cons, List.sum_cons, add_mul, ep_add]
    unfold theta0 at *
    simp [phaseList, evalT]

theorem ePhase_eq_ep (t : ℝ) : ePhase t = ep t := rfl

end D1220.B3
