import Mathlib
import DigitSums.H4.Spec
import DigitSums.H4.Defs
import DigitSums.H4.PrimesAssembly
import DigitSums.H4.LinearDigit
import DigitSums.H4.GowersCS
import DigitSums.H4.CarryAutomaton
import DigitSums.H4.IntervalFourier
import DigitSums.H4.PolyCube
import DigitSums.ErdosTuran
import DigitSums.H4.PLCube

/-!
# PairLinear (Q8010): the pair estimate for linear `P`

PR "Linear polynomials", pair case. Proof chain (everything PROVED; no sorry):

* `pair_linear` ⇐ `PL.pair_linear_runs` (runs of length `H = b^η`, incomplete runs,
  recentred twists, trivial bound on bad pairs).
* `PL.pair_linear_runs` ⇐ `PL.dense_good` (A) + `PL.run_bound_of_good` (B).
* A = good pairs are dense, PROVED: tests `T1`–`T5` (PR's good-pair tests over supersets of the
  endpoint windows), each counted by `rat_count` (elementary replacement of Erdős–Turán:
  `#{k ∈ [A, A+M) : ‖(p/q)k + β‖ < δ} ≤ (M/q + 1)(2δq + 1)`), union bounds, `N ≤ H^{100/q₂}`.
* B = run bound for good pairs, PROVED from `PL.run_low_digits` (B_low) via van der Corput in
  the run variable with shifts `t < J = b^{⌊.18η⌋}` (`vdc_run`), the guard at `V_top`
  (`guard_count`), and the exact cancellation of all digits at and above `V_top` off the guard
  (`sd_shift_guard`).
* B_low = `PL.run_low_digits`, PROVED (Q8010b) from `PL.cube_core` by the generic glue
  `PL.runs_of_cubes` (PLCube.lean: iterated Cauchy–translate `Int.claim_block_deletion_vdc`, the
  twist dies in the cube `Int.claim_block_deletion_poly`, power mean over the shifts).
  Statement change (Q8010b): `run_low_digits`, `run_bound_of_good` now take `q₁` and the
  hypothesis `K ≤ b^{q₁(η+1)}` (the PR's regime `K ≪ X ≤ H^{O(1)}`; it bounds the number of blocks;
  `pair_linear_runs` supplies it). The old sub-lemma `low_gowers` was removed (unused).
* `PL.cube_core`, PROVED from `PL.cube_core_low` + `PL.high_delete`: one interval draw
  `τ ∈ [0, Δ)` deletes all digits at and above `B = b^e` (`K H^{.01}/b < B ≤ K H^{.01}`),
  guard counted by `guard_count`, cost `O(H^{-1/1000})` (`eps_bound`).
* `PL.cube_core_low`, PROVED from `PL.retained_core` + `PL.low_delete`/`PL.low_count`: bottom draws
  (multiples of `b^{v₀}`) and restricted draws (`a k_i τ ≡ D mod b^v`, `|D| < b^{p-s}`) delete
  every block but the retained one; guards counted by Erdős–Turán with the test `T1`
  (`PL.zone_count_ET`), cost `O(b^{-s})` (`eps_low`).
* `PL.retained_core`, PROVED from `PL.retained_uniform` + the carry automaton
  (`Int.claim_terminal_cube`, sorry-free): density loss `L^{K'/ns}` absorbed by `L^{-c₅}`.
* `PL.retained_uniform`, PROVED from `PL.retained_split`: base uniformization `PL.u1_bound`
  (cube of `gU` along the scaled base, `PL.cube_phiB`; `PL.ap_uniform` in PLAP.lean: Koksma for
  step functions + Erdős–Turán with the test `T5`), the shift density `PL.shift_density` (`T5`),
  independence of the draws (`PL.E_prod`, `dens_from_coords`) and the carry-array reduction
  `PL.carry_density` (`Int.claim_block_deletion_carry`).
* `PL.retained_split`, PROVED from `PL.schedule_counts` + `PL.pair_density` (density of the
  difference of two independent uniform draws from one-draw arc counts).
* `PL.schedule_counts`, PROVED from `PL.schedule_explicit` + `PL.restricted_tests` +
  `PL.restricted_lower` + `PL.restricted_arc_count`: the PR's schedule — endpoints `E`, retained
  endpoint `U = b^w` in the `T5` window, draw assignment `σ`, nonempty draw sets `T` with uniform
  laws `π` and the deletion restrictions — such that for every coordinate at most
  `C L^{1/ns} |T| / L'` draws put `a k₁ τ / U mod 1` into any arc of length `1/L'`.
* `PL.restricted_tests`, PROVED: the 2D test of `Int.claim_block_deletion_fejer2` off the
  exceptional pairs `h₁ U + h₂ V = 0` (label 1, `V > U`: at most `2 (1/(6ε)) U/V + 1` of them;
  none for label 1 below `U` since `L' V ≤ U`; none for label 2), from `T1` (`h₂ = 0`), `T5`
  (`h₁ = 0`), `T3` (label 2), `T4` (label 1).
* `PL.schedule_explicit`, PROVED (`q₂ ≥ 10^6`, `η ≥ 10^5 (q₂ + a + 1)`): endpoints
  `E = {v₀ + jℓ : j < m} ∪ {e}` (`ℓ = ⌊η/q₂⌋`, `m = ⌊(e - v₀)/ℓ⌋`, gaps in `[ℓ, 2ℓ)`; `PL.apE`),
  `w` the least `v₀ + jℓ` with `100 w ≥ 5η` (gap `ℓ`, `UR`), `σ (lab, v) = 1 + 2 ⌊(v - v₀)/ℓ⌋ + [lab]`
  (injective on `delSet E w`, decoded back in `T`), interval coordinate `[0, b^{⌊η/150⌋}) ⊆ [0, Δ)`,
  bottom coordinate `b^{v₀} [0, J/b^{v₀})`, restricted coordinates `‖a k τ/V‖ ≤ ε_v`,
  `ε_v = b^{prev(v) - ⌊ℓ/ns⌋}/(2V)` (deletion restriction by `PL.dist1_restr`), free coordinates
  `[0, J)`; one-draw counts by `PL.free_arc_count` (`PL.se_free`) with `T5` / `T2`, constant `C = 3`;
  numerics `PL.se_restr_num`, `PL.se_restr_lab`.
-/

open Finset Classical

namespace H4

namespace PL

/-- The run property of a pair `(k₁, k₂)` at scale `X`, run length `H`, degree `D`, bound `B`:
every complete run `x₀ + [0, H) ⊆ [X, 2X]` and every real twist of degree `≤ D` in the run
variable gives a run sum of norm `≤ B`. -/
def RunBound (b : ℕ) (P : Polynomial ℤ) (γ : ℝ) (D X H k₁ k₂ : ℕ) (B : ℝ) : Prop :=
  ∀ x₀ : ℕ, X ≤ x₀ → x₀ + H ≤ 2 * X → ∀ Q : Polynomial ℝ, Q.natDegree ≤ D →
    ‖∑ y ∈ range H, Spec.e (γ * (Spec.sb b (P.eval ((k₁ * (x₀ + y) : ℕ) : ℤ)) : ℝ)
        - γ * (Spec.sb b (P.eval ((k₂ * (x₀ + y) : ℕ) : ℤ)) : ℝ) + Q.eval (y : ℝ))‖ ≤ B

/-! ## Proved glue -/

lemma runs_split (f : ℕ → ℂ) (a H : ℕ) : ∀ m : ℕ,
    ∑ x ∈ Ico a (a + m * H), f x = ∑ j ∈ range m, ∑ y ∈ range H, f (a + j * H + y) := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    have hc : a + (m + 1) * H - (a + m * H) = H := by rw [Nat.succ_mul]; omega
    rw [← sum_Ico_consecutive f (by omega : a ≤ a + m * H)
        (by rw [Nat.succ_mul]; omega : a + m * H ≤ a + (m + 1) * H),
      ih, sum_Ico_eq_sum_range, hc, sum_range_succ]

lemma norm_sum_e_le (s : Finset ℕ) (g : ℕ → ℝ) : ‖∑ x ∈ s, Spec.e (g x)‖ ≤ s.card := by
  refine (norm_sum_le _ _).trans ?_
  simp [PA.e_norm]

/-- generic run decomposition: unimodular `F`, every complete run in `[X, 2X]` bounded by `B`. -/
lemma interval_of_runs_gen (F : ℕ → ℂ) (hF : ∀ x, ‖F x‖ ≤ 1) (X H : ℕ) (B : ℝ)
    (hB : 0 ≤ B) (hH : 1 ≤ H)
    (hrun : ∀ x₀ : ℕ, X ≤ x₀ → x₀ + H ≤ 2 * X → ‖∑ y ∈ range H, F (x₀ + y)‖ ≤ B)
    (a a' : ℕ) (ha : X ≤ a) (ha' : a' ≤ 2 * X) :
    ‖∑ x ∈ Ico a a', F x‖ ≤ (X : ℝ) / H * B + H := by
  have hH0 : (0 : ℝ) < H := by exact_mod_cast hH
  have hnn : (0 : ℝ) ≤ (X : ℝ) / H * B + H := by positivity
  by_cases haa : a' ≤ a
  · rw [Ico_eq_empty (by omega)]; simpa using hnn
  have haa' : a < a' := by omega
  obtain ⟨m, hm⟩ : ∃ m, m = (a' - a) / H := ⟨_, rfl⟩
  have hmH : m * H ≤ a' - a := by rw [hm]; exact Nat.div_mul_le_self _ _
  have hrem : a' - (a + m * H) < H := by
    have h1 := Nat.mod_add_div (a' - a) H
    have h2 := Nat.mod_lt (a' - a) (by omega : 0 < H)
    rw [← hm] at h1
    have : m * H = H * m := Nat.mul_comm _ _
    omega
  rw [← sum_Ico_consecutive F (by omega : a ≤ a + m * H) (by omega : a + m * H ≤ a'),
    runs_split F a H m]
  have hruns : ∀ j ∈ range m, ‖∑ y ∈ range H, F (a + j * H + y)‖ ≤ B := by
    intro j hj
    rw [mem_range] at hj
    have hjm : (j + 1) * H ≤ m * H := Nat.mul_le_mul_right _ hj
    rw [Nat.succ_mul] at hjm
    exact hrun (a + j * H) (by omega) (by omega)
  have hA : ‖∑ j ∈ range m, ∑ y ∈ range H, F (a + j * H + y)‖ ≤ m * B := by
    refine (norm_sum_le _ _).trans ?_
    refine (sum_le_sum hruns).trans ?_
    simp
  have hBr : ‖∑ x ∈ Ico (a + m * H) a', F x‖ ≤ H := by
    refine (norm_sum_le _ _).trans ?_
    refine (sum_le_sum (fun x _ => hF x)).trans ?_
    simp only [sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
    exact_mod_cast hrem.le
  have hmX : (m : ℝ) ≤ (X : ℝ) / H := by
    rw [le_div_iff₀ hH0]
    have : m * H ≤ X := by omega
    exact_mod_cast this
  calc _ ≤ ‖∑ j ∈ range m, ∑ y ∈ range H, F (a + j * H + y)‖
          + ‖∑ x ∈ Ico (a + m * H) a', F x‖ := norm_add_le _ _
    _ ≤ m * B + H := add_le_add hA hBr
    _ ≤ _ := by gcongr

/-- a good pair gives the interval bound `(X/H) B + H`. -/
lemma interval_of_runs (b : ℕ) (P : Polynomial ℤ) (γ : ℝ) (D X H k₁ k₂ : ℕ) (B : ℝ)
    (hB : 0 ≤ B) (hH : 1 ≤ H) (hgood : RunBound b P γ D X H k₁ k₂ B)
    (a a' : ℕ) (ha : X ≤ a) (ha' : a' ≤ 2 * X) (R : Polynomial ℝ) (hR : R.natDegree ≤ D) :
    ‖∑ x ∈ Ico a a', Spec.e (γ * (Spec.sb b (P.eval ((k₁ * x : ℕ) : ℤ)) : ℝ)
        - γ * (Spec.sb b (P.eval ((k₂ * x : ℕ) : ℤ)) : ℝ) + R.eval (x : ℝ))‖
      ≤ (X : ℝ) / H * B + H := by
  refine interval_of_runs_gen (fun x => Spec.e (γ * (Spec.sb b (P.eval ((k₁ * x : ℕ) : ℤ)) : ℝ)
        - γ * (Spec.sb b (P.eval ((k₂ * x : ℕ) : ℤ)) : ℝ) + R.eval (x : ℝ)))
    (fun x => (PA.e_norm _).le) X H B hB hH ?_ a a' ha ha'
  intro x₀ h1 h2
  have h := hgood x₀ h1 h2 (R.comp (Polynomial.X + Polynomial.C (x₀ : ℝ)))
    (by rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_add_C, mul_one]; exact hR)
  have heq : ∀ y : ℕ, R.eval (((x₀ + y : ℕ) : ℝ))
      = (R.comp (Polynomial.X + Polynomial.C (x₀ : ℝ))).eval (y : ℝ) := by
    intro y
    rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
      Nat.cast_add, add_comm (x₀ : ℝ)]
  simp only [heq]
  exact h


/-! ## Good-pair density: elementary rational counting (replaces Erdős–Turán) -/

lemma card_int_window (S : Finset ℤ) (a ℓ : ℝ) (hℓ : 0 ≤ ℓ)
    (h : ∀ s ∈ S, a ≤ (s:ℝ) ∧ (s:ℝ) ≤ a + ℓ) : (S.card : ℝ) ≤ ℓ + 1 := by
  by_cases hS : S.Nonempty
  · have hsub : S ⊆ Icc ⌈a⌉ ⌊a + ℓ⌋ := by
      intro s hs
      rw [mem_Icc]
      exact ⟨Int.ceil_le.mpr (h s hs).1, Int.le_floor.mpr (h s hs).2⟩
    have h1 := card_le_card hsub
    rw [Int.card_Icc] at h1
    have h3 : (S.card : ℤ) ≤ ⌊a + ℓ⌋ + 1 - ⌈a⌉ := by have := hS.card_pos; omega
    have h4 : ((S.card : ℤ) : ℝ) ≤ ((⌊a + ℓ⌋ + 1 - ⌈a⌉ : ℤ) : ℝ) := by exact_mod_cast h3
    push_cast at h4
    have := Int.floor_le (a+ℓ)
    have := Int.le_ceil a
    linarith
  · rw [not_nonempty_iff_eq_empty.mp hS]; simp; linarith

/-- RATIONAL COUNT: for `α = p/q` in lowest terms, among `M` consecutive integers `k`, at most
`(M/q + 1)(2δq + 1)` satisfy `‖αk + β‖ < δ`. -/
lemma rat_count (α : ℚ) (β δ : ℝ) (hδ : 0 ≤ δ) (A M : ℕ) :
    (((Ico A (A + M)).filter (fun k : ℕ => dist1 ((α : ℝ) * k + β) < δ)).card : ℝ)
      ≤ ((M : ℝ) / α.den + 1) * (2 * δ * α.den + 1) := by
  set q : ℕ := α.den with hq
  set p : ℤ := α.num with hp
  have hq1 : 1 ≤ q := α.den_pos
  have hqr : (0:ℝ) < q := by exact_mod_cast hq1
  have hαr : (α : ℝ) = p / q := by rw [hp, hq]; exact Rat.cast_def α
  set S := (Ico A (A + M)).filter (fun k : ℕ => dist1 ((α : ℝ) * k + β) < δ) with hS
  -- the encoding
  let w : ℕ → ℤ := fun k => p * k - q * round ((α : ℝ) * k + β)
  let f : ℕ → ℕ × ℤ := fun k => ((k - A) / q, w k)
  set W := (Ico A (A + M)).filter (fun k : ℕ => dist1 ((α : ℝ) * k + β) < δ) |>.image (fun k => w k)
    with hW
  have hwin : ∀ k ∈ S, -(q * β) - q * δ ≤ ((w k : ℤ) : ℝ) ∧
      ((w k : ℤ) : ℝ) ≤ -(q * β) - q * δ + 2 * q * δ := by
    intro k hk
    rw [hS, mem_filter] at hk
    have hd := hk.2
    unfold dist1 at hd
    have hwk : ((w k : ℤ) : ℝ) = q * ((α : ℝ) * k + β - round ((α : ℝ) * k + β)) - q * β := by
      simp only [w]; push_cast; rw [hαr]; field_simp; ring
    rw [hwk]
    have := abs_lt.mp hd
    constructor <;> nlinarith [this.1, this.2]
  have hWc : ((W.card : ℕ) : ℝ) ≤ 2 * q * δ + 1 := by
    refine card_int_window W (-(q * β) - q * δ) (2 * q * δ) (by positivity) ?_
    intro s hs
    rw [hW, mem_image] at hs
    obtain ⟨k, hk, rfl⟩ := hs
    exact hwin k hk
  have hmaps : Set.MapsTo f S (↑(range (M / q + 1) ×ˢ W : Finset (ℕ × ℤ))) := by
    intro k hk
    have hk' := hk
    rw [Finset.mem_coe, hS, mem_filter, mem_Ico] at hk'
    rw [Finset.mem_coe, mem_product, mem_range]
    simp only [f]
    refine ⟨?_, ?_⟩
    · have : (k - A) / q ≤ M / q := Nat.div_le_div_right (by omega)
      exact Nat.lt_succ_of_le this
    · rw [hW, mem_image]; exact ⟨k, hk, rfl⟩
  have hinj : Set.InjOn f S := by
    intro k hk k' hk' hkk
    rw [Finset.mem_coe, hS, mem_filter, mem_Ico] at hk hk'
    simp only [f, Prod.mk.injEq] at hkk
    obtain ⟨h1, h2⟩ := hkk
    simp only [w] at h2
    -- q ∣ p (k - k')
    have hdvd : (q:ℤ) ∣ p * ((k:ℤ) - k') := by
      refine ⟨round ((α : ℝ) * k + β) - round ((α : ℝ) * k' + β), ?_⟩
      linear_combination h2
    have hcop : IsCoprime (q:ℤ) p := by
      rw [Int.isCoprime_iff_gcd_eq_one]
      have := α.reduced
      rw [Int.gcd_comm]
      simpa [Int.gcd, hp, hq] using this
    have hdvd2 : (q:ℤ) ∣ ((k:ℤ) - k') := hcop.dvd_of_dvd_mul_left hdvd
    have hlt : ((k:ℤ) - k').natAbs < q := by
      have e1 := Nat.div_add_mod (k - A) q
      have e2 := Nat.div_add_mod (k' - A) q
      have m1 := Nat.mod_lt (k - A) (by omega : 0 < q)
      have m2 := Nat.mod_lt (k' - A) (by omega : 0 < q)
      rw [h1] at e1
      omega
    have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdvd2 (by simpa using hlt)
    omega
  have hcard := card_le_card_of_injOn f hmaps hinj
  rw [card_product, card_range] at hcard
  have hc : (S.card : ℝ) ≤ ((M / q + 1 : ℕ) : ℝ) * (W.card : ℝ) := by exact_mod_cast hcard
  have hMq : ((M / q : ℕ) : ℝ) ≤ (M : ℝ) / q := Nat.cast_div_le
  calc (S.card : ℝ) ≤ ((M / q + 1 : ℕ) : ℝ) * (W.card : ℝ) := hc
    _ ≤ ((M : ℝ) / q + 1) * (2 * δ * q + 1) := by
      push_cast
      gcongr
      linarith



lemma den_bounds (z : ℤ) (d : ℕ) (hd : 1 ≤ d) (hz : z ≠ 0) :
    ((z : ℚ) / d).den ≤ d ∧ (d : ℤ) ≤ |z| * ((z : ℚ) / d).den := by
  set α : ℚ := (z : ℚ) / d with hα
  have hd0 : (d : ℚ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have h1 : (α.num : ℚ) * d = z * α.den := by
    have e := Rat.num_div_den α
    have hden : (α.den : ℚ) ≠ 0 := by exact_mod_cast α.den_nz
    have : (α.num : ℚ) / α.den = z / d := by rw [e]
    field_simp at this
    linarith
  have h2 : α.num * d = z * α.den := by exact_mod_cast h1
  have hcop : IsCoprime (α.den : ℤ) α.num := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]
    simpa [Int.gcd] using α.reduced
  have hdvd : (α.den : ℤ) ∣ α.num * d := ⟨z, by rw [h2]; ring⟩
  have hdvd2 : (α.den : ℤ) ∣ (d : ℤ) := hcop.dvd_of_dvd_mul_left hdvd
  have hden_le : α.den ≤ d := by
    have : α.den ∣ d := by exact_mod_cast hdvd2
    exact Nat.le_of_dvd (by omega) this
  refine ⟨hden_le, ?_⟩
  have hnum : α.num ≠ 0 := by
    intro h0; rw [h0, zero_mul] at h2
    have : z * (α.den : ℤ) ≠ 0 := mul_ne_zero hz (by exact_mod_cast α.den_nz)
    exact this h2.symm
  have h3 : |α.num * (d:ℤ)| = |z * α.den| := by rw [h2]
  rw [abs_mul, abs_mul] at h3
  have h4 : (1 : ℤ) ≤ |α.num| := Int.one_le_abs hnum
  have : |((d:ℕ):ℤ)| = d := abs_of_nonneg (by positivity)
  rw [this] at h3
  have : |((α.den:ℕ):ℤ)| = α.den := abs_of_nonneg (by positivity)
  rw [this] at h3
  nlinarith

/-- per-test count: among `k ∈ [K, 2K)`, at most `2δK + K|z|/d + 2δd + 1` satisfy
`‖z k / d + β‖ < δ` (`z ≠ 0`, `d ≥ 1`). -/
lemma test_count (z : ℤ) (d : ℕ) (hd : 1 ≤ d) (hz : z ≠ 0) (β δ : ℝ) (hδ : 0 ≤ δ) (K : ℕ) :
    (((Ico K (2 * K)).filter (fun k : ℕ => dist1 ((z : ℝ) * k / d + β) < δ)).card : ℝ)
      ≤ 2 * δ * K + K * |(z:ℝ)| / d + 2 * δ * d + 1 := by
  set α : ℚ := (z : ℚ) / d with hα
  obtain ⟨hq1, hq2⟩ := den_bounds z d hd hz
  rw [← hα] at hq1 hq2
  have hr := rat_count α β δ hδ K K
  have e2K : K + K = 2 * K := by ring
  rw [e2K] at hr
  have hαr : ((α : ℚ) : ℝ) = (z : ℝ) / d := by rw [hα]; push_cast; ring
  have hfil : (Ico K (2 * K)).filter (fun k : ℕ => dist1 ((z : ℝ) * k / d + β) < δ)
      = (Ico K (2 * K)).filter (fun k : ℕ => dist1 ((α : ℝ) * k + β) < δ) := by
    refine filter_congr (fun k _ => ?_)
    rw [hαr, div_mul_eq_mul_div]
  rw [hfil]
  refine hr.trans ?_
  have hq0 : (0:ℝ) < α.den := by exact_mod_cast α.den_pos
  have hd0 : (0:ℝ) < d := by exact_mod_cast hd
  have hq1r : (α.den : ℝ) ≤ d := by exact_mod_cast hq1
  have hq2r : (d : ℝ) ≤ |(z:ℝ)| * α.den := by
    have := hq2; exact_mod_cast (by push_cast at this ⊢; exact_mod_cast this)
  have hK0 : (0:ℝ) ≤ K := by positivity
  have hKq : (K : ℝ) / α.den ≤ K * |(z:ℝ)| / d := by
    rw [div_le_div_iff₀ hq0 hd0]; nlinarith
  have : ((K : ℝ) / α.den + 1) * (2 * δ * α.den + 1)
      = 2 * δ * K + K / α.den + 2 * δ * α.den + 1 := by field_simp; ring
  rw [this]
  nlinarith

/-- union over a finite parameter set. -/
lemma card_bad_union {ι : Type*} (I : Finset ℕ) (Θ : Finset ι) (Q : ℕ → Prop)
    (Bad : ι → ℕ → Prop) (B : ℝ)
    (hcov : ∀ k ∈ I, ¬ Q k → ∃ θ ∈ Θ, Bad θ k)
    (hB : ∀ θ ∈ Θ, ∀ S ⊆ I, (∀ k ∈ S, Bad θ k) → (S.card : ℝ) ≤ B) :
    ((I.filter (fun k => ¬ Q k)).card : ℝ) ≤ Θ.card * B := by
  have hsub : I.filter (fun k => ¬ Q k) ⊆ Θ.biUnion (fun θ => I.filter (fun k => Bad θ k)) := by
    intro k hk
    rw [mem_filter] at hk
    obtain ⟨θ, hθ, hb⟩ := hcov k hk.1 hk.2
    rw [mem_biUnion]
    exact ⟨θ, hθ, by rw [mem_filter]; exact ⟨hk.1, hb⟩⟩
  have h1 := (card_le_card hsub).trans card_biUnion_le
  have h2 : ((I.filter (fun k => ¬ Q k)).card : ℝ)
      ≤ ∑ θ ∈ Θ, ((I.filter (fun k => Bad θ k)).card : ℝ) := by exact_mod_cast h1
  refine h2.trans ?_
  refine (sum_le_sum (fun θ hθ => hB θ hθ _ (filter_subset _ _)
    (fun k hk => (mem_filter.mp hk).2))).trans ?_
  rw [sum_const, nsmul_eq_mul]

/-- pairs failing a first-coordinate test. -/
lemma card_pairs_fst (K : ℕ) (Q : ℕ → Prop) :
    (((Ico K (2 * K) ×ˢ Ico K (2 * K)).filter (fun p : ℕ × ℕ => ¬ Q p.1)).card : ℝ)
      = ((Ico K (2 * K)).filter (fun k => ¬ Q k)).card * K := by
  have : (Ico K (2 * K) ×ˢ Ico K (2 * K)).filter (fun p : ℕ × ℕ => ¬ Q p.1)
      = ((Ico K (2 * K)).filter (fun k => ¬ Q k)) ×ˢ Ico K (2 * K) := by
    ext p; simp only [mem_filter, mem_product]; tauto
  rw [this, card_product, Nat.card_Ico]
  have : 2 * K - K = K := by omega
  rw [this]; push_cast; ring

/-- pairs failing a second-coordinate test. -/
lemma card_pairs_snd (K : ℕ) (Q : ℕ → Prop) :
    (((Ico K (2 * K) ×ˢ Ico K (2 * K)).filter (fun p : ℕ × ℕ => ¬ Q p.2)).card : ℝ)
      = ((Ico K (2 * K)).filter (fun k => ¬ Q k)).card * K := by
  have : (Ico K (2 * K) ×ˢ Ico K (2 * K)).filter (fun p : ℕ × ℕ => ¬ Q p.2)
      = Ico K (2 * K) ×ˢ ((Ico K (2 * K)).filter (fun k => ¬ Q k)) := by
    ext p; simp only [mem_filter, mem_product]; tauto
  rw [this, card_product, Nat.card_Ico]
  have : 2 * K - K = K := by omega
  rw [this]; push_cast; ring

/-! ## The good-pair tests (PR "Linear polynomials", pair case)

`H = b^η`, `L = b^lv` (`lv = η / q₂`, i.e. `ℓ = 1/q₂`), `N = L^100`. Each test is taken over a
SUPERSET of the PR's endpoint ranges (all radix powers in the stated windows), so `Good` is at
least as strict as the PR's good-pair condition. -/

/-- `H` as a real number. -/
noncomputable def Hr (b η : ℕ) : ℝ := (b : ℝ) ^ η

/-- `N = L^100`. -/
def Nb (b lv : ℕ) : ℤ := ((b ^ lv) ^ 100 : ℕ)

/-- `V` window: `H^{.01} ≤ V ≤ K H^{.01}`. -/
def VR (b η K v : ℕ) : Prop :=
  Hr b η ^ ((1:ℝ)/100) ≤ (b:ℝ) ^ v ∧ (b:ℝ) ^ v ≤ K * Hr b η ^ ((1:ℝ)/100)

/-- `U` window: `H^{.05} ≤ U < L H^{.05}`. -/
def UR (b η lv w : ℕ) : Prop :=
  Hr b η ^ ((5:ℝ)/100) ≤ (b:ℝ) ^ w ∧ (b:ℝ) ^ w < (b:ℝ) ^ lv * Hr b η ^ ((5:ℝ)/100)

/-- `V₀` window: `H^{.01} ≤ V₀ < L H^{.01}`. -/
def V0R (b η lv v : ℕ) : Prop :=
  Hr b η ^ ((1:ℝ)/100) ≤ (b:ℝ) ^ v ∧ (b:ℝ) ^ v < (b:ℝ) ^ lv * Hr b η ^ ((1:ℝ)/100)

/-- test 1: `‖n a k / V‖ ≥ H^{-.15}`. -/
def T1 (b a η lv K k : ℕ) : Prop :=
  ∀ v, VR b η K v → ∀ n : ℤ, n ≠ 0 → |n| ≤ Nb b lv →
    Hr b η ^ (-(15:ℝ)/100) ≤ dist1 ((n:ℝ) * a * k / (b:ℝ) ^ v)

/-- test 2: `‖l V₀ a k₁ / U‖ ≥ H^{-.15}`. -/
def T2 (b a η lv k₁ : ℕ) : Prop :=
  ∀ w v₀, UR b η lv w → V0R b η lv v₀ → ∀ l : ℤ, l ≠ 0 → |l| ≤ Nb b lv →
    Hr b η ^ (-(15:ℝ)/100) ≤ dist1 ((l:ℝ) * (b:ℝ) ^ v₀ * a * k₁ / (b:ℝ) ^ w)

/-- test 3 (mixed labels): `‖l a k₁/U + n a k₂/V‖ ≥ H^{-.15}`. -/
def T3 (b a η lv K k₁ k₂ : ℕ) : Prop :=
  ∀ w v, UR b η lv w → VR b η K v → ∀ l n : ℤ, l ≠ 0 → n ≠ 0 → |l| ≤ Nb b lv → |n| ≤ Nb b lv →
    Hr b η ^ (-(15:ℝ)/100) ≤ dist1 ((l:ℝ) * a * k₁ / (b:ℝ) ^ w + (n:ℝ) * a * k₂ / (b:ℝ) ^ v)

/-- test 4 (same label): `‖l a k₁/U + n a k₁/V‖ ≥ H^{-.15}` when `l/U + n/V ≠ 0`. -/
def T4 (b a η lv K k₁ : ℕ) : Prop :=
  ∀ w v, UR b η lv w → VR b η K v → ∀ l n : ℤ, l ≠ 0 → n ≠ 0 → |l| ≤ Nb b lv → |n| ≤ Nb b lv →
    (l:ℝ) / (b:ℝ) ^ w + (n:ℝ) / (b:ℝ) ^ v ≠ 0 →
    Hr b η ^ (-(15:ℝ)/100) ≤ dist1 ((l:ℝ) * a * k₁ / (b:ℝ) ^ w + (n:ℝ) * a * k₁ / (b:ℝ) ^ v)

/-- test 5: `‖m a k₁ / U‖ ≥ H^{-.005}`. -/
def T5 (b a η lv k₁ : ℕ) : Prop :=
  ∀ w, UR b η lv w → ∀ m : ℤ, m ≠ 0 → |m| ≤ Nb b lv →
    Hr b η ^ (-(5:ℝ)/1000) ≤ dist1 ((m:ℝ) * a * k₁ / (b:ℝ) ^ w)

/-- PR's good pairs. -/
def Good (b a η lv K k₁ k₂ : ℕ) : Prop :=
  T1 b a η lv K k₁ ∧ T1 b a η lv K k₂ ∧ T2 b a η lv k₁ ∧ T3 b a η lv K k₁ k₂ ∧
    T4 b a η lv K k₁ ∧ T5 b a η lv k₁

/-- density of the pairs failing a pair predicate `G η lv K k₁ k₂` (with `lv = η / q₂`):
`O(K² H^{-c})` whenever `H² ≤ K ≤ b^{q₁(η+1)}`. -/
def Dense (b q₁ q₂ : ℕ) (G : ℕ → ℕ → ℕ → ℕ → ℕ → Prop) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ η K : ℕ, Hr b η ^ 2 ≤ K → K ≤ b ^ (q₁ * (η + 1)) →
    (((Ico K (2 * K) ×ˢ Ico K (2 * K)).filter
        (fun p : ℕ × ℕ => ¬ G η (η / q₂) K p.1 p.2)).card : ℝ) ≤ C * (K : ℝ) ^ 2 * Hr b η ^ (-c)

lemma Hr_one_le (b η : ℕ) (hb : 2 ≤ b) : 1 ≤ Hr b η := by
  unfold Hr; exact one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ b))

lemma dense_and (b q₁ q₂ : ℕ) (hb : 2 ≤ b) (G₁ G₂ : ℕ → ℕ → ℕ → ℕ → ℕ → Prop)
    (h₁ : Dense b q₁ q₂ G₁) (h₂ : Dense b q₁ q₂ G₂) :
    Dense b q₁ q₂ (fun η lv K k₁ k₂ => G₁ η lv K k₁ k₂ ∧ G₂ η lv K k₁ k₂) := by
  obtain ⟨c₁, hc₁, C₁, hC₁, h1⟩ := h₁
  obtain ⟨c₂, hc₂, C₂, hC₂, h2⟩ := h₂
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂, C₁ + C₂, by positivity, ?_⟩
  intro η K hK1 hK2
  have e1 := h1 η K hK1 hK2
  have e2 := h2 η K hK1 hK2
  have hH := Hr_one_le b η hb
  have m1 : Hr b η ^ (-c₁) ≤ Hr b η ^ (-(min c₁ c₂)) :=
    Real.rpow_le_rpow_of_exponent_le hH (by linarith [min_le_left c₁ c₂])
  have m2 : Hr b η ^ (-c₂) ≤ Hr b η ^ (-(min c₁ c₂)) :=
    Real.rpow_le_rpow_of_exponent_le hH (by linarith [min_le_right c₁ c₂])
  have hsub : (Ico K (2 * K) ×ˢ Ico K (2 * K)).filter
        (fun p : ℕ × ℕ => ¬ (G₁ η (η / q₂) K p.1 p.2 ∧ G₂ η (η / q₂) K p.1 p.2))
      ⊆ (Ico K (2 * K) ×ˢ Ico K (2 * K)).filter (fun p : ℕ × ℕ => ¬ G₁ η (η / q₂) K p.1 p.2)
        ∪ (Ico K (2 * K) ×ˢ Ico K (2 * K)).filter (fun p : ℕ × ℕ => ¬ G₂ η (η / q₂) K p.1 p.2) := by
    intro p hp
    rw [mem_filter] at hp
    rw [mem_union, mem_filter, mem_filter]
    by_cases g : G₁ η (η / q₂) K p.1 p.2
    · exact Or.inr ⟨hp.1, fun g2 => hp.2 ⟨g, g2⟩⟩
    · exact Or.inl ⟨hp.1, g⟩
  have hc := (card_le_card hsub).trans (card_union_le _ _)
  have hc' : (((Ico K (2 * K) ×ˢ Ico K (2 * K)).filter
        (fun p : ℕ × ℕ => ¬ (G₁ η (η / q₂) K p.1 p.2 ∧ G₂ η (η / q₂) K p.1 p.2))).card : ℝ)
      ≤ (((Ico K (2 * K) ×ˢ Ico K (2 * K)).filter
          (fun p : ℕ × ℕ => ¬ G₁ η (η / q₂) K p.1 p.2)).card : ℝ)
        + (((Ico K (2 * K) ×ˢ Ico K (2 * K)).filter
          (fun p : ℕ × ℕ => ¬ G₂ η (η / q₂) K p.1 p.2)).card : ℝ) := by exact_mod_cast hc
  have hK : (0:ℝ) ≤ (K:ℝ) ^ 2 := by positivity
  have m1' := mul_le_mul_of_nonneg_left m1 (mul_nonneg hC₁ hK)
  have m2' := mul_le_mul_of_nonneg_left m2 (mul_nonneg hC₂ hK)
  have fin : (((Ico K (2 * K) ×ˢ Ico K (2 * K)).filter
        (fun p : ℕ × ℕ => ¬ (G₁ η (η / q₂) K p.1 p.2 ∧ G₂ η (η / q₂) K p.1 p.2))).card : ℝ)
      ≤ (C₁ + C₂) * (K : ℝ) ^ 2 * Hr b η ^ (-(min c₁ c₂)) := by
    nlinarith [hc', e1, e2, m1', m2']
  convert fin


lemma Hr_pos (b η : ℕ) (hb : 2 ≤ b) : 0 < Hr b η := by
  unfold Hr; have : (0:ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  positivity

lemma eta_le (b : ℕ) (hb : 2 ≤ b) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ η : ℕ, (η:ℝ) + 1 ≤ C * Hr b η ^ ε := by
  have hb1 : (1:ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have hlb : 0 < Real.log b := Real.log_pos hb1
  refine ⟨1 / (ε * Real.log b) + 1, by positivity, fun η => ?_⟩
  have hH := Hr_pos b η hb
  have hx : ε * η * Real.log b + 1 ≤ Hr b η ^ ε := by
    have e : Hr b η ^ ε = Real.exp (ε * η * Real.log b) := by
      rw [Real.rpow_def_of_pos hH, Hr, Real.log_pow]; ring_nf
    rw [e]; exact Real.add_one_le_exp _
  have h1 : (1:ℝ) ≤ Hr b η ^ ε := Real.one_le_rpow (Hr_one_le b η hb) hε.le
  have hη : (η:ℝ) ≤ 1 / (ε * Real.log b) * Hr b η ^ ε := by
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
    nlinarith
  nlinarith

lemma pow_lv_le (b η q₂ m : ℕ) (hb : 2 ≤ b) (hq₂ : 1 ≤ q₂) :
    (b:ℝ) ^ ((η / q₂) * m) ≤ Hr b η ^ ((m:ℝ) / q₂) := by
  have hb1 : (1:ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
  have hb0 : (0:ℝ) ≤ b := by linarith
  rw [Hr, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hb0]
  refine Real.rpow_le_rpow_of_exponent_le hb1 ?_
  have h1 : ((η / q₂ : ℕ) : ℝ) ≤ (η:ℝ) / q₂ := Nat.cast_div_le
  have hm : (0:ℝ) ≤ m := Nat.cast_nonneg m
  push_cast
  calc ((η / q₂ : ℕ) : ℝ) * m ≤ (η:ℝ) / q₂ * m := by gcongr
    _ = (η:ℝ) * (m / q₂) := by ring

lemma Nb_le (b η q₂ : ℕ) (hb : 2 ≤ b) (hq₂ : 1 ≤ q₂) :
    (1:ℝ) ≤ (Nb b (η / q₂) : ℝ) ∧ (Nb b (η / q₂) : ℝ) ≤ Hr b η ^ ((100:ℝ) / q₂) := by
  have e : (Nb b (η / q₂) : ℝ) = (b:ℝ) ^ ((η / q₂) * 100) := by
    rw [Nb]; push_cast; rw [← pow_mul]
  rw [e]
  refine ⟨one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ b)), ?_⟩
  have := pow_lv_le b η q₂ 100 hb hq₂
  push_cast at this
  exact this

lemma L_le (b η q₂ : ℕ) (hb : 2 ≤ b) (hq₂ : 1 ≤ q₂) :
    (b:ℝ) ^ (η / q₂) ≤ Hr b η ^ ((1:ℝ) / q₂) := by
  have := pow_lv_le b η q₂ 1 hb hq₂
  simpa using this

/-- number of radix exponents below `K²`. -/
def VB (b K : ℕ) : ℕ := Nat.log b (K ^ 2) + 1

lemma VB_le (b q₁ η K : ℕ) (hb : 2 ≤ b) (hK : K ≤ b ^ (q₁ * (η + 1))) :
    (VB b K : ℝ) ≤ (2 * q₁ + 1) * ((η:ℝ) + 1) := by
  have h1 : K ^ 2 ≤ b ^ (2 * q₁ * (η + 1)) := by
    calc K ^ 2 ≤ (b ^ (q₁ * (η + 1))) ^ 2 := Nat.pow_le_pow_left hK 2
      _ = b ^ (2 * q₁ * (η + 1)) := by rw [← pow_mul]; ring_nf
  have h2 : Nat.log b (K ^ 2) ≤ 2 * q₁ * (η + 1) := by
    calc Nat.log b (K ^ 2) ≤ Nat.log b (b ^ (2 * q₁ * (η + 1))) := Nat.log_mono_right h1
      _ = 2 * q₁ * (η + 1) := Nat.log_pow (by omega) _
  have h3 : (VB b K : ℝ) ≤ 2 * q₁ * ((η:ℝ) + 1) + 1 := by
    rw [VB]; push_cast
    have : ((Nat.log b (K ^ 2) : ℕ) : ℝ) ≤ ((2 * q₁ * (η + 1) : ℕ) : ℝ) := by exact_mod_cast h2
    push_cast at this; linarith
  have : (0:ℝ) ≤ η := Nat.cast_nonneg η
  nlinarith

lemma lt_VB (b K v : ℕ) (hb : 2 ≤ b) (hv : (b:ℝ) ^ v ≤ (K:ℝ) ^ 2) : v < VB b K := by
  have : b ^ v ≤ K ^ 2 := by exact_mod_cast hv
  have := Nat.le_log_of_pow_le (by omega) this
  rw [VB]; omega

/-- shared finishing estimate for all families. -/
lemma fin_helper (b q₁ q₂ : ℕ) (hb : 2 ≤ b) (hq₂ : 1000000 ≤ q₂) (A0 : ℝ) (hA0 : 0 ≤ A0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ η K : ℕ, Hr b η ^ 2 ≤ K → K ≤ b ^ (q₁ * (η + 1)) →
      (VB b K : ℝ) ^ 2 * (2 * (Nb b (η / q₂) : ℝ) + 1) ^ 2
          * (A0 * (Nb b (η / q₂) : ℝ) * K * Hr b η ^ (-(1:ℝ) / 200)) * K
        ≤ C * (K:ℝ) ^ 2 * Hr b η ^ (-(1:ℝ) / 1000) := by
  obtain ⟨Cε, hCε, hε⟩ := eta_le b hb (1 / 4000) (by norm_num)
  refine ⟨A0 * 9 * ((2 * q₁ + 1) * Cε) ^ 2, by positivity, ?_⟩
  intro η K hK1 hK2
  set h := Hr b η with hh
  have hpos : 0 < h := Hr_pos b η hb
  have h1 : 1 ≤ h := Hr_one_le b η hb
  set N := (Nb b (η / q₂) : ℝ) with hN
  obtain ⟨hN1, hN2⟩ := Nb_le b η q₂ hb (by omega)
  rw [← hN] at hN1 hN2
  have hq₂r : (1000000:ℝ) ≤ q₂ := by exact_mod_cast hq₂
  have hN3 : N ≤ h ^ ((1:ℝ) / 10000) := by
    refine hN2.trans (Real.rpow_le_rpow_of_exponent_le h1 ?_)
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hVB : (VB b K : ℝ) ≤ (2 * q₁ + 1) * Cε * h ^ ((1:ℝ) / 4000) := by
    have := VB_le b q₁ η K hb hK2
    have h2 := hε η
    have : (0:ℝ) ≤ 2 * q₁ + 1 := by positivity
    calc (VB b K : ℝ) ≤ (2 * q₁ + 1) * ((η:ℝ) + 1) := VB_le b q₁ η K hb hK2
      _ ≤ (2 * q₁ + 1) * (Cε * h ^ ((1:ℝ) / 4000)) := by gcongr
      _ = _ := by ring
  have hVB0 : (0:ℝ) ≤ VB b K := Nat.cast_nonneg _
  have h2N : 2 * N + 1 ≤ 3 * h ^ ((1:ℝ) / 10000) := by linarith
  have hK0 : (0:ℝ) ≤ K := Nat.cast_nonneg _
  have hp1 : 0 ≤ h ^ (-(1:ℝ) / 200) := by positivity
  -- assemble
  have step : (VB b K : ℝ) ^ 2 * (2 * N + 1) ^ 2 * (A0 * N * K * h ^ (-(1:ℝ) / 200)) * K
      ≤ ((2 * q₁ + 1) * Cε * h ^ ((1:ℝ) / 4000)) ^ 2 * (3 * h ^ ((1:ℝ) / 10000)) ^ 2
          * (A0 * h ^ ((1:ℝ) / 10000) * K * h ^ (-(1:ℝ) / 200)) * K := by
    gcongr
  have e : (h ^ ((1:ℝ) / 4000)) ^ 2 * (h ^ ((1:ℝ) / 10000)) ^ 2 * h ^ ((1:ℝ) / 10000)
      * h ^ (-(1:ℝ) / 200) = h ^ ((1:ℝ) / 4000 * 2 + (1:ℝ) / 10000 * 2 + (1:ℝ) / 10000
        + (-(1:ℝ) / 200)) := by
    rw [Real.rpow_add hpos, Real.rpow_add hpos, Real.rpow_add hpos, Real.rpow_mul hpos.le,
      Real.rpow_mul hpos.le]
    norm_num
  have hexp : h ^ ((1:ℝ) / 4000 * 2 + (1:ℝ) / 10000 * 2 + (1:ℝ) / 10000 + (-(1:ℝ) / 200))
      ≤ h ^ (-(1:ℝ) / 1000) := Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
  have hc : 0 ≤ A0 * 9 * ((2 * q₁ + 1) * Cε) ^ 2 * (K:ℝ) ^ 2 := by positivity
  calc _ ≤ _ := step
    _ = A0 * 9 * ((2 * q₁ + 1) * Cε) ^ 2 * (K:ℝ) ^ 2 *
        ((h ^ ((1:ℝ) / 4000)) ^ 2 * (h ^ ((1:ℝ) / 10000)) ^ 2 * h ^ ((1:ℝ) / 10000)
          * h ^ (-(1:ℝ) / 200)) := by ring
    _ = A0 * 9 * ((2 * q₁ + 1) * Cε) ^ 2 * (K:ℝ) ^ 2 *
        h ^ ((1:ℝ) / 4000 * 2 + (1:ℝ) / 10000 * 2 + (1:ℝ) / 10000 + (-(1:ℝ) / 200)) := by
          rw [e]
    _ ≤ A0 * 9 * ((2 * q₁ + 1) * Cε) ^ 2 * (K:ℝ) ^ 2 * h ^ (-(1:ℝ) / 1000) := by gcongr
    _ = _ := by ring


lemma per_test (z : ℤ) (d : ℕ) (hd : 1 ≤ d) (hz : z ≠ 0) (β δ : ℝ) (hδ : 0 ≤ δ) (K : ℕ)
    (Z Dlo Dhi : ℝ) (hZ : |(z:ℝ)| ≤ Z) (hDlo : 0 < Dlo) (hlo : Dlo ≤ d) (hhi : (d:ℝ) ≤ Dhi) :
    (((Ico K (2 * K)).filter (fun k : ℕ => dist1 ((z : ℝ) * k / d + β) < δ)).card : ℝ)
      ≤ 2 * δ * K + K * Z / Dlo + 2 * δ * Dhi + 1 := by
  refine (test_count z d hd hz β δ hδ K).trans ?_
  have hK0 : (0:ℝ) ≤ K := Nat.cast_nonneg _
  have hd0 : (0:ℝ) < d := lt_of_lt_of_le hDlo hlo
  have h1 : (K:ℝ) * |(z:ℝ)| / d ≤ K * Z / Dlo := by
    rw [div_le_div_iff₀ hd0 hDlo]
    have := abs_nonneg (z:ℝ)
    have : (K:ℝ) * |(z:ℝ)| * Dlo ≤ K * Z * Dlo := by gcongr
    have : (K:ℝ) * Z * Dlo ≤ K * Z * d := by
      have hZ0 : 0 ≤ Z := le_trans (abs_nonneg _) hZ
      gcongr
    linarith
  have h2 : 2 * δ * (d:ℝ) ≤ 2 * δ * Dhi := by gcongr
  linarith

/-- `1 ≤ K H^{-1/200}` and the comparison `H^{-x} ≤ H^{-1/200}` for `x ≥ 1/200`. -/
lemma one_le_K_rpow (b η K : ℕ) (hb : 2 ≤ b) (hK : Hr b η ^ 2 ≤ K) :
    1 ≤ (K:ℝ) * Hr b η ^ (-(1:ℝ) / 200) := by
  have hpos := Hr_pos b η hb
  have h1 := Hr_one_le b η hb
  have e1 : Hr b η ^ ((1:ℝ) / 200) ≤ Hr b η ^ (2:ℝ) :=
    Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
  rw [Real.rpow_two] at e1
  have e2 : Hr b η ^ ((1:ℝ) / 200) * Hr b η ^ (-(1:ℝ) / 200) = 1 := by
    rw [← Real.rpow_add hpos]; norm_num
  have : 0 ≤ Hr b η ^ (-(1:ℝ) / 200) := by positivity
  nlinarith

lemma rpow_le_200 (b η : ℕ) (hb : 2 ≤ b) (x : ℝ) (hx : (1:ℝ) / 200 ≤ x) :
    Hr b η ^ (-x) ≤ Hr b η ^ (-(1:ℝ) / 200) :=
  Real.rpow_le_rpow_of_exponent_le (Hr_one_le b η hb) (by linarith)

lemma Hr_rpow_small_le (b η K : ℕ) (hb : 2 ≤ b) (hK : Hr b η ^ 2 ≤ K) (x : ℝ) (hx : x ≤ 1) :
    Hr b η ^ x ≤ K := by
  have h1 := Hr_one_le b η hb
  have : Hr b η ^ x ≤ Hr b η ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le h1 hx
  rw [Real.rpow_one] at this
  nlinarith

/-- per-`k` count of the T1 failures. -/
lemma kbad_T1 (b a η q₂ K : ℕ) (hb : 2 ≤ b) (ha : 1 ≤ a) (hq₂ : 1 ≤ q₂) (hK : Hr b η ^ 2 ≤ K) :
    (((Ico K (2 * K)).filter (fun k => ¬ T1 b a η (η / q₂) K k)).card : ℝ)
      ≤ (VB b K : ℝ) * (2 * (Nb b (η / q₂) : ℝ) + 1)
        * ((5 + a) * (Nb b (η / q₂) : ℝ) * K * Hr b η ^ (-(1:ℝ) / 200)) := by
  set Nz := Nb b (η / q₂) with hNz
  set h := Hr b η with hh
  have hpos : 0 < h := Hr_pos b η hb
  have h1 : 1 ≤ h := Hr_one_le b η hb
  obtain ⟨hN1, -⟩ := Nb_le b η q₂ hb hq₂
  rw [← hNz] at hN1
  have hNz0 : 0 ≤ Nz := by exact_mod_cast (by linarith : (0:ℝ) ≤ (Nz:ℝ))
  have hb0 : (0:ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  set Θ : Finset (ℕ × ℤ) := range (VB b K) ×ˢ Icc (-Nz) Nz with hΘ
  have hΘc : (Θ.card : ℝ) = (VB b K : ℝ) * (2 * (Nz : ℝ) + 1) := by
    rw [hΘ, card_product, card_range, Int.card_Icc]
    have : (Nz + 1 - -Nz).toNat = 2 * Nz.toNat + 1 := by omega
    rw [this]; push_cast
    have e : ((Nz.toNat : ℕ) : ℝ) = (Nz : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hNz0]
    rw [e]
  set δ : ℝ := h ^ (-(15:ℝ) / 100) with hδ
  have hδ0 : 0 ≤ δ := by positivity
  set B : ℝ := (5 + a) * (Nz : ℝ) * K * h ^ (-(1:ℝ) / 200) with hB
  have hB0 : 0 ≤ B := by positivity
  have key := card_bad_union (Ico K (2 * K)) Θ (fun k => T1 b a η (η / q₂) K k)
    (fun θ k => VR b η K θ.1 ∧ θ.2 ≠ 0 ∧ |θ.2| ≤ Nz ∧
      dist1 ((θ.2:ℝ) * a * k / (b:ℝ) ^ θ.1) < δ) B ?_ ?_
  · rw [hΘc] at key; exact key
  · intro k _ hk
    simp only [T1, not_forall, not_le] at hk
    obtain ⟨v, hv, n, hn, hnN, hd⟩ := hk
    refine ⟨(v, n), ?_, hv, hn, hnN, hd⟩
    rw [hΘ, mem_product, mem_range, mem_Icc]
    refine ⟨lt_VB b K v hb ?_, by rw [abs_le] at hnN; exact hnN⟩
    have e1 : h ^ ((1:ℝ) / 100) ≤ K := Hr_rpow_small_le b η K hb hK _ (by norm_num)
    have hK0 : (0:ℝ) ≤ K := by linarith [Real.rpow_nonneg hpos.le ((1:ℝ)/100)]
    calc (b:ℝ) ^ v ≤ K * h ^ ((1:ℝ) / 100) := hv.2
      _ ≤ K * K := by gcongr
      _ = (K:ℝ) ^ 2 := by ring
  · intro θ _ S hSI hSbad
    by_cases hc : VR b η K θ.1 ∧ θ.2 ≠ 0 ∧ |θ.2| ≤ Nz
    · obtain ⟨hv, hn, hnN⟩ := hc
      have hsub : S ⊆ (Ico K (2 * K)).filter (fun k : ℕ =>
            dist1 (((θ.2 * a : ℤ) : ℝ) * k / ((b ^ θ.1 : ℕ) : ℝ) + 0) < δ) := by
        intro k hk
        rw [mem_filter]
        refine ⟨hSI hk, ?_⟩
        have := (hSbad k hk).2.2.2
        push_cast; rw [add_zero]; exact this
      refine le_trans (Nat.cast_le.mpr (card_le_card hsub)) ?_
      have hd1 : 1 ≤ b ^ θ.1 := Nat.one_le_pow _ _ (by omega)
      have hz : θ.2 * (a:ℤ) ≠ 0 := mul_ne_zero hn (by exact_mod_cast (by omega : a ≠ 0))
      have hNr : (|θ.2| : ℝ) ≤ Nz := by exact_mod_cast hnN
      have hZ : |(((θ.2 * a : ℤ)) : ℝ)| ≤ (Nz : ℝ) * a := by
        push_cast; rw [abs_mul, Nat.abs_cast]; gcongr
      have hlo : h ^ ((1:ℝ) / 100) ≤ ((b ^ θ.1 : ℕ) : ℝ) := by push_cast; exact hv.1
      have hhi : ((b ^ θ.1 : ℕ) : ℝ) ≤ K * h ^ ((1:ℝ) / 100) := by push_cast; exact hv.2
      refine (per_test _ _ hd1 hz 0 δ hδ0 K _ _ _ hZ (by positivity) hlo hhi).trans ?_
      -- numerics
      have hK0 : (0:ℝ) ≤ K := Nat.cast_nonneg _
      have hK1 := one_le_K_rpow b η K hb hK
      rw [← hh] at hK1
      set g := h ^ (-(1:ℝ) / 200) with hg
      have t1 : δ ≤ g := Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
      have e2 : (K:ℝ) * ((Nz:ℝ) * a) / h ^ ((1:ℝ) / 100)
          = (K:ℝ) * ((Nz:ℝ) * a) * h ^ (-((1:ℝ) / 100)) := by
        rw [Real.rpow_neg hpos.le, div_eq_mul_inv]
      have t2 : h ^ (-((1:ℝ) / 100)) ≤ g := Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
      have e3 : δ * (K * h ^ ((1:ℝ) / 100)) = K * h ^ (-(15:ℝ) / 100 + (1:ℝ) / 100) := by
        rw [Real.rpow_add hpos, hδ]; ring
      have t3 : h ^ (-(15:ℝ) / 100 + (1:ℝ) / 100) ≤ g :=
        Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
      have hNa : (1:ℝ) ≤ (Nz:ℝ) * a := by
        have : (1:ℝ) ≤ a := by exact_mod_cast ha
        nlinarith
      have hg0 : 0 ≤ g := by positivity
      have ha0 : (0:ℝ) ≤ a := Nat.cast_nonneg _
      have hKg : 0 ≤ (K:ℝ) * g := mul_nonneg hK0 hg0
      have hNK : (K:ℝ) * g ≤ (Nz:ℝ) * K * g := by nlinarith
      rw [e2]
      have q1 : δ * K ≤ (K:ℝ) * g := by nlinarith
      have q2 : (K:ℝ) * ((Nz:ℝ) * a) * h ^ (-((1:ℝ) / 100)) ≤ (K:ℝ) * ((Nz:ℝ) * a) * g := by
        have : 0 ≤ (K:ℝ) * ((Nz:ℝ) * a) := by positivity
        exact mul_le_mul_of_nonneg_left t2 this
      have q3 : δ * (K * h ^ ((1:ℝ) / 100)) ≤ (K:ℝ) * g := by
        rw [e3]; exact mul_le_mul_of_nonneg_left t3 hK0
      have q4 : (1:ℝ) ≤ (K:ℝ) * g := by rw [hg]; exact hK1
      rw [hB]
      have : 2 * δ * K + K * ((Nz:ℝ) * a) * g + 2 * δ * (K * h ^ ((1:ℝ) / 100)) + 1
          ≤ 2 * ((K:ℝ) * g) + K * ((Nz:ℝ) * a) * g + 2 * ((K:ℝ) * g) + (K:ℝ) * g := by linarith
      have h5 : 5 * ((K:ℝ) * g) ≤ 5 * ((Nz:ℝ) * K * g) := by linarith
      nlinarith
    · have : S = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        intro k hk
        have hk' := hSbad k hk
        exact hc ⟨hk'.1, hk'.2.1, hk'.2.2.1⟩
      rw [this, card_empty, Nat.cast_zero]; exact hB0


lemma dense_of_kbad (b q₁ q₂ : ℕ) (hb : 2 ≤ b) (hq₂ : 1000000 ≤ q₂) (A0 : ℝ) (hA0 : 0 ≤ A0)
    (Q : ℕ → ℕ → ℕ → ℕ → Prop)
    (hk : ∀ η K : ℕ, Hr b η ^ 2 ≤ K →
      (((Ico K (2 * K)).filter (fun k => ¬ Q η (η / q₂) K k)).card : ℝ)
        ≤ (VB b K : ℝ) * (2 * (Nb b (η / q₂) : ℝ) + 1)
          * (A0 * (Nb b (η / q₂) : ℝ) * K * Hr b η ^ (-(1:ℝ) / 200))) :
    Dense b q₁ q₂ (fun η lv K k₁ _ => Q η lv K k₁) ∧
      Dense b q₁ q₂ (fun η lv K _ k₂ => Q η lv K k₂) := by
  obtain ⟨C, hC, hfin⟩ := fin_helper b q₁ q₂ hb hq₂ A0 hA0
  have main : ∀ η K : ℕ, Hr b η ^ 2 ≤ K → K ≤ b ^ (q₁ * (η + 1)) →
      (((Ico K (2 * K)).filter (fun k => ¬ Q η (η / q₂) K k)).card : ℝ) * K
        ≤ C * (K:ℝ) ^ 2 * Hr b η ^ (-(1:ℝ) / 1000) := by
    intro η K hK1 hK2
    have h1 := hk η K hK1
    have h2 := hfin η K hK1 hK2
    obtain ⟨hN1, -⟩ := Nb_le b η q₂ hb (by omega)
    have hVB1 : (1:ℝ) ≤ VB b K := by
      have : 1 ≤ VB b K := by rw [VB]; omega
      exact_mod_cast this
    have h2N : (1:ℝ) ≤ 2 * (Nb b (η / q₂) : ℝ) + 1 := by linarith
    have hK0 : (0:ℝ) ≤ K := Nat.cast_nonneg _
    have hT0 : 0 ≤ A0 * (Nb b (η / q₂) : ℝ) * K * Hr b η ^ (-(1:ℝ) / 200) := by
      have := Hr_pos b η hb; positivity
    have hsq : (VB b K : ℝ) * (2 * (Nb b (η / q₂) : ℝ) + 1)
        ≤ (VB b K : ℝ) ^ 2 * (2 * (Nb b (η / q₂) : ℝ) + 1) ^ 2 := by
      have hxy := one_le_mul_of_one_le_of_one_le hVB1 h2N
      calc (VB b K : ℝ) * (2 * (Nb b (η / q₂) : ℝ) + 1)
          ≤ ((VB b K : ℝ) * (2 * (Nb b (η / q₂) : ℝ) + 1)) ^ 2 := by nlinarith
        _ = _ := by ring
    calc (((Ico K (2 * K)).filter (fun k => ¬ Q η (η / q₂) K k)).card : ℝ) * K
        ≤ (VB b K : ℝ) * (2 * (Nb b (η / q₂) : ℝ) + 1)
          * (A0 * (Nb b (η / q₂) : ℝ) * K * Hr b η ^ (-(1:ℝ) / 200)) * K := by gcongr
      _ ≤ (VB b K : ℝ) ^ 2 * (2 * (Nb b (η / q₂) : ℝ) + 1) ^ 2
          * (A0 * (Nb b (η / q₂) : ℝ) * K * Hr b η ^ (-(1:ℝ) / 200)) * K := by gcongr
      _ ≤ _ := h2
  refine ⟨⟨1 / 1000, by norm_num, C, hC, fun η K hK1 hK2 => ?_⟩,
    ⟨1 / 1000, by norm_num, C, hC, fun η K hK1 hK2 => ?_⟩⟩
  · have e := card_pairs_fst K (fun k => Q η (η / q₂) K k)
    have m := main η K hK1 hK2
    have : -(1:ℝ) / 1000 = -(1 / 1000) := by ring
    rw [this] at m
    convert (le_of_eq e).trans m using 1
  · have e := card_pairs_snd K (fun k => Q η (η / q₂) K k)
    have m := main η K hK1 hK2
    have : -(1:ℝ) / 1000 = -(1 / 1000) := by ring
    rw [this] at m
    convert (le_of_eq e).trans m using 1


/-- generic per-`k` count for a family of rational tests. -/
lemma kbad_gen {ι : Type*} (K : ℕ) (Θ : Finset ι) (Q : ℕ → Prop) (Cond : ι → Prop)
    (z : ι → ℤ) (d : ι → ℕ) (β : ι → ℝ) (δ T : ℝ) (hδ : 0 ≤ δ) (hT : 0 ≤ T)
    (hcov : ∀ k ∈ Ico K (2 * K), ¬ Q k → ∃ θ ∈ Θ, Cond θ ∧ dist1 ((z θ : ℝ) * k / d θ + β θ) < δ)
    (hnum : ∀ θ ∈ Θ, Cond θ → z θ ≠ 0 ∧ 1 ≤ d θ ∧
      2 * δ * K + K * |(z θ : ℝ)| / d θ + 2 * δ * d θ + 1 ≤ T) :
    (((Ico K (2 * K)).filter (fun k => ¬ Q k)).card : ℝ) ≤ Θ.card * T := by
  refine card_bad_union (Ico K (2 * K)) Θ Q
    (fun θ k => Cond θ ∧ dist1 ((z θ : ℝ) * k / d θ + β θ) < δ) T hcov ?_
  intro θ hθ S hSI hSbad
  by_cases hc : Cond θ
  · obtain ⟨hz, hd, hb⟩ := hnum θ hθ hc
    have hsub : S ⊆ (Ico K (2 * K)).filter (fun k : ℕ => dist1 ((z θ : ℝ) * k / d θ + β θ) < δ) := by
      intro k hk; rw [mem_filter]; exact ⟨hSI hk, (hSbad k hk).2⟩
    exact (Nat.cast_le.mpr (card_le_card hsub)).trans
      ((test_count (z θ) (d θ) hd hz (β θ) δ hδ K).trans hb)
  · have : S = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro k hk; exact hc (hSbad k hk).1
    rw [this, card_empty, Nat.cast_zero]; exact hT

lemma lin_to_sq (x y t : ℝ) (hx : 1 ≤ x) (hy : 1 ≤ y) (ht : 0 ≤ t) :
    x * y * t ≤ x ^ 2 * y ^ 2 * t := by
  have hxy := one_le_mul_of_one_le_of_one_le hx hy
  have : x * y ≤ x ^ 2 * y ^ 2 := by nlinarith
  exact mul_le_mul_of_nonneg_right this ht

/-- pair version: count in `k₁` at each fixed `k₂`. -/
lemma dense_of_kbad2 (b q₁ q₂ : ℕ) (hb : 2 ≤ b) (hq₂ : 1000000 ≤ q₂) (A0 : ℝ) (hA0 : 0 ≤ A0)
    (Q : ℕ → ℕ → ℕ → ℕ → ℕ → Prop)
    (hk : ∀ η K : ℕ, Hr b η ^ 2 ≤ K → ∀ k₂ ∈ Ico K (2 * K),
      (((Ico K (2 * K)).filter (fun k => ¬ Q η (η / q₂) K k k₂)).card : ℝ)
        ≤ (VB b K : ℝ) ^ 2 * (2 * (Nb b (η / q₂) : ℝ) + 1) ^ 2
          * (A0 * (Nb b (η / q₂) : ℝ) * K * Hr b η ^ (-(1:ℝ) / 200))) :
    Dense b q₁ q₂ Q := by
  obtain ⟨C, hC, hfin⟩ := fin_helper b q₁ q₂ hb hq₂ A0 hA0
  refine ⟨1 / 1000, by norm_num, C, hC, fun η K hK1 hK2 => ?_⟩
  set I := Ico K (2 * K)
  set T := (VB b K : ℝ) ^ 2 * (2 * (Nb b (η / q₂) : ℝ) + 1) ^ 2
          * (A0 * (Nb b (η / q₂) : ℝ) * K * Hr b η ^ (-(1:ℝ) / 200)) with hT
  have hsplit : (I ×ˢ I).filter (fun p : ℕ × ℕ => ¬ Q η (η / q₂) K p.1 p.2)
      ⊆ I.biUnion (fun k₂ => ((I.filter (fun k => ¬ Q η (η / q₂) K k k₂)).image (fun k => (k, k₂)))) := by
    intro p hp
    rw [mem_filter, mem_product] at hp
    rw [mem_biUnion]
    refine ⟨p.2, hp.1.2, ?_⟩
    rw [mem_image]
    exact ⟨p.1, by rw [mem_filter]; exact ⟨hp.1.1, hp.2⟩, rfl⟩
  have h1 := (card_le_card hsplit).trans card_biUnion_le
  have h2 : ∀ k₂ ∈ I, ((((I.filter (fun k => ¬ Q η (η / q₂) K k k₂)).image (fun k => (k, k₂))).card : ℕ) : ℝ) ≤ T := by
    intro k₂ hk₂
    exact (Nat.cast_le.mpr card_image_le).trans (hk η K hK1 k₂ hk₂)
  have h3 : ((((I ×ˢ I).filter (fun p : ℕ × ℕ => ¬ Q η (η / q₂) K p.1 p.2)).card : ℕ) : ℝ)
      ≤ (I.card : ℝ) * T := by
    refine (Nat.cast_le.mpr h1).trans ?_
    push_cast
    refine (sum_le_sum h2).trans ?_
    rw [sum_const, nsmul_eq_mul]
  have hI : (I.card : ℝ) = K := by
    simp only [I, Nat.card_Ico]
    have : 2 * K - K = K := by omega
    rw [this]
  rw [hI] at h3
  have h4 := hfin η K hK1 hK2
  have : -(1:ℝ) / 1000 = -(1 / 1000) := by ring
  rw [this] at h4
  have h5 : (K:ℝ) * T = T * K := by ring
  rw [h5] at h3
  exact h3.trans h4


lemma num_bound (b η K : ℕ) (hb : 2 ≤ b) (hK : Hr b η ^ 2 ≤ K) (N : ℝ) (hN : 1 ≤ N)
    (δ D Z A1 : ℝ) (hδ0 : 0 ≤ δ) (hδ : δ ≤ Hr b η ^ (-(1:ℝ) / 200))
    (hδd : δ * D ≤ Hr b η ^ (-(1:ℝ) / 200) * K)
    (hZ : K * Z / D ≤ A1 * N * K * Hr b η ^ (-(1:ℝ) / 200)) :
    2 * δ * K + K * Z / D + 2 * δ * D + 1 ≤ (5 + A1) * N * K * Hr b η ^ (-(1:ℝ) / 200) := by
  have hK1 := one_le_K_rpow b η K hb hK
  have hK0 : (0:ℝ) ≤ K := Nat.cast_nonneg _
  set g := Hr b η ^ (-(1:ℝ) / 200)
  have hg0 : 0 ≤ g := by have := Hr_pos b η hb; positivity
  have hKg : 0 ≤ (K:ℝ) * g := mul_nonneg hK0 hg0
  have q1 : δ * K ≤ g * K := mul_le_mul_of_nonneg_right hδ hK0
  have hNKg : (K:ℝ) * g ≤ N * K * g := by nlinarith
  have : 2 * δ * K + K * Z / D + 2 * δ * D + 1 ≤ 5 * ((K:ℝ) * g) + A1 * N * K * g := by
    nlinarith
  nlinarith

lemma div_le_rpow (b η : ℕ) (hb : 2 ≤ b) (K Z D e : ℝ) (hKZ : 0 ≤ K * Z)
    (hD : Hr b η ^ e ≤ D) : K * Z / D ≤ K * Z * Hr b η ^ (-e) := by
  have hpos := Hr_pos b η hb
  have he : 0 < Hr b η ^ e := Real.rpow_pos_of_pos hpos e
  rw [Real.rpow_neg hpos.le, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left hKZ he hD

lemma L_small (b η q₂ K : ℕ) (hb : 2 ≤ b) (hq₂ : 1000000 ≤ q₂) (hK : Hr b η ^ 2 ≤ K) :
    (b:ℝ) ^ (η / q₂) ≤ Hr b η ^ ((1:ℝ) / 1000000) ∧
      (b:ℝ) ^ (η / q₂) * Hr b η ^ ((5:ℝ) / 100) ≤ K := by
  have h1 := Hr_one_le b η hb
  have hpos := Hr_pos b η hb
  have hq : (1000000:ℝ) ≤ q₂ := by exact_mod_cast hq₂
  have a1 : (b:ℝ) ^ (η / q₂) ≤ Hr b η ^ ((1:ℝ) / 1000000) := by
    refine (L_le b η q₂ hb (by omega)).trans (Real.rpow_le_rpow_of_exponent_le h1 ?_)
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  refine ⟨a1, ?_⟩
  have : Hr b η ^ ((1:ℝ) / 1000000) * Hr b η ^ ((5:ℝ) / 100) ≤ Hr b η ^ (2:ℝ) := by
    rw [← Real.rpow_add hpos]; exact Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
  rw [Real.rpow_two] at this
  have h05 : 0 ≤ Hr b η ^ ((5:ℝ) / 100) := by positivity
  calc (b:ℝ) ^ (η / q₂) * Hr b η ^ ((5:ℝ) / 100)
      ≤ Hr b η ^ ((1:ℝ) / 1000000) * Hr b η ^ ((5:ℝ) / 100) := by gcongr
    _ ≤ _ := this.trans hK

lemma K_le_sq (b η K : ℕ) (hb : 2 ≤ b) (hK : Hr b η ^ 2 ≤ K) : (K:ℝ) ≤ (K:ℝ) ^ 2 := by
  have h1 := Hr_one_le b η hb
  have : (1:ℝ) ≤ K := by nlinarith
  nlinarith

lemma card_Θ1 (V : ℕ) (Nz : ℤ) (hN : 0 ≤ Nz) :
    ((range V ×ˢ Icc (-Nz) Nz).card : ℝ) = V * (2 * (Nz:ℝ) + 1) := by
  rw [card_product, card_range, Int.card_Icc]
  have : (Nz + 1 - -Nz).toNat = 2 * Nz.toNat + 1 := by omega
  rw [this]; push_cast
  have e : ((Nz.toNat : ℕ) : ℝ) = (Nz : ℝ) := by rw [← Int.cast_natCast, Int.toNat_of_nonneg hN]
  rw [e]

lemma Nz_nonneg (b lv : ℕ) : 0 ≤ Nb b lv := by unfold Nb; positivity

/-- per-`k` count of the T5 failures. -/
lemma kbad_T5 (b a η q₂ K : ℕ) (hb : 2 ≤ b) (ha : 1 ≤ a) (hq₂ : 1000000 ≤ q₂)
    (hK : Hr b η ^ 2 ≤ K) :
    (((Ico K (2 * K)).filter (fun k => ¬ T5 b a η (η / q₂) k)).card : ℝ)
      ≤ (VB b K : ℝ) ^ 2 * (2 * (Nb b (η / q₂) : ℝ) + 1) ^ 2
        * ((5 + a) * (Nb b (η / q₂) : ℝ) * K * Hr b η ^ (-(1:ℝ) / 200)) := by
  set Nz := Nb b (η / q₂) with hNz
  have hNz0 : 0 ≤ Nz := Nz_nonneg _ _
  obtain ⟨hN1, -⟩ := Nb_le b η q₂ hb (by omega)
  rw [← hNz] at hN1
  obtain ⟨hL1, hL2⟩ := L_small b η q₂ K hb hq₂ hK
  have hpos := Hr_pos b η hb
  have hK0 : (0:ℝ) ≤ K := Nat.cast_nonneg _
  have hT0 : 0 ≤ (5 + (a:ℝ)) * (Nz : ℝ) * K * Hr b η ^ (-(1:ℝ) / 200) := by positivity
  have key := kbad_gen K (range (VB b K) ×ˢ Icc (-Nz) Nz) (fun k => T5 b a η (η / q₂) k)
    (fun θ => UR b η (η / q₂) θ.1 ∧ θ.2 ≠ 0 ∧ |θ.2| ≤ Nz)
    (fun θ => θ.2 * a) (fun θ => b ^ θ.1) (fun _ => 0) (Hr b η ^ (-(5:ℝ) / 1000))
    ((5 + (a:ℝ)) * (Nz : ℝ) * K * Hr b η ^ (-(1:ℝ) / 200)) (by positivity) hT0 ?_ ?_
  · rw [card_Θ1 _ _ hNz0] at key
    refine key.trans ?_
    have hVB1 : (1:ℝ) ≤ VB b K := by
      have : 1 ≤ VB b K := by rw [VB]; omega
      exact_mod_cast this
    exact lin_to_sq _ _ _ hVB1 (by linarith) hT0
  · intro k _ hk
    simp only [T5, not_forall, not_le] at hk
    obtain ⟨w, hw, m, hm, hmN, hd⟩ := hk
    refine ⟨(w, m), ?_, ⟨hw, hm, hmN⟩, ?_⟩
    · rw [mem_product, mem_range, mem_Icc]
      refine ⟨lt_VB b K w hb ?_, by rw [abs_le] at hmN; exact hmN⟩
      exact (le_of_lt hw.2).trans (hL2.trans (K_le_sq b η K hb hK))
    · convert hd using 2; push_cast; ring
  · intro θ _ hc
    obtain ⟨hw, hm, hmN⟩ := hc
    refine ⟨mul_ne_zero hm (by exact_mod_cast (by omega : a ≠ 0)),
      Nat.one_le_pow _ _ (by omega), ?_⟩
    have hd0 : (0:ℝ) < ((b ^ θ.1 : ℕ) : ℝ) := by positivity
    refine num_bound b η K hb hK _ hN1 _ _ _ a (by positivity)
      (Real.rpow_le_rpow_of_exponent_le (Hr_one_le b η hb) (by norm_num)) ?_ ?_
    · have e1 : Hr b η ^ (-(5:ℝ) / 1000) = Hr b η ^ (-(1:ℝ) / 200) := by norm_num
      rw [e1]
      have : ((b ^ θ.1 : ℕ) : ℝ) ≤ K := by push_cast; exact (le_of_lt hw.2).trans hL2
      exact mul_le_mul_of_nonneg_left this (by positivity)
    · have hZ : |((θ.2 * a : ℤ) : ℝ)| ≤ (Nz:ℝ) * a := by
        push_cast; rw [abs_mul, Nat.abs_cast]
        have : (|θ.2| : ℝ) ≤ Nz := by exact_mod_cast hmN
        gcongr
      have hlo : Hr b η ^ ((5:ℝ) / 100) ≤ ((b ^ θ.1 : ℕ) : ℝ) := by push_cast; exact hw.1
      have s1 := div_le_rpow b η hb K |((θ.2 * a : ℤ) : ℝ)| _ ((5:ℝ) / 100) (by positivity) hlo
      refine s1.trans ?_
      have s2 : Hr b η ^ (-((5:ℝ) / 100)) ≤ Hr b η ^ (-(1:ℝ) / 200) :=
        Real.rpow_le_rpow_of_exponent_le (Hr_one_le b η hb) (by norm_num)
      have : (K:ℝ) * |((θ.2 * a : ℤ) : ℝ)| ≤ K * ((Nz:ℝ) * a) := by gcongr
      calc (K:ℝ) * |((θ.2 * a : ℤ) : ℝ)| * Hr b η ^ (-((5:ℝ) / 100))
          ≤ K * ((Nz:ℝ) * a) * Hr b η ^ (-(1:ℝ) / 200) := by gcongr
        _ = (a:ℝ) * Nz * K * Hr b η ^ (-(1:ℝ) / 200) := by ring


lemma card_Θ2 (V : ℕ) (Nz : ℤ) (hN : 0 ≤ Nz) :
    (((range V ×ˢ range V) ×ˢ Icc (-Nz) Nz).card : ℝ) = (V:ℝ) ^ 2 * (2 * (Nz:ℝ) + 1) := by
  rw [card_product, card_product, card_range, Int.card_Icc]
  have : (Nz + 1 - -Nz).toNat = 2 * Nz.toNat + 1 := by omega
  rw [this]; push_cast
  have e : ((Nz.toNat : ℕ) : ℝ) = (Nz : ℝ) := by rw [← Int.cast_natCast, Int.toNat_of_nonneg hN]
  rw [e]; ring

lemma sq_to_sq (x y t : ℝ) (hx : 0 ≤ x) (hy : 1 ≤ y) (ht : 0 ≤ t) :
    x ^ 2 * y * t ≤ x ^ 2 * y ^ 2 * t := by
  have : y ≤ y ^ 2 := by nlinarith
  have h2 : 0 ≤ x ^ 2 := by positivity
  have := mul_le_mul_of_nonneg_left this h2
  exact mul_le_mul_of_nonneg_right this ht

lemma three_rpow (b η : ℕ) (hb : 2 ≤ b) (L : ℝ) (hL0 : 0 ≤ L)
    (hL : L ≤ Hr b η ^ ((1:ℝ) / 1000000)) (e₁ e₂ : ℝ) (he : 1 / 1000000 + e₁ + e₂ ≤ -(1:ℝ) / 200) :
    L * Hr b η ^ e₁ * Hr b η ^ e₂ ≤ Hr b η ^ (-(1:ℝ) / 200) := by
  have hpos := Hr_pos b η hb
  have h1 := Hr_one_le b η hb
  calc L * Hr b η ^ e₁ * Hr b η ^ e₂ ≤ Hr b η ^ ((1:ℝ) / 1000000) * Hr b η ^ e₁ * Hr b η ^ e₂ := by
        gcongr
    _ = Hr b η ^ ((1:ℝ) / 1000000 + e₁ + e₂) := by rw [Real.rpow_add hpos, Real.rpow_add hpos]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le h1 he

/-- per-`k` count of the T2 failures. -/
lemma kbad_T2 (b a η q₂ K : ℕ) (hb : 2 ≤ b) (ha : 1 ≤ a) (hq₂ : 1000000 ≤ q₂)
    (hK : Hr b η ^ 2 ≤ K) :
    (((Ico K (2 * K)).filter (fun k => ¬ T2 b a η (η / q₂) k)).card : ℝ)
      ≤ (VB b K : ℝ) ^ 2 * (2 * (Nb b (η / q₂) : ℝ) + 1) ^ 2
        * ((5 + a) * (Nb b (η / q₂) : ℝ) * K * Hr b η ^ (-(1:ℝ) / 200)) := by
  set Nz := Nb b (η / q₂) with hNz
  have hNz0 : 0 ≤ Nz := Nz_nonneg _ _
  obtain ⟨hN1, -⟩ := Nb_le b η q₂ hb (by omega)
  rw [← hNz] at hN1
  obtain ⟨hL1, hL2⟩ := L_small b η q₂ K hb hq₂ hK
  have hpos := Hr_pos b η hb
  have h1 := Hr_one_le b η hb
  have hK0 : (0:ℝ) ≤ K := Nat.cast_nonneg _
  have hLp : (0:ℝ) ≤ (b:ℝ) ^ (η / q₂) := by positivity
  have hLh : (b:ℝ) ^ (η / q₂) * Hr b η ^ ((1:ℝ) / 100) ≤ K := by
    have : Hr b η ^ ((1:ℝ) / 100) ≤ Hr b η ^ ((5:ℝ) / 100) :=
      Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
    exact (mul_le_mul_of_nonneg_left this hLp).trans hL2
  have hT0 : 0 ≤ (5 + (a:ℝ)) * (Nz : ℝ) * K * Hr b η ^ (-(1:ℝ) / 200) := by positivity
  have key := kbad_gen K ((range (VB b K) ×ˢ range (VB b K)) ×ˢ Icc (-Nz) Nz)
    (fun k => T2 b a η (η / q₂) k)
    (fun θ => UR b η (η / q₂) θ.1.1 ∧ V0R b η (η / q₂) θ.1.2 ∧ θ.2 ≠ 0 ∧ |θ.2| ≤ Nz)
    (fun θ => θ.2 * b ^ θ.1.2 * a) (fun θ => b ^ θ.1.1) (fun _ => 0) (Hr b η ^ (-(15:ℝ) / 100))
    ((5 + (a:ℝ)) * (Nz : ℝ) * K * Hr b η ^ (-(1:ℝ) / 200)) (by positivity) hT0 ?_ ?_
  · rw [card_Θ2 _ _ hNz0] at key
    exact key.trans (sq_to_sq _ _ _ (by positivity) (by linarith) hT0)
  · intro k _ hk
    simp only [T2, not_forall, not_le] at hk
    obtain ⟨w, v₀, hw, hv₀, l, hl, hlN, hd⟩ := hk
    refine ⟨((w, v₀), l), ?_, ⟨hw, hv₀, hl, hlN⟩, ?_⟩
    · rw [mem_product, mem_product, mem_range, mem_range, mem_Icc]
      refine ⟨⟨lt_VB b K w hb ?_, lt_VB b K v₀ hb ?_⟩, by rw [abs_le] at hlN; exact hlN⟩
      · exact (le_of_lt hw.2).trans (hL2.trans (K_le_sq b η K hb hK))
      · exact (le_of_lt hv₀.2).trans (hLh.trans (K_le_sq b η K hb hK))
    · convert hd using 2; push_cast; ring
  · intro θ _ hc
    obtain ⟨hw, hv₀, hl, hlN⟩ := hc
    refine ⟨mul_ne_zero (mul_ne_zero hl (by positivity)) (by exact_mod_cast (by omega : a ≠ 0)),
      Nat.one_le_pow _ _ (by omega), ?_⟩
    refine num_bound b η K hb hK _ hN1 _ _ _ a (by positivity)
      (Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)) ?_ ?_
    · have hδ : Hr b η ^ (-(15:ℝ) / 100) ≤ Hr b η ^ (-(1:ℝ) / 200) :=
        Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
      have : ((b ^ θ.1.1 : ℕ) : ℝ) ≤ K := by push_cast; exact (le_of_lt hw.2).trans hL2
      exact mul_le_mul hδ this (by positivity) (by positivity)
    · have hlr : (|θ.2| : ℝ) ≤ Nz := by exact_mod_cast hlN
      have hZ : |((θ.2 * b ^ θ.1.2 * a : ℤ) : ℝ)|
          ≤ (Nz:ℝ) * a * ((b:ℝ) ^ (η / q₂) * Hr b η ^ ((1:ℝ) / 100)) := by
        push_cast
        rw [abs_mul, abs_mul, Nat.abs_cast, abs_of_nonneg (by positivity : (0:ℝ) ≤ (b:ℝ) ^ θ.1.2)]
        have := le_of_lt hv₀.2
        calc |(θ.2:ℝ)| * (b:ℝ) ^ θ.1.2 * a
            ≤ (Nz:ℝ) * ((b:ℝ) ^ (η / q₂) * Hr b η ^ ((1:ℝ) / 100)) * a := by gcongr
          _ = _ := by ring
      have hlo : Hr b η ^ ((5:ℝ) / 100) ≤ ((b ^ θ.1.1 : ℕ) : ℝ) := by push_cast; exact hw.1
      have s1 := div_le_rpow b η hb K |((θ.2 * b ^ θ.1.2 * a : ℤ) : ℝ)| _ ((5:ℝ) / 100)
        (by positivity) hlo
      refine s1.trans ?_
      have s3 := three_rpow b η hb _ hLp hL1 ((1:ℝ) / 100) (-((5:ℝ) / 100)) (by norm_num)
      calc (K:ℝ) * |((θ.2 * b ^ θ.1.2 * a : ℤ) : ℝ)| * Hr b η ^ (-((5:ℝ) / 100))
          ≤ K * ((Nz:ℝ) * a * ((b:ℝ) ^ (η / q₂) * Hr b η ^ ((1:ℝ) / 100)))
              * Hr b η ^ (-((5:ℝ) / 100)) := by gcongr
        _ = (a:ℝ) * Nz * K * ((b:ℝ) ^ (η / q₂) * Hr b η ^ ((1:ℝ) / 100)
              * Hr b η ^ (-((5:ℝ) / 100))) := by ring
        _ ≤ (a:ℝ) * Nz * K * Hr b η ^ (-(1:ℝ) / 200) := by gcongr


lemma card_Θ4 (V : ℕ) (Nz : ℤ) (hN : 0 ≤ Nz) :
    ((((range V ×ˢ range V) ×ˢ Icc (-Nz) Nz) ×ˢ Icc (-Nz) Nz).card : ℝ)
      = (V:ℝ) ^ 2 * (2 * (Nz:ℝ) + 1) ^ 2 := by
  rw [card_product, card_product, card_product, card_range, Int.card_Icc]
  have : (Nz + 1 - -Nz).toNat = 2 * Nz.toNat + 1 := by omega
  rw [this]; push_cast
  have e : ((Nz.toNat : ℕ) : ℝ) = (Nz : ℝ) := by rw [← Int.cast_natCast, Int.toNat_of_nonneg hN]
  rw [e]; ring

/-- per-`k₁` count of the T3 failures at a fixed `k₂`. -/
lemma kbad_T3 (b a η q₂ K k₂ : ℕ) (hb : 2 ≤ b) (ha : 1 ≤ a) (hq₂ : 1000000 ≤ q₂)
    (hK : Hr b η ^ 2 ≤ K) :
    (((Ico K (2 * K)).filter (fun k => ¬ T3 b a η (η / q₂) K k k₂)).card : ℝ)
      ≤ (VB b K : ℝ) ^ 2 * (2 * (Nb b (η / q₂) : ℝ) + 1) ^ 2
        * ((5 + a) * (Nb b (η / q₂) : ℝ) * K * Hr b η ^ (-(1:ℝ) / 200)) := by
  set Nz := Nb b (η / q₂) with hNz
  have hNz0 : 0 ≤ Nz := Nz_nonneg _ _
  obtain ⟨hN1, -⟩ := Nb_le b η q₂ hb (by omega)
  rw [← hNz] at hN1
  obtain ⟨hL1, hL2⟩ := L_small b η q₂ K hb hq₂ hK
  have hpos := Hr_pos b η hb
  have h1 := Hr_one_le b η hb
  have hK0 : (0:ℝ) ≤ K := Nat.cast_nonneg _
  have hT0 : 0 ≤ (5 + (a:ℝ)) * (Nz : ℝ) * K * Hr b η ^ (-(1:ℝ) / 200) := by positivity
  have hVK : ∀ v, VR b η K v → (b:ℝ) ^ v ≤ (K:ℝ) ^ 2 := by
    intro v hv
    have e1 : Hr b η ^ ((1:ℝ) / 100) ≤ K := Hr_rpow_small_le b η K hb hK _ (by norm_num)
    calc (b:ℝ) ^ v ≤ K * Hr b η ^ ((1:ℝ) / 100) := hv.2
      _ ≤ K * K := by gcongr
      _ = (K:ℝ) ^ 2 := by ring
  have key := kbad_gen K (((range (VB b K) ×ˢ range (VB b K)) ×ˢ Icc (-Nz) Nz) ×ˢ Icc (-Nz) Nz)
    (fun k => T3 b a η (η / q₂) K k k₂)
    (fun θ => UR b η (η / q₂) θ.1.1.1 ∧ VR b η K θ.1.1.2 ∧ θ.1.2 ≠ 0 ∧ θ.2 ≠ 0 ∧
      |θ.1.2| ≤ Nz ∧ |θ.2| ≤ Nz)
    (fun θ => θ.1.2 * a) (fun θ => b ^ θ.1.1.1)
    (fun θ => (θ.2:ℝ) * a * k₂ / (b:ℝ) ^ θ.1.1.2) (Hr b η ^ (-(15:ℝ) / 100))
    ((5 + (a:ℝ)) * (Nz : ℝ) * K * Hr b η ^ (-(1:ℝ) / 200)) (by positivity) hT0 ?_ ?_
  · rw [card_Θ4 _ _ hNz0] at key; exact key
  · intro k _ hk
    simp only [T3, not_forall, not_le] at hk
    obtain ⟨w, v, hw, hv, l, n, hl, hn, hlN, hnN, hd⟩ := hk
    refine ⟨(((w, v), l), n), ?_, ⟨hw, hv, hl, hn, hlN, hnN⟩, ?_⟩
    · rw [mem_product, mem_product, mem_product, mem_range, mem_range, mem_Icc, mem_Icc]
      rw [abs_le] at hlN hnN
      refine ⟨⟨⟨lt_VB b K w hb ?_, lt_VB b K v hb (hVK v hv)⟩, hlN⟩, hnN⟩
      exact (le_of_lt hw.2).trans (hL2.trans (K_le_sq b η K hb hK))
    · convert hd using 2; push_cast; ring
  · intro θ _ hc
    obtain ⟨hw, hv, hl, hn, hlN, hnN⟩ := hc
    refine ⟨mul_ne_zero hl (by exact_mod_cast (by omega : a ≠ 0)),
      Nat.one_le_pow _ _ (by omega), ?_⟩
    refine num_bound b η K hb hK _ hN1 _ _ _ a (by positivity)
      (Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)) ?_ ?_
    · have hδ : Hr b η ^ (-(15:ℝ) / 100) ≤ Hr b η ^ (-(1:ℝ) / 200) :=
        Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
      have : ((b ^ θ.1.1.1 : ℕ) : ℝ) ≤ K := by push_cast; exact (le_of_lt hw.2).trans hL2
      exact mul_le_mul hδ this (by positivity) (by positivity)
    · have hZ : |((θ.1.2 * a : ℤ) : ℝ)| ≤ (Nz:ℝ) * a := by
        push_cast; rw [abs_mul, Nat.abs_cast]
        have : (|θ.1.2| : ℝ) ≤ Nz := by exact_mod_cast hlN
        gcongr
      have hlo : Hr b η ^ ((5:ℝ) / 100) ≤ ((b ^ θ.1.1.1 : ℕ) : ℝ) := by push_cast; exact hw.1
      have s1 := div_le_rpow b η hb K |((θ.1.2 * a : ℤ) : ℝ)| _ ((5:ℝ) / 100) (by positivity) hlo
      refine s1.trans ?_
      have s2 : Hr b η ^ (-((5:ℝ) / 100)) ≤ Hr b η ^ (-(1:ℝ) / 200) :=
        Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
      calc (K:ℝ) * |((θ.1.2 * a : ℤ) : ℝ)| * Hr b η ^ (-((5:ℝ) / 100))
          ≤ K * ((Nz:ℝ) * a) * Hr b η ^ (-(1:ℝ) / 200) := by gcongr
        _ = (a:ℝ) * Nz * K * Hr b η ^ (-(1:ℝ) / 200) := by ring

/-- per-`k` count of the T4 failures. -/
lemma kbad_T4 (b a η q₂ K : ℕ) (hb : 2 ≤ b) (ha : 1 ≤ a) (hq₂ : 1000000 ≤ q₂)
    (hK : Hr b η ^ 2 ≤ K) :
    (((Ico K (2 * K)).filter (fun k => ¬ T4 b a η (η / q₂) K k)).card : ℝ)
      ≤ (VB b K : ℝ) ^ 2 * (2 * (Nb b (η / q₂) : ℝ) + 1) ^ 2
        * ((5 + 2 * a) * (Nb b (η / q₂) : ℝ) * K * Hr b η ^ (-(1:ℝ) / 200)) := by
  set Nz := Nb b (η / q₂) with hNz
  have hNz0 : 0 ≤ Nz := Nz_nonneg _ _
  obtain ⟨hN1, -⟩ := Nb_le b η q₂ hb (by omega)
  rw [← hNz] at hN1
  obtain ⟨hL1, hL2⟩ := L_small b η q₂ K hb hq₂ hK
  have hpos := Hr_pos b η hb
  have h1 := Hr_one_le b η hb
  have hK0 : (0:ℝ) ≤ K := Nat.cast_nonneg _
  have hbr : (0:ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hLp : (0:ℝ) ≤ (b:ℝ) ^ (η / q₂) := by positivity
  have hT0 : 0 ≤ (5 + 2 * (a:ℝ)) * (Nz : ℝ) * K * Hr b η ^ (-(1:ℝ) / 200) := by positivity
  have hVK : ∀ v, VR b η K v → (b:ℝ) ^ v ≤ (K:ℝ) ^ 2 := by
    intro v hv
    have e1 : Hr b η ^ ((1:ℝ) / 100) ≤ K := Hr_rpow_small_le b η K hb hK _ (by norm_num)
    calc (b:ℝ) ^ v ≤ K * Hr b η ^ ((1:ℝ) / 100) := hv.2
      _ ≤ K * K := by gcongr
      _ = (K:ℝ) ^ 2 := by ring
  have key := kbad_gen K (((range (VB b K) ×ˢ range (VB b K)) ×ˢ Icc (-Nz) Nz) ×ˢ Icc (-Nz) Nz)
    (fun k => T4 b a η (η / q₂) K k)
    (fun θ => UR b η (η / q₂) θ.1.1.1 ∧ VR b η K θ.1.1.2 ∧ θ.1.2 ≠ 0 ∧ θ.2 ≠ 0 ∧
      |θ.1.2| ≤ Nz ∧ |θ.2| ≤ Nz ∧
      (θ.1.2:ℝ) / (b:ℝ) ^ θ.1.1.1 + (θ.2:ℝ) / (b:ℝ) ^ θ.1.1.2 ≠ 0)
    (fun θ => (θ.1.2 * b ^ θ.1.1.2 + θ.2 * b ^ θ.1.1.1) * a) (fun θ => b ^ (θ.1.1.1 + θ.1.1.2))
    (fun _ => 0) (Hr b η ^ (-(15:ℝ) / 100))
    ((5 + 2 * (a:ℝ)) * (Nz : ℝ) * K * Hr b η ^ (-(1:ℝ) / 200)) (by positivity) hT0 ?_ ?_
  · rw [card_Θ4 _ _ hNz0] at key; exact key
  · intro k _ hk
    simp only [T4, not_forall, not_le] at hk
    obtain ⟨w, v, hw, hv, l, n, hl, hn, hlN, hnN, hne, hd⟩ := hk
    refine ⟨(((w, v), l), n), ?_, ⟨hw, hv, hl, hn, hlN, hnN, hne⟩, ?_⟩
    · rw [mem_product, mem_product, mem_product, mem_range, mem_range, mem_Icc, mem_Icc]
      rw [abs_le] at hlN hnN
      refine ⟨⟨⟨lt_VB b K w hb ?_, lt_VB b K v hb (hVK v hv)⟩, hlN⟩, hnN⟩
      exact (le_of_lt hw.2).trans (hL2.trans (K_le_sq b η K hb hK))
    · convert hd using 2
      push_cast
      rw [pow_add]
      field_simp
      ring
  · intro θ _ hc
    obtain ⟨hw, hv, hl, hn, hlN, hnN, hne⟩ := hc
    have hz0 : θ.1.2 * b ^ θ.1.1.2 + θ.2 * b ^ θ.1.1.1 ≠ 0 := by
      intro h0
      apply hne
      have h0r : (θ.1.2:ℝ) * (b:ℝ) ^ θ.1.1.2 + (θ.2:ℝ) * (b:ℝ) ^ θ.1.1.1 = 0 := by
        exact_mod_cast h0
      have hw0 : (b:ℝ) ^ θ.1.1.1 ≠ 0 := by positivity
      have hv0 : (b:ℝ) ^ θ.1.1.2 ≠ 0 := by positivity
      field_simp
      linarith
    refine ⟨mul_ne_zero hz0 (by exact_mod_cast (by omega : a ≠ 0)),
      Nat.one_le_pow _ _ (by omega), ?_⟩
    refine num_bound b η K hb hK _ hN1 _ _ _ (2 * a) (by positivity)
      (Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)) ?_ ?_
    · -- δ d ≤ g K
      have hw' : (b:ℝ) ^ θ.1.1.1 ≤ (b:ℝ) ^ (η / q₂) * Hr b η ^ ((5:ℝ) / 100) := le_of_lt hw.2
      have hv' : (b:ℝ) ^ θ.1.1.2 ≤ K * Hr b η ^ ((1:ℝ) / 100) := hv.2
      have hprod : ((b ^ (θ.1.1.1 + θ.1.1.2) : ℕ) : ℝ)
          ≤ ((b:ℝ) ^ (η / q₂) * Hr b η ^ ((5:ℝ) / 100)) * (K * Hr b η ^ ((1:ℝ) / 100)) := by
        push_cast; rw [pow_add]
        exact mul_le_mul hw' hv' (by positivity) (by positivity)
      have s3 := three_rpow b η hb _ hLp hL1 ((5:ℝ) / 100 + (1:ℝ) / 100) (-(15:ℝ) / 100)
        (by norm_num)
      have hδ0 : 0 ≤ Hr b η ^ (-(15:ℝ) / 100) := by positivity
      calc Hr b η ^ (-(15:ℝ) / 100) * ((b ^ (θ.1.1.1 + θ.1.1.2) : ℕ) : ℝ)
          ≤ Hr b η ^ (-(15:ℝ) / 100) * (((b:ℝ) ^ (η / q₂) * Hr b η ^ ((5:ℝ) / 100))
              * (K * Hr b η ^ ((1:ℝ) / 100))) := mul_le_mul_of_nonneg_left hprod hδ0
        _ = ((b:ℝ) ^ (η / q₂) * Hr b η ^ ((5:ℝ) / 100 + (1:ℝ) / 100)
              * Hr b η ^ (-(15:ℝ) / 100)) * K := by
            rw [Real.rpow_add hpos]; ring
        _ ≤ Hr b η ^ (-(1:ℝ) / 200) * K := mul_le_mul_of_nonneg_right s3 hK0
    · -- K |z| / d ≤ 2a N K g
      have hlr : (|θ.1.2| : ℝ) ≤ Nz := by exact_mod_cast hlN
      have hnr : (|θ.2| : ℝ) ≤ Nz := by exact_mod_cast hnN
      have hBw : Hr b η ^ ((5:ℝ) / 100) ≤ (b:ℝ) ^ θ.1.1.1 := hw.1
      have hBv : Hr b η ^ ((1:ℝ) / 100) ≤ (b:ℝ) ^ θ.1.1.2 := hv.1
      have hw0 : (0:ℝ) < (b:ℝ) ^ θ.1.1.1 := by positivity
      have hv0 : (0:ℝ) < (b:ℝ) ^ θ.1.1.2 := by positivity
      have hZ : |(((θ.1.2 * b ^ θ.1.1.2 + θ.2 * b ^ θ.1.1.1) * a : ℤ) : ℝ)|
          ≤ (Nz:ℝ) * a * ((b:ℝ) ^ θ.1.1.2 + (b:ℝ) ^ θ.1.1.1) := by
        push_cast
        rw [abs_mul, Nat.abs_cast]
        have t := abs_add_le ((θ.1.2:ℝ) * (b:ℝ) ^ θ.1.1.2) ((θ.2:ℝ) * (b:ℝ) ^ θ.1.1.1)
        rw [abs_mul, abs_mul, abs_of_pos hv0, abs_of_pos hw0] at t
        have ha0 : (0:ℝ) ≤ a := Nat.cast_nonneg _
        have : |(θ.1.2:ℝ)| * (b:ℝ) ^ θ.1.1.2 + |(θ.2:ℝ)| * (b:ℝ) ^ θ.1.1.1
            ≤ (Nz:ℝ) * ((b:ℝ) ^ θ.1.1.2 + (b:ℝ) ^ θ.1.1.1) := by nlinarith
        nlinarith
      have hd : ((b ^ (θ.1.1.1 + θ.1.1.2) : ℕ) : ℝ) = (b:ℝ) ^ θ.1.1.1 * (b:ℝ) ^ θ.1.1.2 := by
        push_cast; rw [pow_add]
      rw [hd]
      have g1 : 1 / (b:ℝ) ^ θ.1.1.1 ≤ Hr b η ^ (-(1:ℝ) / 200) := by
        rw [one_div]
        calc ((b:ℝ) ^ θ.1.1.1)⁻¹ ≤ (Hr b η ^ ((5:ℝ) / 100))⁻¹ :=
              inv_anti₀ (by positivity) hBw
          _ = Hr b η ^ (-((5:ℝ) / 100)) := (Real.rpow_neg hpos.le _).symm
          _ ≤ _ := Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
      have g2 : 1 / (b:ℝ) ^ θ.1.1.2 ≤ Hr b η ^ (-(1:ℝ) / 200) := by
        rw [one_div]
        calc ((b:ℝ) ^ θ.1.1.2)⁻¹ ≤ (Hr b η ^ ((1:ℝ) / 100))⁻¹ :=
              inv_anti₀ (by positivity) hBv
          _ = Hr b η ^ (-((1:ℝ) / 100)) := (Real.rpow_neg hpos.le _).symm
          _ ≤ _ := Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
      have hNa : (0:ℝ) ≤ K * ((Nz:ℝ) * a) := by positivity
      calc (K:ℝ) * |(((θ.1.2 * b ^ θ.1.1.2 + θ.2 * b ^ θ.1.1.1) * a : ℤ) : ℝ)|
            / ((b:ℝ) ^ θ.1.1.1 * (b:ℝ) ^ θ.1.1.2)
          ≤ K * ((Nz:ℝ) * a * ((b:ℝ) ^ θ.1.1.2 + (b:ℝ) ^ θ.1.1.1))
            / ((b:ℝ) ^ θ.1.1.1 * (b:ℝ) ^ θ.1.1.2) := by gcongr
        _ = K * ((Nz:ℝ) * a) * (1 / (b:ℝ) ^ θ.1.1.1 + 1 / (b:ℝ) ^ θ.1.1.2) := by
            field_simp
        _ ≤ K * ((Nz:ℝ) * a) * (Hr b η ^ (-(1:ℝ) / 200) + Hr b η ^ (-(1:ℝ) / 200)) := by
            gcongr
        _ = 2 * a * Nz * K * Hr b η ^ (-(1:ℝ) / 200) := by ring

/-- SUB-LEMMA A1 (PR: Erdős–Turán / interval counting on `k_i` for `‖n a k_i/V‖`). -/
lemma dense_T1_fst (b : ℕ) (hb : 2 ≤ b) (a : ℕ) (ha : 1 ≤ a) (q₁ : ℕ) (hq₁ : 1 ≤ q₁) :
    ∃ q₂₀ : ℕ, ∀ q₂, q₂₀ ≤ q₂ → Dense b q₁ q₂ (fun η lv K k₁ _ => T1 b a η lv K k₁) := by
  refine ⟨1000000, fun q₂ hq₂ => ?_⟩
  exact (dense_of_kbad b q₁ q₂ hb hq₂ (5 + a) (by positivity) (fun η lv K k => T1 b a η lv K k)
    (fun η K hK => kbad_T1 b a η q₂ K hb ha (by omega) hK)).1

/-- SUB-LEMMA A1' (same, second coordinate). -/
lemma dense_T1_snd (b : ℕ) (hb : 2 ≤ b) (a : ℕ) (ha : 1 ≤ a) (q₁ : ℕ) (hq₁ : 1 ≤ q₁) :
    ∃ q₂₀ : ℕ, ∀ q₂, q₂₀ ≤ q₂ → Dense b q₁ q₂ (fun η lv K _ k₂ => T1 b a η lv K k₂) := by
  refine ⟨1000000, fun q₂ hq₂ => ?_⟩
  exact (dense_of_kbad b q₁ q₂ hb hq₂ (5 + a) (by positivity) (fun η lv K k => T1 b a η lv K k)
    (fun η K hK => kbad_T1 b a η q₂ K hb ha (by omega) hK)).2

/-- SUB-LEMMA A2 (`U`-only test with `V₀`). -/
lemma dense_T2 (b : ℕ) (hb : 2 ≤ b) (a : ℕ) (ha : 1 ≤ a) (q₁ : ℕ) (hq₁ : 1 ≤ q₁) :
    ∃ q₂₀ : ℕ, ∀ q₂, q₂₀ ≤ q₂ → Dense b q₁ q₂ (fun η lv _ k₁ _ => T2 b a η lv k₁) := by
  refine ⟨1000000, fun q₂ hq₂ => ?_⟩
  exact dense_of_kbad2 b q₁ q₂ hb hq₂ (5 + a) (by positivity) _
    (fun η K hK _ _ => kbad_T2 b a η q₂ K hb ha hq₂ hK)

/-- SUB-LEMMA A3 (mixed-label test, counted in `k₁` at fixed `k₂`). -/
lemma dense_T3 (b : ℕ) (hb : 2 ≤ b) (a : ℕ) (ha : 1 ≤ a) (q₁ : ℕ) (hq₁ : 1 ≤ q₁) :
    ∃ q₂₀ : ℕ, ∀ q₂, q₂₀ ≤ q₂ → Dense b q₁ q₂ (fun η lv K k₁ k₂ => T3 b a η lv K k₁ k₂) := by
  refine ⟨1000000, fun q₂ hq₂ => ?_⟩
  exact dense_of_kbad2 b q₁ q₂ hb hq₂ (5 + a) (by positivity) _
    (fun η K hK k₂ _ => kbad_T3 b a η q₂ K k₂ hb ha hq₂ hK)

/-- SUB-LEMMA A4 (same-label test). -/
lemma dense_T4 (b : ℕ) (hb : 2 ≤ b) (a : ℕ) (ha : 1 ≤ a) (q₁ : ℕ) (hq₁ : 1 ≤ q₁) :
    ∃ q₂₀ : ℕ, ∀ q₂, q₂₀ ≤ q₂ → Dense b q₁ q₂ (fun η lv K k₁ _ => T4 b a η lv K k₁) := by
  refine ⟨1000000, fun q₂ hq₂ => ?_⟩
  exact dense_of_kbad2 b q₁ q₂ hb hq₂ (5 + 2 * a) (by positivity) _
    (fun η K hK _ _ => kbad_T4 b a η q₂ K hb ha hq₂ hK)

/-- SUB-LEMMA A5 (`‖m a k₁/U‖ ≥ H^{-.005}`). -/
lemma dense_T5 (b : ℕ) (hb : 2 ≤ b) (a : ℕ) (ha : 1 ≤ a) (q₁ : ℕ) (hq₁ : 1 ≤ q₁) :
    ∃ q₂₀ : ℕ, ∀ q₂, q₂₀ ≤ q₂ → Dense b q₁ q₂ (fun η lv _ k₁ _ => T5 b a η lv k₁) := by
  refine ⟨1000000, fun q₂ hq₂ => ?_⟩
  exact dense_of_kbad2 b q₁ q₂ hb hq₂ (5 + a) (by positivity) _
    (fun η K hK _ _ => kbad_T5 b a η q₂ K hb ha hq₂ hK)

lemma dense_mono (b q₁ q₂ : ℕ) (G G' : ℕ → ℕ → ℕ → ℕ → ℕ → Prop)
    (hGG : ∀ η lv K k₁ k₂, G η lv K k₁ k₂ → G' η lv K k₁ k₂) (h : Dense b q₁ q₂ G) :
    Dense b q₁ q₂ G' := by
  obtain ⟨c, hc, C, hC, h1⟩ := h
  refine ⟨c, hc, C, hC, fun η K hK1 hK2 => le_trans ?_ (h1 η K hK1 hK2)⟩
  have hsub : (Ico K (2 * K) ×ˢ Ico K (2 * K)).filter (fun p : ℕ × ℕ => ¬ G' η (η / q₂) K p.1 p.2)
      ⊆ (Ico K (2 * K) ×ˢ Ico K (2 * K)).filter (fun p : ℕ × ℕ => ¬ G η (η / q₂) K p.1 p.2) := by
    intro p hp
    rw [mem_filter] at hp ⊢
    exact ⟨hp.1, fun hG => hp.2 (hGG _ _ _ _ _ hG)⟩
  exact_mod_cast card_le_card hsub

/-- A: good pairs are dense (proved from A1–A5). -/
theorem dense_good (b : ℕ) (hb : 2 ≤ b) (a : ℕ) (ha : 1 ≤ a) (q₁ : ℕ) (hq₁ : 1 ≤ q₁) :
    ∃ q₂₀ : ℕ, ∀ q₂, q₂₀ ≤ q₂ → Dense b q₁ q₂ (fun η lv K k₁ k₂ => Good b a η lv K k₁ k₂) := by
  obtain ⟨r1, h1⟩ := dense_T1_fst b hb a ha q₁ hq₁
  obtain ⟨r1', h1'⟩ := dense_T1_snd b hb a ha q₁ hq₁
  obtain ⟨r2, h2⟩ := dense_T2 b hb a ha q₁ hq₁
  obtain ⟨r3, h3⟩ := dense_T3 b hb a ha q₁ hq₁
  obtain ⟨r4, h4⟩ := dense_T4 b hb a ha q₁ hq₁
  obtain ⟨r5, h5⟩ := dense_T5 b hb a ha q₁ hq₁
  refine ⟨max r1 (max r1' (max r2 (max r3 (max r4 r5)))), fun q₂ hq₂ => ?_⟩
  have g1 := h1 q₂ (by omega)
  have g1' := h1' q₂ (by omega)
  have g2 := h2 q₂ (by omega)
  have g3 := h3 q₂ (by omega)
  have g4 := h4 q₂ (by omega)
  have g5 := h5 q₂ (by omega)
  have := dense_and b q₁ q₂ hb _ _ g1
    (dense_and b q₁ q₂ hb _ _ g1' (dense_and b q₁ q₂ hb _ _ g2
      (dense_and b q₁ q₂ hb _ _ g3 (dense_and b q₁ q₂ hb _ _ g4 g5))))
  exact dense_mono b q₁ q₂ _ _ (fun η lv K k₁ k₂ h => h) this


/-! ## Guard at `V_top` (PR: "off it all digits above `V_top` cancel under shifts of size `J`") -/

/-- off the guard, the digits at and above `V = b^T` are unchanged by the shift `s`. -/
lemma sd_shift_guard (b : ℕ) (hb : 2 ≤ b) (T n s : ℕ) (h : n % b ^ T + s < b ^ T) :
    (CA.sd b (n + s) : ℝ) - CA.sd b n = (CA.sd b (n % b ^ T + s) : ℝ) - CA.sd b (n % b ^ T) := by
  have e1 : n + s = (n % b ^ T + s) + b ^ T * (n / b ^ T) := by
    have := Nat.mod_add_div n (b ^ T); omega
  have e2 : n = n % b ^ T + b ^ T * (n / b ^ T) := (Nat.mod_add_div n (b ^ T)).symm
  have h1 := CA.sd_add_mul b hb T (n % b ^ T + s) (n / b ^ T) h
  have h2 := CA.sd_add_mul b hb T (n % b ^ T) (n / b ^ T) (Nat.mod_lt _ (by positivity))
  rw [← e1] at h1
  rw [← e2] at h2
  rw [h1, h2]; push_cast; ring

/-- GUARD COUNT: among `y < H`, at most `(mH/V + 2)(W/m + 1)` have `(my + A) mod V ≥ V - W`. -/
lemma guard_count (m A V W H : ℕ) (hm : 1 ≤ m) (hV : 1 ≤ V) :
    (((range H).filter (fun y => V ≤ (m * y + A) % V + W)).card : ℝ)
      ≤ ((m * H / V + 2 : ℕ) : ℝ) * ((W / m + 1 : ℕ) : ℝ) := by
  set S := (range H).filter (fun y => V ≤ (m * y + A) % V + W) with hS
  let f : ℕ → ℕ × ℕ := fun y =>
    ((m * y + A) / V - A / V, (V - 1 - (m * y + A) % V) / m)
  have hmaps : Set.MapsTo f S (↑(range (m * H / V + 2) ×ˢ range (W / m + 1) : Finset (ℕ × ℕ))) := by
    intro y hy
    rw [Finset.mem_coe, hS, mem_filter, mem_range] at hy
    rw [Finset.mem_coe, mem_product, mem_range, mem_range]
    show (m * y + A) / V - A / V < m * H / V + 2 ∧ (V - 1 - (m * y + A) % V) / m < W / m + 1
    constructor
    · -- (my+A)/V ≤ (m(H-1))/V + A/V + 1
      have h1 : (m * y + A) / V ≤ (m * y) / V + A / V + 1 := by
        have := Nat.add_div_le_add_div (m * y) A V
        have e1 := Nat.div_add_mod (m * y) V
        have e2 := Nat.div_add_mod A V
        have e3 := Nat.div_add_mod (m * y + A) V
        have r1 := Nat.mod_lt (m * y) (by omega : 0 < V)
        have r2 := Nat.mod_lt A (by omega : 0 < V)
        -- (my+A) = V(q1+q2) + (r1+r2), r1 + r2 < 2V
        have hq : (m * y + A) / V < (m * y) / V + A / V + 2 :=
          (Nat.div_lt_iff_lt_mul (by omega)).mpr (by nlinarith)
        omega
      have h2 : (m * y) / V ≤ (m * H) / V := Nat.div_le_div_right (Nat.mul_le_mul_left m hy.1.le)
      have hA1 : A / V ≤ (m * y + A) / V := Nat.div_le_div_right (by omega)
      have hk0 : 0 ≤ m * H / V := Nat.zero_le _
      omega
    · have hr := Nat.mod_lt (m * y + A) (by omega : 0 < V)
      have : V - 1 - (m * y + A) % V < W := by omega
      have : (V - 1 - (m * y + A) % V) / m ≤ (W - 1) / m := Nat.div_le_div_right (by omega)
      have : (W - 1) / m ≤ W / m := Nat.div_le_div_right (by omega)
      omega
  have hinj : Set.InjOn f S := by
    intro y hy y' hy' hyy
    simp only [f, Prod.mk.injEq] at hyy
    obtain ⟨hj, hi⟩ := hyy
    have hA1 : A / V ≤ (m * y + A) / V := Nat.div_le_div_right (by omega)
    have hA2 : A / V ≤ (m * y' + A) / V := Nat.div_le_div_right (by omega)
    have hjj : (m * y + A) / V = (m * y' + A) / V := by omega
    have e := Nat.div_add_mod (m * y + A) V
    have e' := Nat.div_add_mod (m * y' + A) V
    have hr := Nat.mod_lt (m * y + A) (by omega : 0 < V)
    have hr' := Nat.mod_lt (m * y' + A) (by omega : 0 < V)
    have f1 := Nat.div_add_mod (V - 1 - (m * y + A) % V) m
    have f2 := Nat.div_add_mod (V - 1 - (m * y' + A) % V) m
    have g1 := Nat.mod_lt (V - 1 - (m * y + A) % V) (by omega : 0 < m)
    have g2 := Nat.mod_lt (V - 1 - (m * y' + A) % V) (by omega : 0 < m)
    rw [hi] at f1
    rw [hjj] at e
    rcases lt_trichotomy y y' with hlt | heq | hgt
    · have : m * (y + 1) ≤ m * y' := Nat.mul_le_mul_left m hlt
      rw [mul_add, mul_one] at this
      omega
    · exact heq
    · have : m * (y' + 1) ≤ m * y := Nat.mul_le_mul_left m hgt
      rw [mul_add, mul_one] at this
      omega
  have hc := card_le_card_of_injOn f hmaps hinj
  rw [card_product, card_range, card_range] at hc
  exact_mod_cast hc

/-! ## van der Corput (copied verbatim from `WeylDiff.lean`, not importable here) -/

lemma weyl_sum_core {M : Type*} [AddCommMonoid M] (N : ℕ) (f : ℤ → M)
    (hf : ∀ n : ℤ, (n < 0 ∨ (N : ℤ) ≤ n) → f n = 0) (L U : ℤ) (hL : L ≤ 0)
    (hU : (N : ℤ) ≤ U) :
    ∑ n ∈ Finset.Ico L U, f n = ∑ n ∈ Finset.Ico (0 : ℤ) N, f n := by
  symm
  apply Finset.sum_subset
  · intro x hx
    simp only [Finset.mem_Ico] at hx ⊢
    omega
  · intro x hx hx'
    apply hf
    simp only [Finset.mem_Ico] at hx hx'
    omega

lemma weyl_count (H : ℕ) (g : ℤ → ℝ) :
    ∑ r ∈ Finset.Ico (0 : ℤ) H, ∑ s ∈ Finset.Ico (0 : ℤ) H, g (r - s)
      = ∑ h ∈ Finset.Ioo (-(H : ℤ)) H, ((H : ℝ) - |(h : ℝ)|) * g h := by
  have h1 : ∀ s ∈ Finset.Ico (0 : ℤ) H,
      ∑ r ∈ Finset.Ico (0 : ℤ) H, g (r - s)
        = ∑ h ∈ Finset.Ico (0 - s) ((H : ℤ) - s), g h := by
    intro s _
    have := Finset.sum_Ico_add' g 0 (H : ℤ) (-s)
    rw [show (0 : ℤ) - s = 0 + -s by ring, show (H : ℤ) - s = H + -s by ring, ← this]
    apply Finset.sum_congr rfl
    intro x _; congr 1
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl h1]
  rw [Finset.sum_comm' (t' := Finset.Ioo (-(H : ℤ)) H)
    (s' := fun h => Finset.Ico (max 0 (-h)) (min (H : ℤ) (H - h)))]
  · apply Finset.sum_congr rfl
    intro h hh
    rw [Finset.sum_const, Int.card_Ico, nsmul_eq_mul]
    simp only [Finset.mem_Ioo] at hh
    have key : ((min (H : ℤ) (H - h) - max 0 (-h) : ℤ) : ℝ) = (H : ℝ) - |(h : ℝ)| := by
      rcases le_or_gt 0 h with h0 | h0
      · rw [abs_of_nonneg (by exact_mod_cast h0), max_eq_left (by omega),
          min_eq_right (by omega)]
        push_cast; ring
      · rw [abs_of_neg (by exact_mod_cast h0), max_eq_right (by omega),
          min_eq_left (by omega)]
        push_cast; ring
    have hnn : (0 : ℤ) ≤ min (H : ℤ) (H - h) - max 0 (-h) := by omega
    have e : (((min (H : ℤ) (H - h) - max 0 (-h)).toNat : ℤ) : ℝ)
        = ((min (H : ℤ) (H - h) - max 0 (-h) : ℤ) : ℝ) := by
      rw [Int.toNat_of_nonneg hnn]
    rw [← key]
    congr 1
  · intro s h
    simp only [Finset.mem_Ico, Finset.mem_Ioo]
    omega


lemma weyl_shift (N H : ℕ) (a : ℤ → ℂ)
    (ha : ∀ n : ℤ, (n < 0 ∨ (N : ℤ) ≤ n) → a n = 0) (r s : ℤ)
    (hr : r ∈ Finset.Ico (0 : ℤ) H) (hs : s ∈ Finset.Ico (0 : ℤ) H) :
    ∑ m ∈ Finset.Ico (1 - (H : ℤ)) N, a (m + r) * (starRingEnd ℂ) (a (m + s))
      = ∑ n ∈ Finset.Ico (-(H : ℤ)) (N + H), a (n + (r - s)) * (starRingEnd ℂ) (a n) := by
  simp only [Finset.mem_Ico] at hr hs
  have hF : ∀ n : ℤ, (n < 0 ∨ (N : ℤ) ≤ n) →
      a (n + (r - s)) * (starRingEnd ℂ) (a n) = 0 := by
    intro n hn; rw [ha n hn]; simp
  have e1 := Finset.sum_Ico_add' (fun n => a (n + (r - s)) * (starRingEnd ℂ) (a n))
    (1 - (H : ℤ)) N s
  have e2 : ∑ m ∈ Finset.Ico (1 - (H : ℤ)) N, a (m + r) * (starRingEnd ℂ) (a (m + s))
      = ∑ m ∈ Finset.Ico (1 - (H : ℤ)) N,
        (fun n => a (n + (r - s)) * (starRingEnd ℂ) (a n)) (m + s) := by
    apply Finset.sum_congr rfl
    intro m _
    simp only [show m + s + (r - s) = m + r by ring]
  rw [e2]
  simp only [] at e1 ⊢
  rw [e1, weyl_sum_core N _ hF _ _ (by omega) (by omega),
    weyl_sum_core N _ hF (-(H : ℤ)) (N + H) (by omega) (by omega)]

lemma weyl_total (N H : ℕ) (a : ℤ → ℂ)
    (ha : ∀ n : ℤ, (n < 0 ∨ (N : ℤ) ≤ n) → a n = 0) :
    (H : ℂ) * ∑ n ∈ Finset.Ico (0 : ℤ) N, a n
      = ∑ m ∈ Finset.Ico (1 - (H : ℤ)) N, ∑ r ∈ Finset.Ico (0 : ℤ) H, a (m + r) := by
  rw [Finset.sum_comm]
  have : ∀ r ∈ Finset.Ico (0 : ℤ) H,
      ∑ m ∈ Finset.Ico (1 - (H : ℤ)) N, a (m + r) = ∑ n ∈ Finset.Ico (0 : ℤ) N, a n := by
    intro r hr
    simp only [Finset.mem_Ico] at hr
    rw [Finset.sum_Ico_add' a (1 - (H : ℤ)) N r]
    exact weyl_sum_core N a ha _ _ (by omega) (by omega)
  rw [Finset.sum_congr rfl this, Finset.sum_const, Int.card_Ico]
  simp

theorem van_der_corput (N H : ℕ) (hH : 1 ≤ H) (a : ℤ → ℂ)
    (ha : ∀ n : ℤ, (n < 0 ∨ (N : ℤ) ≤ n) → a n = 0) :
    ‖∑ n ∈ Finset.Ico (0 : ℤ) N, a n‖ ^ 2
      ≤ (((N : ℝ) + H - 1) / H) * ∑ h ∈ Finset.Ioo (-(H : ℤ)) H,
          (1 - |(h : ℝ)| / H) *
            ‖∑ n ∈ Finset.Ico (-(H : ℤ)) (N + H), a (n + h) * (starRingEnd ℂ) (a n)‖ := by
  set S := ∑ n ∈ Finset.Ico (0 : ℤ) N, a n with hSdef
  set T := Finset.Ico (1 - (H : ℤ)) N with hT
  set b : ℤ → ℂ := fun m => ∑ r ∈ Finset.Ico (0 : ℤ) H, a (m + r) with hb
  set C : ℤ → ℝ := fun h =>
    ‖∑ n ∈ Finset.Ico (-(H : ℤ)) (N + H), a (n + h) * (starRingEnd ℂ) (a n)‖ with hC
  have hHpos : (0 : ℝ) < H := by exact_mod_cast hH
  have hcard : ((T.card : ℕ) : ℝ) = (N : ℝ) + H - 1 := by
    rw [hT, Int.card_Ico]
    have : (0 : ℤ) ≤ (N : ℤ) - (1 - (H : ℤ)) := by omega
    have e : (((N : ℤ) - (1 - (H : ℤ))).toNat : ℤ) = (N : ℤ) - (1 - (H : ℤ)) :=
      Int.toNat_of_nonneg this
    have e2 : (((((N : ℤ) - (1 - (H : ℤ))).toNat : ℕ) : ℤ) : ℝ) = (N : ℝ) + H - 1 := by
      rw [e]; push_cast; ring
    exact_mod_cast e2
  -- step 1: Cauchy-Schwarz
  have hHS : (H : ℂ) * S = ∑ m ∈ T, b m := weyl_total N H a ha
  have step1 : (H : ℝ) ^ 2 * ‖S‖ ^ 2 ≤ ((N : ℝ) + H - 1) * ∑ m ∈ T, ‖b m‖ ^ 2 := by
    have h1 : (H : ℝ) * ‖S‖ ≤ ∑ m ∈ T, ‖b m‖ := by
      have := norm_sum_le T b
      rw [← hHS, norm_mul] at this
      simpa using this
    have h2 := sq_sum_le_card_mul_sum_sq (s := T) (f := fun m => ‖b m‖)
    rw [hcard] at h2
    calc (H : ℝ) ^ 2 * ‖S‖ ^ 2 = ((H : ℝ) * ‖S‖) ^ 2 := by ring
      _ ≤ (∑ m ∈ T, ‖b m‖) ^ 2 := by
          apply pow_le_pow_left₀ (by positivity) h1
      _ ≤ _ := h2
  -- step 2: expand
  have step2 : ∑ m ∈ T, ‖b m‖ ^ 2
      ≤ ∑ h ∈ Finset.Ioo (-(H : ℤ)) H, ((H : ℝ) - |(h : ℝ)|) * C h := by
    have e1 : (((∑ m ∈ T, ‖b m‖ ^ 2 : ℝ)) : ℂ)
        = ∑ r ∈ Finset.Ico (0 : ℤ) H, ∑ s ∈ Finset.Ico (0 : ℤ) H,
            ∑ m ∈ T, a (m + r) * (starRingEnd ℂ) (a (m + s)) := by
      push_cast
      have : ∀ m ∈ T, ((‖b m‖ : ℂ)) ^ 2 = ∑ r ∈ Finset.Ico (0 : ℤ) H,
          ∑ s ∈ Finset.Ico (0 : ℤ) H, a (m + r) * (starRingEnd ℂ) (a (m + s)) := by
        intro m _
        rw [← Complex.mul_conj', hb]
        simp only [map_sum]
        rw [Finset.sum_mul_sum]
      rw [Finset.sum_congr rfl this, Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro r _
      rw [Finset.sum_comm]
    have e2 : ∑ m ∈ T, ‖b m‖ ^ 2 = ‖∑ r ∈ Finset.Ico (0 : ℤ) H, ∑ s ∈ Finset.Ico (0 : ℤ) H,
            ∑ m ∈ T, a (m + r) * (starRingEnd ℂ) (a (m + s))‖ := by
      rw [← e1, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [e2]
    calc _ ≤ ∑ r ∈ Finset.Ico (0 : ℤ) H, ‖∑ s ∈ Finset.Ico (0 : ℤ) H,
            ∑ m ∈ T, a (m + r) * (starRingEnd ℂ) (a (m + s))‖ := norm_sum_le _ _
      _ ≤ ∑ r ∈ Finset.Ico (0 : ℤ) H, ∑ s ∈ Finset.Ico (0 : ℤ) H,
            ‖∑ m ∈ T, a (m + r) * (starRingEnd ℂ) (a (m + s))‖ := by
          apply Finset.sum_le_sum; intro r _; exact norm_sum_le _ _
      _ = ∑ r ∈ Finset.Ico (0 : ℤ) H, ∑ s ∈ Finset.Ico (0 : ℤ) H, C (r - s) := by
          apply Finset.sum_congr rfl; intro r hr
          apply Finset.sum_congr rfl; intro s hs
          rw [hT, weyl_shift N H a ha r s hr hs]
      _ = _ := weyl_count H C
  -- conclude
  have step3 : (H : ℝ) ^ 2 * ‖S‖ ^ 2 ≤ ((N : ℝ) + H - 1) *
      ∑ h ∈ Finset.Ioo (-(H : ℤ)) H, ((H : ℝ) - |(h : ℝ)|) * C h := by
    refine step1.trans (mul_le_mul_of_nonneg_left step2 ?_)
    have : (0 : ℝ) ≤ (T.card : ℝ) := by positivity
    rwa [hcard] at this
  have e : (((N : ℝ) + H - 1) / H) * ∑ h ∈ Finset.Ioo (-(H : ℤ)) H,
          (1 - |(h : ℝ)| / H) * C h
      = (((N : ℝ) + H - 1) * ∑ h ∈ Finset.Ioo (-(H : ℤ)) H,
          ((H : ℝ) - |(h : ℝ)|) * C h) / (H : ℝ) ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
    apply Finset.sum_congr rfl; intro h _
    field_simp
  show ‖S‖ ^ 2 ≤ (((N : ℝ) + H - 1) / H) * ∑ h ∈ Finset.Ioo (-(H : ℤ)) H,
          (1 - |(h : ℝ)| / H) * C h
  rw [e, le_div_iff₀ (by positivity)]
  linarith



lemma sum_range_int (N : ℕ) (f : ℤ → ℂ) :
    ∑ y ∈ range N, f (y : ℤ) = ∑ n ∈ Ico (0:ℤ) N, f n := by
  refine Finset.sum_nbij' (fun y : ℕ => (y : ℤ)) (fun n : ℤ => n.toNat) ?_ ?_ ?_ ?_ ?_
  · intro y hy; simp only [mem_range, Finset.mem_coe] at hy; simp only [Finset.mem_coe, mem_Ico]; omega
  · intro n hn; simp only [Finset.mem_coe, mem_Ico] at hn; simp only [Finset.mem_coe, mem_range]; omega
  · intro y _; simp
  · intro n hn; simp only [Finset.mem_coe, mem_Ico] at hn; simp; omega
  · intro y _; rfl

/-- one-sided van der Corput for a phase on a run. -/
lemma vdc_run (N J : ℕ) (hJ : 1 ≤ J) (hJN : J ≤ N) (Φ : ℕ → ℝ) :
    ‖∑ y ∈ range N, Spec.e (Φ y)‖ ^ 2
      ≤ 4 * N / J * ∑ t ∈ range J, ‖∑ y ∈ range (N - t), Spec.e (Φ (y + t) - Φ y)‖ := by
  set a : ℤ → ℂ := fun n => if 0 ≤ n ∧ n < N then Spec.e (Φ n.toNat) else 0 with ha_def
  have ha : ∀ n : ℤ, (n < 0 ∨ (N : ℤ) ≤ n) → a n = 0 := by
    intro n hn; simp only [ha_def]; rw [if_neg]; omega
  have hS : ∑ y ∈ range N, Spec.e (Φ y) = ∑ n ∈ Ico (0:ℤ) N, a n := by
    rw [← sum_range_int]
    refine sum_congr rfl (fun y hy => ?_)
    rw [mem_range] at hy
    simp only [ha_def]; rw [if_pos (by omega)]; simp
  set I : ℕ → ℝ := fun t => ‖∑ y ∈ range (N - t), Spec.e (Φ (y + t) - Φ y)‖ with hI
  -- f_t and its support
  have key : ∀ t : ℕ, t < J →
      ∑ n ∈ Ico (0:ℤ) ((N - t : ℕ) : ℤ), a (n + t) * (starRingEnd ℂ) (a n)
        = ∑ y ∈ range (N - t), Spec.e (Φ (y + t) - Φ y) := by
    intro t ht
    rw [← sum_range_int]
    refine sum_congr rfl (fun y hy => ?_)
    rw [mem_range] at hy
    simp only [ha_def]
    rw [if_pos (by omega), if_pos (by omega)]
    rw [PA.e_mul_conj]
    congr 2 <;> simp
  have hsupp : ∀ t : ℕ, t < J → ∀ n : ℤ, (n < 0 ∨ ((N - t : ℕ) : ℤ) ≤ n) →
      a (n + t) * (starRingEnd ℂ) (a n) = 0 := by
    intro t ht n hn
    rcases hn with hn | hn
    · rw [ha n (Or.inl hn)]; simp
    · rw [ha (n + t) (Or.inr (by push_cast [show t ≤ N by omega] at hn; omega))]; simp
  have hpos : ∀ t : ℕ, t < J →
      ‖∑ n ∈ Ico (-(J : ℤ)) (N + J), a (n + t) * (starRingEnd ℂ) (a n)‖ = I t := by
    intro t ht
    rw [weyl_sum_core (N - t) _ (hsupp t ht) _ _ (by omega) (by push_cast [show t ≤ N by omega]; omega),
      key t ht]
  have hneg : ∀ t : ℕ, t < J →
      ‖∑ n ∈ Ico (-(J : ℤ)) (N + J), a (n + -(t:ℤ)) * (starRingEnd ℂ) (a n)‖ = I t := by
    intro t ht
    have e1 := Finset.sum_Ico_add' (fun m => a m * (starRingEnd ℂ) (a (m + t)))
      (-(J : ℤ)) (N + J) (-(t:ℤ))
    have e2 : ∑ n ∈ Ico (-(J : ℤ)) (N + J), a (n + -(t:ℤ)) * (starRingEnd ℂ) (a n)
        = ∑ n ∈ Ico (-(J : ℤ)) (N + J), (fun m => a m * (starRingEnd ℂ) (a (m + t))) (n + -(t:ℤ)) := by
      refine sum_congr rfl (fun n _ => ?_)
      simp only [neg_add_cancel_right, add_neg_cancel_right]
    rw [e2, e1]
    have e3 : ∑ m ∈ Ico (-(J : ℤ) + -(t:ℤ)) (N + J + -(t:ℤ)), a m * (starRingEnd ℂ) (a (m + t))
        = (starRingEnd ℂ) (∑ m ∈ Ico (-(J : ℤ) + -(t:ℤ)) (N + J + -(t:ℤ)),
            a (m + t) * (starRingEnd ℂ) (a m)) := by
      rw [map_sum]
      refine sum_congr rfl (fun m _ => ?_)
      rw [map_mul, Complex.conj_conj, mul_comm]
    rw [e3, RCLike.norm_conj,
      weyl_sum_core (N - t) _ (hsupp t ht) _ _ (by omega) (by push_cast [show t ≤ N by omega]; omega),
      key t ht]
  have vdc := van_der_corput N J hJ a ha
  rw [← hS] at vdc
  set W : ℤ → ℝ := fun h =>
    ‖∑ n ∈ Ico (-(J : ℤ)) (N + J), a (n + h) * (starRingEnd ℂ) (a n)‖ with hW
  have hW0 : ∀ h, 0 ≤ W h := fun h => norm_nonneg _
  have hJr : (0:ℝ) < J := by exact_mod_cast hJ
  have s1 : ∑ h ∈ Ioo (-(J : ℤ)) J, (1 - |(h : ℝ)| / J) * W h ≤ ∑ h ∈ Ioo (-(J : ℤ)) J, W h := by
    refine sum_le_sum (fun h hh => ?_)
    rw [mem_Ioo] at hh
    have : |(h:ℝ)| / J ≥ 0 := by positivity
    have : (1 - |(h : ℝ)| / J) ≤ 1 := by linarith
    have : 0 ≤ 1 - |(h : ℝ)| / J := by
      rw [sub_nonneg, div_le_one hJr]
      have : |h| < (J:ℤ) := abs_lt.mpr ⟨hh.1, hh.2⟩
      exact_mod_cast this.le
    nlinarith [hW0 h]
  have s2 : ∑ h ∈ Ioo (-(J : ℤ)) J, W h ≤ 2 * ∑ t ∈ range J, I t := by
    set A := (range J).image (fun t : ℕ => (t : ℤ))
    set B := (range J).image (fun t : ℕ => -(t : ℤ))
    have hsub : Ioo (-(J : ℤ)) J ⊆ A ∪ B := by
      intro h hh
      rw [mem_Ioo] at hh
      rw [mem_union, mem_image, mem_image]
      rcases le_or_gt 0 h with h0 | h0
      · exact Or.inl ⟨h.toNat, by rw [mem_range]; omega, by omega⟩
      · exact Or.inr ⟨(-h).toNat, by rw [mem_range]; omega, by omega⟩
    have hA : ∑ h ∈ A, W h = ∑ t ∈ range J, I t := by
      rw [sum_image (fun x _ y _ hxy => by exact_mod_cast hxy)]
      refine sum_congr rfl (fun t ht => ?_)
      rw [mem_range] at ht
      exact hpos t ht
    have hB : ∑ h ∈ B, W h = ∑ t ∈ range J, I t := by
      rw [sum_image (fun x _ y _ hxy => by simpa using hxy)]
      refine sum_congr rfl (fun t ht => ?_)
      rw [mem_range] at ht
      exact hneg t ht
    calc ∑ h ∈ Ioo (-(J : ℤ)) J, W h ≤ ∑ h ∈ A ∪ B, W h :=
          sum_le_sum_of_subset_of_nonneg hsub (fun h _ _ => hW0 h)
      _ ≤ ∑ h ∈ A, W h + ∑ h ∈ B, W h := by
          rw [← sum_union_inter]
          have : 0 ≤ ∑ h ∈ A ∩ B, W h := sum_nonneg (fun h _ => hW0 h)
          linarith
      _ = 2 * ∑ t ∈ range J, I t := by rw [hA, hB]; ring
  have hfac : ((N : ℝ) + J - 1) / J ≤ 2 * N / J := by
    have : (J:ℝ) ≤ N := by exact_mod_cast hJN
    rw [div_le_div_iff_of_pos_right hJr]; linarith
  have hI0 : 0 ≤ ∑ t ∈ range J, I t := sum_nonneg (fun t _ => norm_nonneg _)
  have hfac0 : 0 ≤ ((N : ℝ) + J - 1) / J := by
    have : (1:ℝ) ≤ J := by exact_mod_cast hJ
    exact div_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) N]) hJr.le
  calc ‖∑ y ∈ range N, Spec.e (Φ y)‖ ^ 2
      ≤ ((N : ℝ) + J - 1) / J * ∑ h ∈ Ioo (-(J : ℤ)) J, (1 - |(h : ℝ)| / J) * W h := vdc
    _ ≤ ((N : ℝ) + J - 1) / J * (2 * ∑ t ∈ range J, I t) := by
        gcongr; exact s1.trans s2
    _ ≤ 2 * N / J * (2 * ∑ t ∈ range J, I t) := by gcongr
    _ = 4 * N / J * ∑ t ∈ range J, I t := by ring


lemma replace_off_guard (M : ℕ) (Φ Ψ : ℕ → ℝ) (Bad : ℕ → Prop) (Sset : Finset ℕ)
    (hΦ : ∀ y < M, ¬ Bad y → Φ y = Ψ y) (hS : ∀ y < M, Bad y → y ∈ Sset) :
    ‖∑ y ∈ range M, Spec.e (Φ y)‖
      ≤ ‖∑ y ∈ range M, Spec.e (Ψ y)‖ + 2 * (Sset.card : ℝ) := by
  have e : ∑ y ∈ range M, Spec.e (Φ y) = ∑ y ∈ range M, Spec.e (Ψ y)
      + ∑ y ∈ (range M).filter Bad, (Spec.e (Φ y) - Spec.e (Ψ y)) := by
    rw [sum_filter, ← sum_add_distrib]
    refine sum_congr rfl (fun y hy => ?_)
    rw [mem_range] at hy
    split_ifs with hb
    · ring
    · rw [hΦ y hy hb]; ring
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  refine (norm_sum_le _ _).trans ?_
  have : ∀ y ∈ (range M).filter Bad, ‖Spec.e (Φ y) - Spec.e (Ψ y)‖ ≤ 2 := by
    intro y _
    refine (norm_sub_le _ _).trans ?_
    rw [PA.e_norm, PA.e_norm]; norm_num
  refine (sum_le_sum this).trans ?_
  rw [sum_const, nsmul_eq_mul]
  have hsub : (range M).filter Bad ⊆ Sset := by
    intro y hy; rw [mem_filter, mem_range] at hy; exact hS y hy.1 hy.2
  have : (((range M).filter Bad).card : ℝ) ≤ Sset.card := by exact_mod_cast card_le_card hsub
  linarith

lemma lin_eval (P : Polynomial ℤ) (hd : P.natDegree = 1) (z : ℤ) :
    P.eval z = P.coeff 1 * z + P.coeff 0 := by
  have h := Polynomial.eq_X_add_C_of_natDegree_le_one (p := P) (by omega)
  conv_lhs => rw [h]
  simp

/-- `n(y+t) = n(y) + a k t` for the linear values (nonnegative range). -/
lemma n_shift (P : Polynomial ℤ) (hd : P.natDegree = 1) (hlead : 0 < P.leadingCoeff)
    (k x₀ y t : ℕ) (hpos : 0 ≤ P.eval ((k * (x₀ + y) : ℕ) : ℤ)) :
    (P.eval ((k * (x₀ + (y + t)) : ℕ) : ℤ)).toNat
      = (P.eval ((k * (x₀ + y) : ℕ) : ℤ)).toNat + (P.coeff 1).toNat * k * t := by
  have hlc : P.leadingCoeff = P.coeff 1 := by rw [Polynomial.leadingCoeff, hd]
  have ha : 0 < P.coeff 1 := hlc ▸ hlead
  rw [lin_eval P hd] at hpos ⊢
  rw [lin_eval P hd]
  have e : ((((P.coeff 1).toNat * k * t : ℕ)) : ℤ) = P.coeff 1 * k * t := by
    push_cast; rw [Int.toNat_of_nonneg ha.le]
  have : P.coeff 1 * ((k * (x₀ + (y + t)) : ℕ) : ℤ) + P.coeff 0
      = (P.coeff 1 * ((k * (x₀ + y) : ℕ) : ℤ) + P.coeff 0) + (((P.coeff 1).toNat * k * t : ℕ) : ℤ) := by
    rw [e]; push_cast; ring
  rw [this]
  omega

/-- `J = b^{⌊.18η⌋}`. -/
def Jη (b η : ℕ) : ℕ := b ^ (18 * η / 100)

/-- `V_top`: the least power of `b` at least `4 a K b^{⌊.22η⌋+1}` (≥ `4 a K H^{.22}`). -/
def Vtop (b a K η : ℕ) : ℕ := b ^ (Nat.clog b (4 * a * K * b ^ (22 * η / 100 + 1)))

/-- the part of `P(k(x₀+y))` below `V_top`. -/
def rlow (b : ℕ) (P : Polynomial ℤ) (K η k x₀ y : ℕ) : ℕ :=
  (P.eval ((k * (x₀ + y) : ℕ) : ℤ)).toNat % Vtop b (P.coeff 1).toNat K η



/-! ## PR "Linear polynomials", high blocks `K H^{.01} < V ≤ V_top`: the interval draw
(deterministic part). Drawing `t < Δt = ⌊ε V/(a k)⌋` gives `‖a k t / V‖ ≤ ε`; the guard at `V/L`
for these draws is `guard_count` (interval counting in `y`). -/

lemma draw_dist (a k V t : ℕ) (hak : 1 ≤ a * k) (hV : 1 ≤ V) (ε : ℝ) (hε : 0 ≤ ε)
    (ht : t ≤ ⌊ε * V / (a * k)⌋₊) : dist1 ((a * k * t : ℕ) / (V : ℝ)) ≤ ε := by
  have hak' : (0:ℝ) < (a * k : ℕ) := by exact_mod_cast hak
  have hV' : (0:ℝ) < V := by exact_mod_cast hV
  have h1 : (t:ℝ) ≤ ε * V / (a * k : ℕ) := by
    have := Nat.floor_le (by positivity : (0:ℝ) ≤ ε * V / (a * k))
    have ht' : (t:ℝ) ≤ (⌊ε * V / (a * k)⌋₊ : ℝ) := by exact_mod_cast ht
    push_cast at this ⊢; linarith
  have h2 : ((a * k * t : ℕ) : ℝ) / V ≤ ε := by
    rw [div_le_iff₀ hV']
    rw [le_div_iff₀ hak'] at h1
    push_cast at h1 ⊢; linarith
  have h3 : 0 ≤ ((a * k * t : ℕ) : ℝ) / V := by positivity
  unfold dist1
  calc |((a * k * t : ℕ) : ℝ) / V - round (((a * k * t : ℕ) : ℝ) / V)|
      ≤ |((a * k * t : ℕ) : ℝ) / V - ((0:ℤ):ℝ)| := round_le _ 0
    _ = ((a * k * t : ℕ) : ℝ) / V := by rw [Int.cast_zero, sub_zero, abs_of_nonneg h3]
    _ ≤ ε := h2

/-! ## Removing the twist: the mean inequality for an arbitrary function (PR "Linear
polynomials": "apply the mean inequality ... with `s > deg R + 1`"; generic form of
`LinearDigit.ld_main`) -/

lemma mean_poly_gen (g : ℕ → ℂ) (s : ℕ) (hs : 2 ≤ s) (L : ℕ) [NeZero L] (hL : 2 ≤ L)
    (A A' : ℕ) (hA' : (s + 1) * A' ≤ L) (Q : Polynomial ℝ) (hQ : Q.natDegree < s) :
    ‖∑ v ∈ Ico A A', g v * Spec.e (Q.eval (v : ℝ))‖
      ≤ L * ((3 + Real.log L) * gnorm s L (fun y : ZMod L => g y.val)) := by
  have hs1 : 1 ≤ s := by omega
  have hA'L : A' ≤ L := le_trans (by nlinarith) hA'
  have hre : ∑ v ∈ Ico A A', g v * Spec.e (Q.eval (v : ℝ)) =
      ∑ y : ZMod L, (if (A ≤ y.val ∧ y.val < A') then
        Spec.e (Q.eval (y.val : ℝ)) * g y.val else 0) := by
    refine Eq.trans ?_ (sum_zmod_eq_range L (fun j : ℕ => if (A ≤ j ∧ j < A') then
          Spec.e (Q.eval (j : ℝ)) * g j else 0)).symm
    rw [← Finset.sum_filter]
    have hfilt : Ico A A' = (range L).filter (fun j => A ≤ j ∧ j < A') := by
      ext j; simp only [mem_Ico, mem_filter, mem_range]; omega
    rw [hfilt]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    rw [mul_comm]
  rw [hre]
  set f : ZMod L → ℂ := fun y => g y.val with hf
  have h1 : ‖∑ y : ZMod L, (if (A ≤ y.val ∧ y.val < A') then
        Spec.e (Q.eval (y.val : ℝ)) * f y else 0)‖
      ≤ L * gnorm s L (fun y => if (A ≤ y.val ∧ y.val < A') then
        Spec.e (Q.eval (y.val : ℝ)) * f y else 0) := by
    have h := mean_le_gnorm s L hs1 (fun y => if (A ≤ y.val ∧ y.val < A') then
        Spec.e (Q.eval (y.val : ℝ)) * f y else 0)
    have hL0 : (0:ℝ) < L := by exact_mod_cast (by omega : 0 < L)
    calc _ = (L:ℝ) * ‖((L : ℂ))⁻¹ * ∑ y : ZMod L, (if (A ≤ y.val ∧ y.val < A') then
        Spec.e (Q.eval (y.val : ℝ)) * f y else 0)‖ := by
          rw [norm_mul, norm_inv, Complex.norm_natCast]; field_simp
      _ ≤ _ := by gcongr
  have h2 : gnorm s L (fun y => if (A ≤ y.val ∧ y.val < A') then
        Spec.e (Q.eval (y.val : ℝ)) * f y else 0)
      = gnorm s L (fun y => if (A ≤ y.val ∧ y.val < A') then f y else 0) := by
    unfold gnorm
    rw [gcube_poly_twist s L A' hs1 hA' (fun y => A ≤ y.val ∧ y.val < A') (fun y hy => hy.2) Q hQ f]
  obtain ⟨a, ha1, ha2⟩ := interval_fourier L hL A A' hA'L
  have h3 : (fun y : ZMod L => if (A ≤ y.val ∧ y.val < A') then f y else 0)
      = fun y => ∑ ξ ∈ (univ : Finset (ZMod L)), a ξ *
          (Spec.e ((((ξ.val : ℤ)) : ℝ) * (y.val : ℝ) / L) * f y) := by
    funext y
    have : ∑ ξ ∈ (univ : Finset (ZMod L)), a ξ *
          (Spec.e ((((ξ.val : ℤ)) : ℝ) * (y.val : ℝ) / L) * f y)
        = (∑ ξ : ZMod L, a ξ * Spec.e ((ξ.val : ℝ) * (y.val : ℝ) / L)) * f y := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun ξ _ => ?_)
      rw [Int.cast_natCast, mul_assoc]
    rw [this, ← ha1 y]
    split_ifs <;> simp
  have h4 : gnorm s L (fun y => if (A ≤ y.val ∧ y.val < A') then f y else 0)
      ≤ (3 + Real.log L) * gnorm s L f := by
    rw [h3]
    refine (gnorm_sum_le s L hs (univ : Finset (ZMod L)) a
      (fun ξ y => Spec.e ((((ξ.val : ℤ)) : ℝ) * (y.val : ℝ) / L) * f y)).trans ?_
    have : ∀ ξ : ZMod L, gnorm s L (fun y => Spec.e ((((ξ.val : ℤ)) : ℝ) * (y.val : ℝ) / L) * f y)
        = gnorm s L f := fun ξ => gnorm_char_mul s L hs (ξ.val : ℤ) f
    simp_rw [this]
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right ha2 (GCSAux.gnorm_nonneg' hs1 f)
  calc _ ≤ _ := h1
    _ ≤ _ := by rw [h2]; gcongr


/-- cyclic length `L ≥ (D+3) H` (a power of `b`). -/
def Lr (b D η : ℕ) : ℕ := b ^ Nat.clog b ((D + 3) * b ^ η)

/-- the twist-free low-digit difference phase at shift `t`. -/
noncomputable def Psi0 (b : ℕ) (P : Polynomial ℤ) (γ : ℝ) (K η k₁ k₂ x₀ t y : ℕ) : ℝ :=
  γ * ((CA.sd b (rlow b P K η k₁ x₀ y + (P.coeff 1).toNat * k₁ * t) : ℝ)
      - CA.sd b (rlow b P K η k₁ x₀ y))
    - γ * ((CA.sd b (rlow b P K η k₂ x₀ y + (P.coeff 1).toNat * k₂ * t) : ℝ)
      - CA.sd b (rlow b P K η k₂ x₀ y))

/-! ## High-digit deletion by one interval draw (PR "Linear polynomials", pair case: "delete
each block with `K H^{.01} < V ≤ V_top` by drawing `t` uniformly on the single interval
`[0, Δt)`"). A single interval draw `τ ∈ [0, Δ)` with `2 a K Δ ≤ W = B b^{-g}` shifts every
`n_i` by less than `W`, so off a guard of relative width `O(b^{-g})` at `B = b^e`
(`K H^{.01}/b < B ≤ K H^{.01}`) all digits at and above `B` (including the overflow above
`V_top`) are invariant: those blocks drop out of the cube (`PL.cube_del`). -/

/-- the split level `B = b^e`, `e = ⌊log_b K⌋ + ⌊η/100⌋`. -/
def eH (b K η : ℕ) : ℕ := Nat.log b K + η / 100

/-- guard exponent `g = ⌊η/1000⌋`. -/
def gH (η : ℕ) : ℕ := η / 1000

/-- guard width `W = b^{e-g}`. -/
def WH (b K η : ℕ) : ℕ := b ^ (eH b K η - gH η)

/-- interval draw length `Δ = ⌊W/(2aK)⌋` (`≍ H^{.009}`). -/
def ΔH (b a K η : ℕ) : ℕ := WH b K η / (2 * a * K)

/-- the low part (digits below `B = b^e`) of the shifted difference phase. -/
noncomputable def PsiLow (b : ℕ) (P : Polynomial ℤ) (γ : ℝ) (K η k₁ k₂ x₀ t y : ℕ) : ℝ :=
  γ * ((CA.sd b (((P.eval ((k₁ * (x₀ + y) : ℕ) : ℤ)).toNat + (P.coeff 1).toNat * k₁ * t)
        % b ^ eH b K η) : ℝ) - CA.sd b ((P.eval ((k₁ * (x₀ + y) : ℕ) : ℤ)).toNat % b ^ eH b K η))
    - γ * ((CA.sd b (((P.eval ((k₂ * (x₀ + y) : ℕ) : ℤ)).toNat + (P.coeff 1).toNat * k₂ * t)
        % b ^ eH b K η) : ℝ) - CA.sd b ((P.eval ((k₂ * (x₀ + y) : ℕ) : ℤ)).toNat % b ^ eH b K η))

/-- the high part (digits at and above `B`). -/
noncomputable def PsiHigh (b : ℕ) (P : Polynomial ℤ) (γ : ℝ) (K η k₁ k₂ x₀ t y : ℕ) : ℝ :=
  γ * ((CA.sd b ((rlow b P K η k₁ x₀ y + (P.coeff 1).toNat * k₁ * t) / b ^ eH b K η) : ℝ)
      - CA.sd b (rlow b P K η k₁ x₀ y / b ^ eH b K η))
    - γ * ((CA.sd b ((rlow b P K η k₂ x₀ y + (P.coeff 1).toNat * k₂ * t) / b ^ eH b K η) : ℝ)
      - CA.sd b (rlow b P K η k₂ x₀ y / b ^ eH b K η))

lemma sd_split_div (b : ℕ) (hb : 2 ≤ b) (e x : ℕ) :
    CA.sd b x = CA.sd b (x % b ^ e) + CA.sd b (x / b ^ e) := by
  have h := CA.sd_add_mul b hb e (x % b ^ e) (x / b ^ e) (Nat.mod_lt _ (by positivity))
  rw [Nat.mod_add_div] at h
  exact h

lemma sd_label_split (b : ℕ) (hb : 2 ≤ b) (n m V e : ℕ) (hBV : b ^ e ∣ V) :
    (CA.sd b (n % V + m) : ℝ) - CA.sd b (n % V)
      = ((CA.sd b ((n + m) % b ^ e) : ℝ) - CA.sd b (n % b ^ e))
        + ((CA.sd b ((n % V + m) / b ^ e) : ℝ) - CA.sd b (n % V / b ^ e)) := by
  rw [sd_split_div b hb e (n % V + m), sd_split_div b hb e (n % V)]
  have e1 : (n % V + m) % b ^ e = (n + m) % b ^ e := by
    rw [Nat.add_mod, Nat.mod_mod_of_dvd n hBV, ← Nat.add_mod]
  have e2 : n % V % b ^ e = n % b ^ e := Nat.mod_mod_of_dvd n hBV
  rw [e1, e2]; push_cast; ring

lemma psi_split (b : ℕ) (hb : 2 ≤ b) (P : Polynomial ℤ) (γ : ℝ) (K η k₁ k₂ x₀ t y : ℕ)
    (hBV : b ^ eH b K η ∣ Vtop b (P.coeff 1).toNat K η) :
    Psi0 b P γ K η k₁ k₂ x₀ t y = PsiLow b P γ K η k₁ k₂ x₀ t y + PsiHigh b P γ K η k₁ k₂ x₀ t y := by
  unfold Psi0 PsiLow PsiHigh rlow
  rw [sd_label_split b hb _ _ _ _ hBV, sd_label_split b hb _ _ _ _ hBV]
  ring

lemma eH_dvd (b : ℕ) (hb : 2 ≤ b) (a K η : ℕ) (ha : 1 ≤ a) (hK : 1 ≤ K) :
    b ^ eH b K η ∣ Vtop b a K η := by
  unfold Vtop
  refine pow_dvd_pow b ?_
  have hb1 : 1 < b := by omega
  have h1 : b ^ eH b K η ≤ K * b ^ (η / 100) := by
    rw [eH, pow_add]
    exact Nat.mul_le_mul_right _ (Nat.pow_log_le_self b (by omega))
  have h2 : K * b ^ (η / 100) ≤ 4 * a * K * b ^ (22 * η / 100 + 1) := by
    have : b ^ (η / 100) ≤ b ^ (22 * η / 100 + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    calc K * b ^ (η / 100) ≤ 1 * K * b ^ (22 * η / 100 + 1) := by
          rw [one_mul]; exact Nat.mul_le_mul_left _ this
      _ ≤ 4 * a * K * b ^ (22 * η / 100 + 1) := by
          gcongr; omega
  have h3 := Nat.le_pow_clog hb1 (4 * a * K * b ^ (22 * η / 100 + 1))
  exact (pow_le_pow_iff_right₀ hb1).mp (h1.trans (h2.trans h3))

/-- one label: off the guard at `B`, a shift of `n` by `δ < W` (either direction) leaves the
high parts of `r = n mod V_top` and `r + m` unchanged. -/
lemma high_label (B V W m δ nv nv' : ℕ) (hB : 0 < B) (hBV : B ∣ V) (hV : 0 < V) (hδ : δ < W)
    (hdir : nv' = nv + δ ∨ nv = nv' + δ)
    (G : W ≤ nv % B ∧ nv % B + W < B ∧ W ≤ (nv + m) % B ∧ (nv + m) % B + W < B) :
    nv' % V / B = nv % V / B ∧ (nv' % V + m) / B = (nv % V + m) / B := by
  obtain ⟨g1, g2, g3, g4⟩ := G
  set r := nv % V with hr
  have hrB : r % B = nv % B := Nat.mod_mod_of_dvd nv hBV
  have hrmB : (r + m) % B = (nv + m) % B := by
    rw [hr, Nat.add_mod, Nat.mod_mod_of_dvd nv hBV, ← Nat.add_mod]
  have hrV : r < V := Nat.mod_lt _ hV
  rcases hdir with h | h
  · obtain ⟨hlt, e1, e2⟩ := high_add B V r m δ W hB hBV hrV hδ (by rw [hrB]; exact g2)
      (by rw [hrmB]; exact g4)
    have hm : nv' % V = r + δ := by
      rw [h, ← Nat.mod_add_mod, ← hr, Nat.mod_eq_of_lt hlt]
    rw [hm]
    exact ⟨e1, e2⟩
  · obtain ⟨hle, e1, e2⟩ := high_sub B r m δ W hB hδ (by rw [hrB]; exact g1)
      (by rw [hrmB]; exact g3)
    have hm : nv' % V = r - δ := by
      have e3 := Nat.mod_add_div nv V
      have : nv' = (r - δ) + V * (nv / V) := by omega
      rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    rw [hm]
    exact ⟨e1, e2⟩

/-- the zone count (two-sided guard at `B`) from `guard_count`. -/
lemma zone_count (α A B W N : ℕ) (hα : 1 ≤ α) (hB : 0 < B) (hW : 2 * W ≤ B) :
    (((range N).filter (fun v => (α * v + A) % B < W ∨ B ≤ (α * v + A) % B + W)).card : ℝ)
      ≤ ((α * N / B + 2 : ℕ) : ℝ) * ((2 * W / α + 1 : ℕ) : ℝ) := by
  have hsub : (range N).filter (fun v => (α * v + A) % B < W ∨ B ≤ (α * v + A) % B + W)
      ⊆ (range N).filter (fun v => B ≤ (α * v + (A + (B - W))) % B + 2 * W) := by
    intro v hv
    rw [mem_filter] at hv ⊢
    refine ⟨hv.1, ?_⟩
    have := zone_shift (α * v + A) B W hB hW hv.2
    rwa [add_assoc] at this
  have h1 : (((range N).filter (fun v => (α * v + A) % B < W ∨ B ≤ (α * v + A) % B + W)).card : ℝ)
      ≤ (((range N).filter (fun v => B ≤ (α * v + (A + (B - W))) % B + 2 * W)).card : ℝ) := by
    exact_mod_cast card_le_card hsub
  exact h1.trans (guard_count α (A + (B - W)) B (2 * W) N hα hB)

/-- the two-sided zone at `B`. -/
def zoneP (B W x : ℕ) : Prop := x % B < W ∨ B ≤ x % B + W

lemma abs_vertex_le (K : ℕ) (h : Fin K → ℤ) (J : ℕ) (hh : ∀ i, |h i| ≤ 2 * (J : ℤ))
    (S : Fin K → Bool) : |∑ i, (if S i then h i else 0)| ≤ K * (2 * (J : ℤ)) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i, |(if S i then h i else 0)| ≤ ∑ _i : Fin K, 2 * (J : ℤ) := by
        refine sum_le_sum (fun i _ => ?_)
        split_ifs
        · exact hh i
        · rw [abs_zero]; positivity
    _ = K * (2 * (J : ℤ)) := by simp

/-- the guard count for one vertex offset `c` and one label. -/
lemma zone_piece (b : ℕ) (P : Polynomial ℤ) (hd : P.natDegree = 1) (hlead : 0 < P.leadingCoeff)
    (K k x₀ B W Y M extra : ℕ) (hB : 0 < B) (hW : 2 * W ≤ B) (hk : K ≤ k) (hk2 : k < 2 * K)
    (ha : 1 ≤ (P.coeff 1).toNat) (hpos : ∀ y, 0 ≤ P.eval ((k * (x₀ + y) : ℕ) : ℤ))
    (c : ℤ) (hc : |c| ≤ M) :
    ((((Ico (0 : ℤ) Y)).filter (fun u => 0 ≤ u + c ∧
        zoneP B W ((P.eval ((k * (x₀ + (u + c).toNat) : ℕ) : ℤ)).toNat + extra))).card : ℝ)
      ≤ (2 * (P.coeff 1).toNat * K * ((Y : ℝ) + M) / B + 2)
          * (2 * W / ((P.coeff 1).toNat * K) + 1) := by
  set a := (P.coeff 1).toNat with ha_def
  have hk1 : 1 ≤ k := by omega
  have hK1 : 1 ≤ K := by omega
  set A := (P.eval ((k * (x₀ + 0) : ℕ) : ℤ)).toNat with hA
  have hn : ∀ v : ℕ, (P.eval ((k * (x₀ + v) : ℕ) : ℤ)).toNat = a * k * v + A := by
    intro v
    have := n_shift P hd hlead k x₀ 0 v (hpos 0)
    rw [zero_add] at this
    rw [this, hA]; ring
  have hsub : ∀ u ∈ (Ico (0 : ℤ) Y).filter (fun u => 0 ≤ u + c ∧
        zoneP B W ((P.eval ((k * (x₀ + (u + c).toNat) : ℕ) : ℤ)).toNat + extra)),
      (u + c).toNat ∈ (range (Y + M)).filter
        (fun v => (a * k * v + (A + extra)) % B < W ∨ B ≤ (a * k * v + (A + extra)) % B + W) := by
    intro u hu
    rw [mem_filter, mem_Ico] at hu
    rw [mem_filter, mem_range]
    have hcM : c ≤ M := le_trans (le_abs_self c) hc
    refine ⟨by omega, ?_⟩
    have := hu.2.2
    unfold zoneP at this
    rwa [hn, add_assoc] at this
  have hinj : Set.InjOn (fun u : ℤ => (u + c).toNat) ↑((Ico (0 : ℤ) Y).filter (fun u => 0 ≤ u + c ∧
        zoneP B W ((P.eval ((k * (x₀ + (u + c).toNat) : ℕ) : ℤ)).toNat + extra))) := by
    intro u hu u' hu' huu
    rw [Finset.mem_coe, mem_filter] at hu hu'
    simp only at huu
    omega
  have hcard := card_le_card_of_injOn (fun u : ℤ => (u + c).toNat) hsub hinj
  have h1 : ((((Ico (0 : ℤ) Y)).filter (fun u => 0 ≤ u + c ∧
        zoneP B W ((P.eval ((k * (x₀ + (u + c).toNat) : ℕ) : ℤ)).toNat + extra))).card : ℝ)
      ≤ (((range (Y + M)).filter
        (fun v => (a * k * v + (A + extra)) % B < W ∨ B ≤ (a * k * v + (A + extra)) % B + W)).card
          : ℝ) := by exact_mod_cast hcard
  have hak : 1 ≤ a * k := Nat.one_le_iff_ne_zero.mpr (by positivity)
  refine h1.trans ((zone_count (a * k) (A + extra) B W (Y + M) hak hB hW).trans ?_)
  have hBr : (0 : ℝ) < B := by exact_mod_cast hB
  have haK : (0 : ℝ) < (a : ℝ) * K := by
    have : (1 : ℝ) ≤ a := by exact_mod_cast ha
    have : (1 : ℝ) ≤ K := by exact_mod_cast hK1
    positivity
  have hakr : (a : ℝ) * K ≤ ((a * k : ℕ) : ℝ) := by
    push_cast; exact mul_le_mul_of_nonneg_left (by exact_mod_cast hk) (by positivity)
  have hakr2 : ((a * k : ℕ) : ℝ) ≤ 2 * (a : ℝ) * K := by
    have : (k : ℝ) ≤ 2 * K := by exact_mod_cast hk2.le
    push_cast; nlinarith [(by positivity : (0 : ℝ) ≤ a)]
  have f1 : ((a * k * (Y + M) / B + 2 : ℕ) : ℝ) ≤ 2 * (a : ℝ) * K * ((Y : ℝ) + M) / B + 2 := by
    push_cast
    have := Nat.cast_div_le (α := ℝ) (m := a * k * (Y + M)) (n := B)
    push_cast at this
    have h2 : (a : ℝ) * k * ((Y : ℝ) + M) / B ≤ 2 * (a : ℝ) * K * ((Y : ℝ) + M) / B := by
      have hYM : (0 : ℝ) ≤ (Y : ℝ) + M := by positivity
      have : (a : ℝ) * k ≤ 2 * (a : ℝ) * K := by push_cast at hakr2; linarith
      gcongr
    linarith
  have f2 : ((2 * W / (a * k) + 1 : ℕ) : ℝ) ≤ 2 * W / ((a : ℝ) * K) + 1 := by
    have := Nat.cast_div_le (α := ℝ) (m := 2 * W) (n := a * k)
    have h3 : ((2 * W : ℕ) : ℝ) / ((a * k : ℕ) : ℝ) ≤ 2 * W / ((a : ℝ) * K) := by
      push_cast
      exact div_le_div_of_nonneg_left (by positivity) haK (by push_cast at hakr; exact hakr)
    push_cast at this h3 ⊢
    linarith
  have f10 : (0 : ℝ) ≤ ((a * k * (Y + M) / B + 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  have f20 : (0 : ℝ) ≤ ((2 * W / (a * k) + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  exact mul_le_mul f1 f2 f20 (by positivity)

/-- the guard predicate at one vertex `w` (both labels, base and shifted point). -/
def GVert (b : ℕ) (P : Polynomial ℤ) (K η k₁ k₂ x₀ t : ℕ) (h0 : ℤ) (w : ℤ) : Prop :=
  0 ≤ w ∧ 0 ≤ w + h0 ∧
  ¬ zoneP (b ^ eH b K η) (WH b K η) ((P.eval ((k₁ * (x₀ + w.toNat) : ℕ) : ℤ)).toNat) ∧
  ¬ zoneP (b ^ eH b K η) (WH b K η)
    ((P.eval ((k₁ * (x₀ + w.toNat) : ℕ) : ℤ)).toNat + (P.coeff 1).toNat * k₁ * t) ∧
  ¬ zoneP (b ^ eH b K η) (WH b K η) ((P.eval ((k₂ * (x₀ + w.toNat) : ℕ) : ℤ)).toNat) ∧
  ¬ zoneP (b ^ eH b K η) (WH b K η)
    ((P.eval ((k₂ * (x₀ + w.toNat) : ℕ) : ℤ)).toNat + (P.coeff 1).toNat * k₂ * t)

/-- HIGH DELETION (PROVED): the interval direction `h 0` (`|h 0| < Δ`) deletes all digits at and
above `B = b^e` from the `y`-cube average, at the cost of the guard count. -/
theorem high_delete (b : ℕ) (hb : 2 ≤ b) (P : Polynomial ℤ) (hd : P.natDegree = 1)
    (hlead : 0 < P.leadingCoeff) (γ : ℝ) (K η k₁ k₂ x₀ t K'' J Y : ℕ) (hY : 1 ≤ Y)
    (hk₁ : K ≤ k₁) (hk₁' : k₁ < 2 * K) (hk₂ : K ≤ k₂) (hk₂' : k₂ < 2 * K)
    (hpos : ∀ k, 1 ≤ k → ∀ y, 0 ≤ P.eval ((k * (x₀ + y) : ℕ) : ℤ))
    (hW2 : 2 * WH b K η ≤ b ^ eH b K η)
    (h : Fin (K'' + 1) → ℤ) (hh : ∀ i, |h i| ≤ 2 * (J : ℤ))
    (hh0 : |h 0| < (ΔH b (P.coeff 1).toNat K η : ℤ)) :
    ‖avg Y (Int.claim_block_deletion_cube (K'' + 1) h
        (fun u : ℤ => Spec.e (Psi0 b P γ K η k₁ k₂ x₀ t u.toNat)))‖ ≤
      ‖avg Y (Int.claim_block_deletion_cube (K'' + 1) h
        (fun u : ℤ => Spec.e (PsiLow b P γ K η k₁ k₂ x₀ t u.toNat)))‖
      + 2 * ((2 : ℝ) ^ (K'' + 1) * (2 * ((2 * (K'' + 2) * J : ℕ) : ℝ) + 4 *
          ((2 * (P.coeff 1).toNat * K * ((Y : ℝ) + ((2 * (K'' + 2) * J : ℕ) : ℝ)) / b ^ eH b K η + 2)
            * (2 * WH b K η / ((P.coeff 1).toNat * K) + 1)))) / Y := by
  set a := (P.coeff 1).toNat with ha_def
  set B := b ^ eH b K η with hBdef
  set W := WH b K η with hWdef
  set Δ := ΔH b a K η with hΔdef
  set V := Vtop b a K η with hVdef
  set M := 2 * (K'' + 2) * J with hMdef
  have hlc : P.leadingCoeff = P.coeff 1 := by rw [Polynomial.leadingCoeff, hd]
  have ha : 1 ≤ a := by have := hlead; rw [hlc] at this; rw [ha_def]; omega
  have hK1 : 1 ≤ K := by
    by_contra hK0
    have : K = 0 := by omega
    omega
  have hB : 0 < B := by rw [hBdef]; positivity
  have hV : 0 < V := by rw [hVdef, Vtop]; positivity
  have hBV : B ∣ V := eH_dvd b hb a K η ha hK1
  have hΔW : 2 * a * K * Δ ≤ W := by
    rw [hΔdef, ΔH, mul_comm]; exact Nat.div_mul_le_self _ _
  -- split the phase
  have hfun : (fun u : ℤ => Spec.e (Psi0 b P γ K η k₁ k₂ x₀ t u.toNat)) =
      fun u : ℤ => Spec.e (PsiLow b P γ K η k₁ k₂ x₀ t u.toNat) *
        Spec.e (PsiHigh b P γ K η k₁ k₂ x₀ t u.toNat) := by
    funext u
    rw [psi_split b hb P γ K η k₁ k₂ x₀ t u.toNat hBV, CA.e_add]
  rw [hfun]
  set c : (Fin (K'' + 1) → Bool) → ℤ := fun S => ∑ i, (if S i then h i else 0) with hc
  set Bad : ℤ → Prop := fun u => ∃ S : Fin (K'' + 1) → Bool, S 0 = false ∧
    ¬ GVert b P K η k₁ k₂ x₀ t (h 0) (u + c S) with hBad
  -- invariance off the bad set
  have hinv : ∀ u, ¬ Bad u → ∀ S : Fin (K'' + 1) → Bool, S 0 = false →
      Spec.e (PsiHigh b P γ K η k₁ k₂ x₀ t (u + (∑ i, if S i then h i else 0) + h 0).toNat)
        = Spec.e (PsiHigh b P γ K η k₁ k₂ x₀ t (u + ∑ i, if S i then h i else 0).toNat) := by
    intro u hu S hS
    have hG : GVert b P K η k₁ k₂ x₀ t (h 0) (u + c S) := by
      by_contra hn; exact hu ⟨S, hS, hn⟩
    obtain ⟨hw0, hwh, z1, z1', z2, z2'⟩ := hG
    set w := u + c S with hw
    set v := w.toNat with hv
    set v' := (w + h 0).toNat with hv'
    set δ₀ := (h 0).natAbs with hδ₀
    have hdir : v' = v + δ₀ ∨ v = v' + δ₀ := by
      rcases le_or_gt 0 (h 0) with h0 | h0
      · left; omega
      · right; omega
    have hδΔ : δ₀ < Δ := by
      have : ((h 0).natAbs : ℤ) = |h 0| := Int.natCast_natAbs (h 0)
      omega
    have lab : ∀ k, K ≤ k → k < 2 * K →
        ¬ zoneP B W ((P.eval ((k * (x₀ + v) : ℕ) : ℤ)).toNat) →
        ¬ zoneP B W ((P.eval ((k * (x₀ + v) : ℕ) : ℤ)).toNat + a * k * t) →
        rlow b P K η k x₀ v' / B = rlow b P K η k x₀ v / B ∧
        (rlow b P K η k x₀ v' + a * k * t) / B = (rlow b P K η k x₀ v + a * k * t) / B := by
      intro k hk hk' n1 n2
      have hk1 : 1 ≤ k := by omega
      have hδ : a * k * δ₀ < W := by
        have h1 : a * k * δ₀ < a * k * Δ := Nat.mul_lt_mul_of_pos_left hδΔ (by positivity)
        have h2 : a * k * Δ ≤ 2 * a * K * Δ := by
          apply Nat.mul_le_mul_right
          nlinarith
        omega
      have hdir' : (P.eval ((k * (x₀ + v') : ℕ) : ℤ)).toNat
            = (P.eval ((k * (x₀ + v) : ℕ) : ℤ)).toNat + a * k * δ₀ ∨
          (P.eval ((k * (x₀ + v) : ℕ) : ℤ)).toNat
            = (P.eval ((k * (x₀ + v') : ℕ) : ℤ)).toNat + a * k * δ₀ := by
        rcases hdir with e | e
        · left; rw [e]; exact n_shift P hd hlead k x₀ v δ₀ (hpos k hk1 v)
        · right; rw [e]; exact n_shift P hd hlead k x₀ v' δ₀ (hpos k hk1 v')
      unfold zoneP at n1 n2
      exact high_label B V W (a * k * t) (a * k * δ₀) _ _ hB hBV hV hδ hdir'
        ⟨by omega, by omega, by omega, by omega⟩
    obtain ⟨e1, e2⟩ := lab k₁ hk₁ hk₁' z1 z1'
    obtain ⟨e3, e4⟩ := lab k₂ hk₂ hk₂' z2 z2'
    show Spec.e (PsiHigh b P γ K η k₁ k₂ x₀ t v') = Spec.e (PsiHigh b P γ K η k₁ k₂ x₀ t v)
    unfold PsiHigh
    rw [e1, e2, e3, e4]
  have hdel := cube_del K'' h (fun u : ℤ => Spec.e (PsiLow b P γ K η k₁ k₂ x₀ t u.toNat))
    (fun u : ℤ => Spec.e (PsiHigh b P γ K η k₁ k₂ x₀ t u.toNat)) (fun u => PA.e_norm _)
    (fun u => PA.e_norm _) Y hY Bad hinv
  refine hdel.trans (add_le_add le_rfl ?_)
  have hYr : (0 : ℝ) < Y := by exact_mod_cast hY
  rw [div_le_div_iff_of_pos_right hYr]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  -- counting the bad set
  set Zc : ℝ := (2 * (a : ℝ) * K * ((Y : ℝ) + (M : ℝ)) / B + 2) * (2 * W / ((a : ℝ) * K) + 1)
    with hZc
  have hcS : ∀ S, |c S| ≤ (K'' + 1) * (2 * (J : ℤ)) := fun S => by
    have := abs_vertex_le (K'' + 1) h J hh S
    simpa [hc] using this
  have hper : ∀ S : Fin (K'' + 1) → Bool,
      (((Ico (0 : ℤ) Y).filter (fun u => ¬ GVert b P K η k₁ k₂ x₀ t (h 0) (u + c S))).card : ℝ)
        ≤ 2 * (M : ℝ) + 4 * Zc := by
    intro S
    have hcM : |c S| ≤ (M : ℤ) := by
      have := hcS S
      have : (M : ℤ) = 2 * (K'' + 2) * J := by rw [hMdef]; push_cast; ring
      nlinarith [abs_nonneg (h 0)]
    have hchM : |c S + h 0| ≤ (M : ℤ) := by
      have h1 := hcS S
      have h2 := hh 0
      have h3 := abs_add_le (c S) (h 0)
      have : (M : ℤ) = 2 * (K'' + 2) * J := by rw [hMdef]; push_cast; ring
      nlinarith
    set F := (Ico (0 : ℤ) Y) with hF
    have hcover : F.filter (fun u => ¬ GVert b P K η k₁ k₂ x₀ t (h 0) (u + c S)) ⊆
        ((F.filter (fun u => u + c S < 0) ∪ F.filter (fun u => u + c S + h 0 < 0)) ∪
         (F.filter (fun u => 0 ≤ u + c S ∧ zoneP B W
            ((P.eval ((k₁ * (x₀ + (u + c S).toNat) : ℕ) : ℤ)).toNat + 0)) ∪
          F.filter (fun u => 0 ≤ u + c S ∧ zoneP B W
            ((P.eval ((k₁ * (x₀ + (u + c S).toNat) : ℕ) : ℤ)).toNat + a * k₁ * t)))) ∪
        (F.filter (fun u => 0 ≤ u + c S ∧ zoneP B W
            ((P.eval ((k₂ * (x₀ + (u + c S).toNat) : ℕ) : ℤ)).toNat + 0)) ∪
          F.filter (fun u => 0 ≤ u + c S ∧ zoneP B W
            ((P.eval ((k₂ * (x₀ + (u + c S).toNat) : ℕ) : ℤ)).toNat + a * k₂ * t))) := by
      intro u hu
      rw [mem_filter] at hu
      obtain ⟨huF, hn⟩ := hu
      simp only [mem_union, mem_filter]
      by_cases h1 : u + c S < 0
      · exact Or.inl (Or.inl (Or.inl ⟨huF, h1⟩))
      by_cases h2 : u + c S + h 0 < 0
      · exact Or.inl (Or.inl (Or.inr ⟨huF, h2⟩))
      have h1' : 0 ≤ u + c S := by omega
      have h2' : 0 ≤ u + c S + h 0 := by omega
      by_cases y1 : zoneP B W ((P.eval ((k₁ * (x₀ + (u + c S).toNat) : ℕ) : ℤ)).toNat + 0)
      · exact Or.inl (Or.inr (Or.inl ⟨huF, h1', y1⟩))
      by_cases y2 : zoneP B W ((P.eval ((k₁ * (x₀ + (u + c S).toNat) : ℕ) : ℤ)).toNat + a * k₁ * t)
      · exact Or.inl (Or.inr (Or.inr ⟨huF, h1', y2⟩))
      by_cases y3 : zoneP B W ((P.eval ((k₂ * (x₀ + (u + c S).toNat) : ℕ) : ℤ)).toNat + 0)
      · exact Or.inr (Or.inl ⟨huF, h1', y3⟩)
      by_cases y4 : zoneP B W ((P.eval ((k₂ * (x₀ + (u + c S).toNat) : ℕ) : ℤ)).toNat + a * k₂ * t)
      · exact Or.inr (Or.inr ⟨huF, h1', y4⟩)
      exact absurd ⟨h1', h2', y1, y2, y3, y4⟩ hn
    have hc1 := card_le_card hcover
    have hc2 := (hc1.trans (card_union_le _ _)).trans (add_le_add (card_union_le _ _)
      (le_refl _))
    have hc3 := hc2.trans (add_le_add (add_le_add (card_union_le _ _) (card_union_le _ _))
      (card_union_le _ _))
    have hA1 : ((F.filter (fun u => u + c S < 0)).card : ℝ) ≤ M := by
      have hs : F.filter (fun u => u + c S < 0) ⊆ Ico (0 : ℤ) M := by
        intro u hu
        rw [mem_filter, hF, mem_Ico] at hu
        rw [mem_Ico]
        have := neg_abs_le (c S)
        omega
      have := card_le_card hs
      rw [Int.card_Ico, sub_zero, Int.toNat_natCast] at this
      exact_mod_cast this
    have hA2 : ((F.filter (fun u => u + c S + h 0 < 0)).card : ℝ) ≤ M := by
      have hs : F.filter (fun u => u + c S + h 0 < 0) ⊆ Ico (0 : ℤ) M := by
        intro u hu
        rw [mem_filter, hF, mem_Ico] at hu
        rw [mem_Ico]
        have := neg_abs_le (c S + h 0)
        omega
      have := card_le_card hs
      rw [Int.card_Ico, sub_zero, Int.toNat_natCast] at this
      exact_mod_cast this
    have hZ : ∀ k, K ≤ k → k < 2 * K → ∀ extra : ℕ,
        ((F.filter (fun u => 0 ≤ u + c S ∧ zoneP B W
            ((P.eval ((k * (x₀ + (u + c S).toNat) : ℕ) : ℤ)).toNat + extra))).card : ℝ) ≤ Zc :=
      fun k hk hk' extra => zone_piece b P hd hlead K k x₀ B W Y M extra hB hW2 hk hk' ha
        (hpos k (by omega)) (c S) hcM
    have hc3r : (((Ico (0 : ℤ) Y).filter
        (fun u => ¬ GVert b P K η k₁ k₂ x₀ t (h 0) (u + c S))).card : ℝ) ≤
        ((F.filter (fun u => u + c S < 0)).card : ℝ) +
        ((F.filter (fun u => u + c S + h 0 < 0)).card : ℝ) +
        (((F.filter (fun u => 0 ≤ u + c S ∧ zoneP B W
            ((P.eval ((k₁ * (x₀ + (u + c S).toNat) : ℕ) : ℤ)).toNat + 0))).card : ℝ) +
         ((F.filter (fun u => 0 ≤ u + c S ∧ zoneP B W
            ((P.eval ((k₁ * (x₀ + (u + c S).toNat) : ℕ) : ℤ)).toNat + a * k₁ * t))).card : ℝ)) +
        (((F.filter (fun u => 0 ≤ u + c S ∧ zoneP B W
            ((P.eval ((k₂ * (x₀ + (u + c S).toNat) : ℕ) : ℤ)).toNat + 0))).card : ℝ) +
         ((F.filter (fun u => 0 ≤ u + c S ∧ zoneP B W
            ((P.eval ((k₂ * (x₀ + (u + c S).toNat) : ℕ) : ℤ)).toNat + a * k₂ * t))).card : ℝ)) := by
      exact_mod_cast hc3
    have z1 := hZ k₁ hk₁ hk₁' 0
    have z2 := hZ k₁ hk₁ hk₁' (a * k₁ * t)
    have z3 := hZ k₂ hk₂ hk₂' 0
    have z4 := hZ k₂ hk₂ hk₂' (a * k₂ * t)
    linarith
  have hBadsub : (Ico (0 : ℤ) Y).filter Bad ⊆ (univ : Finset (Fin (K'' + 1) → Bool)).biUnion
      (fun S => (Ico (0 : ℤ) Y).filter (fun u => ¬ GVert b P K η k₁ k₂ x₀ t (h 0) (u + c S))) := by
    intro u hu
    rw [mem_filter] at hu
    obtain ⟨huI, S, _, hS⟩ := hu
    rw [mem_biUnion]
    exact ⟨S, mem_univ _, by rw [mem_filter]; exact ⟨huI, hS⟩⟩
  have hb1 := (card_le_card hBadsub).trans card_biUnion_le
  have hb2 : (((Ico (0 : ℤ) Y).filter Bad).card : ℝ) ≤ ∑ S : Fin (K'' + 1) → Bool,
      (((Ico (0 : ℤ) Y).filter (fun u => ¬ GVert b P K η k₁ k₂ x₀ t (h 0) (u + c S))).card : ℝ) := by
    exact_mod_cast hb1
  refine hb2.trans ((sum_le_sum (fun S _ => hper S)).trans (le_of_eq ?_))
  rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul,
    hZc, hMdef, hBdef, hWdef, ha_def]
  push_cast
  ring

/-- the guard cost of `high_delete` is `O(b^{-g})`, `g = ⌊η/1000⌋`. -/
lemma eps_bound (b a K η K'' Y : ℕ) (hb : 2 ≤ b) (ha : 1 ≤ a) (hK : 1 ≤ K) (hη : 1000 ≤ η)
    (hY1 : ((b ^ η : ℕ) : ℝ) ≤ 2 * Y) (hY2 : (Y : ℝ) ≤ ((b ^ η : ℕ) : ℝ)) :
    2 * ((2 : ℝ) ^ (K'' + 1) * (2 * ((2 * (K'' + 2) * Jη b η : ℕ) : ℝ) + 4 *
          ((2 * a * K * ((Y : ℝ) + ((2 * (K'' + 2) * Jη b η : ℕ) : ℝ)) / b ^ eH b K η + 2)
            * (2 * WH b K η / (a * K) + 1)))) / Y
      ≤ 2 ^ (K'' + 3) * (4 * ((K'' : ℝ) + 2) + 4 * ((4 + 2 * a * b) * (2 * (K'' : ℝ) + 5) + 6))
        * (((b : ℝ) ^ gH η)⁻¹) := by
  set g := gH η with hg
  set e := eH b K η with he
  set J := Jη b η with hJ
  have hb1 : 1 < b := by omega
  have hbr : (1 : ℝ) < b := by exact_mod_cast hb1
  have hb0 : (0 : ℝ) < b := by linarith
  -- natural-number facts
  have n1 : J * b ^ g ≤ b ^ η := by
    rw [hJ, Jη, hg, gH, ← pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega)
  have n2 : b ^ (η / 100) * b ^ g ≤ b ^ η := by
    rw [hg, gH, ← pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega)
  have n3 : b ^ g ≤ b ^ (η / 100) := by
    rw [hg, gH]; exact Nat.pow_le_pow_right (by omega) (by omega)
  have n4 : WH b K η * b ^ g = b ^ e := by
    rw [WH, ← he, ← hg, ← pow_add]; congr 1
    rw [he, eH, hg, gH]; omega
  have n5 : K * b ^ (η / 100) ≤ b * b ^ e := by
    have := Nat.lt_pow_succ_log_self hb1 K
    calc K * b ^ (η / 100) ≤ b ^ (Nat.log b K + 1) * b ^ (η / 100) :=
          Nat.mul_le_mul_right _ this.le
      _ = b * b ^ e := by rw [he, eH, pow_succ, pow_add]; ring
  have n6 : b ^ e ≤ K * b ^ (η / 100) := by
    rw [he, eH, pow_add]
    exact Nat.mul_le_mul_right _ (Nat.pow_log_le_self b (by omega))
  have n7 : 1 ≤ b ^ g := Nat.one_le_pow _ _ (by omega)
  -- real versions
  set Hh : ℝ := ((b ^ η : ℕ) : ℝ) with hHh
  set x : ℝ := (b : ℝ) ^ g with hx
  set p : ℝ := (b : ℝ) ^ (η / 100) with hp
  set Br : ℝ := (b : ℝ) ^ e with hBr
  set Wr : ℝ := ((WH b K η : ℕ) : ℝ) with hWr
  have r1 : (J : ℝ) * x ≤ Hh := by rw [hHh, hx]; exact_mod_cast n1
  have r2 : p * x ≤ Hh := by rw [hHh, hx, hp]; exact_mod_cast n2
  have r3 : x ≤ p := by rw [hx, hp]; exact_mod_cast n3
  have r4 : Wr * x = Br := by rw [hWr, hx, hBr]; exact_mod_cast n4
  have r5 : (K : ℝ) * p ≤ b * Br := by rw [hp, hBr]; exact_mod_cast n5
  have r6 : Br ≤ (K : ℝ) * p := by rw [hp, hBr]; exact_mod_cast n6
  have r7 : (1 : ℝ) ≤ x := by rw [hx]; exact_mod_cast n7
  have hx0 : 0 < x := by linarith
  have hp0 : 0 < p := by linarith
  have hBr0 : 0 < Br := by rw [hBr]; positivity
  have hpH : p ≤ Hh := by nlinarith
  have hJH : (J : ℝ) ≤ Hh := by nlinarith
  have hxH : x ≤ Hh := le_trans r3 hpH
  have hY0 : (0 : ℝ) < Y := by
    have : (1 : ℝ) ≤ Hh := by rw [hHh]; exact_mod_cast Nat.one_le_pow _ _ (by omega)
    linarith
  have har : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have haK : (0 : ℝ) < (a : ℝ) * K := by positivity
  set Mr : ℝ := ((2 * (K'' + 2) * J : ℕ) : ℝ) with hMr
  have hMr' : Mr = 2 * ((K'' : ℝ) + 2) * J := by rw [hMr]; push_cast; ring
  have hM0 : 0 ≤ Mr := by rw [hMr]; positivity
  have hMH : Mr ≤ 2 * ((K'' : ℝ) + 2) * Hh := by
    rw [hMr']; have : (0 : ℝ) ≤ 2 * ((K'' : ℝ) + 2) := by positivity
    exact mul_le_mul_of_nonneg_left hJH this
  have hMx : Mr * x ≤ 2 * ((K'' : ℝ) + 2) * Hh := by
    rw [hMr']; have : (0 : ℝ) ≤ 2 * ((K'' : ℝ) + 2) := by positivity
    nlinarith
  set A : ℝ := 2 * (a : ℝ) * K * ((Y : ℝ) + Mr) / Br with hA
  set Bq : ℝ := 2 * Wr / ((a : ℝ) * K) with hBq
  have hYM0 : 0 ≤ (Y : ℝ) + Mr := by positivity
  have hWr0 : Wr ≠ 0 := by
    intro h0; rw [h0, zero_mul] at r4; linarith
  have hABq : A * Bq * x = 4 * ((Y : ℝ) + Mr) := by
    rw [hA, hBq, ← r4]; field_simp; ring
  have hAx : A * x ≤ 2 * a * b * ((Y : ℝ) + Mr) := by
    rw [hA, div_mul_eq_mul_div, div_le_iff₀ hBr0]
    -- 2aK(Y+M) x ≤ 2ab(Y+M) Br  ⟸  K x ≤ K p ≤ b Br
    have hKx : (K : ℝ) * x ≤ b * Br := le_trans (mul_le_mul_of_nonneg_left r3 (by positivity)) r5
    have h2 : (0 : ℝ) ≤ 2 * a * ((Y : ℝ) + Mr) := by positivity
    nlinarith
  have hBqx : 2 * Bq * x ≤ 4 * Hh := by
    rw [hBq]
    have : 2 * (2 * Wr / ((a : ℝ) * K)) * x = 4 * Br / ((a : ℝ) * K) := by
      rw [← r4]; field_simp; ring
    rw [this, div_le_iff₀ haK]
    have : Br ≤ (a : ℝ) * K * Hh := by
      calc Br ≤ (K : ℝ) * p := r6
        _ ≤ (a : ℝ) * K * Hh := by nlinarith
    linarith
  have hZx : (A + 2) * (Bq + 1) * x ≤ (4 + 2 * a * b) * ((Y : ℝ) + Mr) + 6 * Hh := by
    have e : (A + 2) * (Bq + 1) * x = A * Bq * x + A * x + 2 * Bq * x + 2 * x := by ring
    rw [e, hABq]; linarith
  have hYM : (Y : ℝ) + Mr ≤ (2 * (K'' : ℝ) + 5) * Hh := by linarith
  set Q : ℝ := 4 * ((K'' : ℝ) + 2) + 4 * ((4 + 2 * a * b) * (2 * (K'' : ℝ) + 5) + 6) with hQ
  have hinner : (2 * Mr + 4 * ((A + 2) * (Bq + 1))) * x ≤ Q * Hh := by
    have e : (2 * Mr + 4 * ((A + 2) * (Bq + 1))) * x = 2 * (Mr * x) + 4 * ((A + 2) * (Bq + 1) * x) := by
      ring
    rw [e, hQ]
    have h4ab : (0 : ℝ) ≤ 4 + 2 * a * b := by positivity
    have := mul_le_mul_of_nonneg_left hYM h4ab
    linarith
  have h2K : (0 : ℝ) < 2 ^ (K'' + 1) := by positivity
  rw [div_le_iff₀ hY0]
  have hgoal : 2 * ((2 : ℝ) ^ (K'' + 1) * (2 * Mr + 4 * ((A + 2) * (Bq + 1)))) * x
      ≤ 2 ^ (K'' + 3) * Q * Y := by
    have e : 2 * ((2 : ℝ) ^ (K'' + 1) * (2 * Mr + 4 * ((A + 2) * (Bq + 1)))) * x
        = 2 * 2 ^ (K'' + 1) * ((2 * Mr + 4 * ((A + 2) * (Bq + 1))) * x) := by ring
    rw [e]
    have hQ0 : 0 ≤ Q := by rw [hQ]; positivity
    calc 2 * 2 ^ (K'' + 1) * ((2 * Mr + 4 * ((A + 2) * (Bq + 1))) * x)
        ≤ 2 * 2 ^ (K'' + 1) * (Q * Hh) := by gcongr
      _ ≤ 2 * 2 ^ (K'' + 1) * (Q * (2 * Y)) := by gcongr
      _ = 2 ^ (K'' + 3) * Q * Y := by ring
  have hxinv : x * x⁻¹ = 1 := mul_inv_cancel₀ hx0.ne'
  calc 2 * ((2 : ℝ) ^ (K'' + 1) * (2 * Mr + 4 * ((A + 2) * (Bq + 1))))
      = 2 * ((2 : ℝ) ^ (K'' + 1) * (2 * Mr + 4 * ((A + 2) * (Bq + 1)))) * x * x⁻¹ := by
        rw [mul_assoc _ x, hxinv, mul_one]
    _ ≤ 2 ^ (K'' + 3) * Q * Y * x⁻¹ := by gcongr
    _ = 2 ^ (K'' + 3) * Q * x⁻¹ * Y := by ring

/-! ## Low blocks: deletion of all blocks except the retained one (PR "Linear polynomials", pair
case; INT §8 with `Y ← H`): bottom block by draws in multiples of `V₀ = b^{v₀}` (exact), every other
block `[b^{p}, b^{v})` of either label by a draw with `a k_i τ ≡ D (mod b^v)`, `|D| < b^{p-s}`
(the PR's `‖a k_i τ / V‖ ≤ L^{-1-ρ}/10`, `s ≍ ρ log_b L`), off a guard at `b^p` of relative width
`O(b^{-s})` counted by Erdős–Turán with the good-pair test `T1`. -/

/-- the bottom endpoint `v₀ = ⌊η/100⌋ + 1` (`V₀ ≥ H^{.01}`). -/
def v0L (η : ℕ) : ℕ := η / 100 + 1

/-- the predecessor of `v` among the endpoints `E` (`0` for the lowest). -/
def prevE (E : Finset ℕ) (v : ℕ) : ℕ := (E.filter (· < v)).sup id

/-- the block factor of label `lab` (`true`: `+γ`, `k₁`; `false`: `-γ`, `k₂`) for the block ending
at `b^v`: digits `[prevE E v, v)` of `n(z)` and of `n(z) + a k t`. -/
noncomputable def phiB (b : ℕ) (P : Polynomial ℤ) (γ : ℝ) (x₀ t : ℕ) (E : Finset ℕ) (lab : Bool)
    (k v : ℕ) (z : ℤ) : ℂ :=
  Spec.e ((if lab then γ else -γ) *
    ((CA.sd b (((P.eval ((k * (x₀ + z.toNat) : ℕ) : ℤ)).toNat + (P.coeff 1).toNat * k * t)
        % b ^ v / b ^ prevE E v) : ℝ)
      - CA.sd b ((P.eval ((k * (x₀ + z.toNat) : ℕ) : ℤ)).toNat % b ^ v / b ^ prevE E v)))

lemma sd_blocks (b : ℕ) (hb : 2 ≤ b) (E : Finset ℕ) (n : ℕ) :
    (CA.sd b (n % b ^ (E.sup id)) : ℝ) = ∑ v ∈ E, (CA.sd b (n % b ^ v / b ^ prevE E v) : ℝ) := by
  have h := Int.claim_block_deletion_blocks b hb n E
  unfold CA.sd prevE
  exact_mod_cast h.symm

/-- the low phase factors into the block factors of both labels. -/
lemma low_factor (b : ℕ) (hb : 2 ≤ b) (P : Polynomial ℤ) (γ : ℝ) (K η k₁ k₂ x₀ t : ℕ)
    (E : Finset ℕ) (hE : E.sup id = eH b K η) (z : ℤ) :
    Spec.e (PsiLow b P γ K η k₁ k₂ x₀ t z.toNat) =
      (∏ v ∈ E, phiB b P γ x₀ t E true k₁ v z) * ∏ v ∈ E, phiB b P γ x₀ t E false k₂ v z := by
  unfold PsiLow phiB
  rw [← CA.e_sum, ← CA.e_sum, ← CA.e_add]
  congr 1
  rw [← hE, sd_blocks b hb E, sd_blocks b hb E, sd_blocks b hb E, sd_blocks b hb E]
  simp only [if_true, Bool.false_eq_true, if_false]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl (fun v _ => ?_)
  ring

/-- the deleted block labels: label 2 (`false`) all blocks, label 1 (`true`) all but `w`. -/
def delSet (E : Finset ℕ) (w : ℕ) : Finset (Bool × ℕ) :=
  (E.erase w).image (fun v => (true, v)) ∪ E.image (fun v => (false, v))

lemma mem_delSet (E : Finset ℕ) (w : ℕ) (p : Bool × ℕ) :
    p ∈ delSet E w ↔ p.2 ∈ E ∧ p ≠ (true, w) := by
  obtain ⟨l, v⟩ := p
  unfold delSet
  cases l <;> simp [mem_union, mem_image, mem_erase] <;> tauto

lemma low_split (b : ℕ) (hb : 2 ≤ b) (P : Polynomial ℤ) (γ : ℝ) (K η k₁ k₂ x₀ t : ℕ)
    (E : Finset ℕ) (hE : E.sup id = eH b K η) (w : ℕ) (hw : w ∈ E) (z : ℤ) :
    Spec.e (PsiLow b P γ K η k₁ k₂ x₀ t z.toNat) =
      phiB b P γ x₀ t E true k₁ w z *
        ∏ p ∈ delSet E w, phiB b P γ x₀ t E p.1 (if p.1 then k₁ else k₂) p.2 z := by
  rw [low_factor b hb P γ K η k₁ k₂ x₀ t E hE z, ← Finset.mul_prod_erase E _ hw, mul_assoc]
  congr 1
  unfold delSet
  rw [Finset.prod_union]
  · rw [Finset.prod_image (fun x _ y _ h => by simpa using h),
      Finset.prod_image (fun x _ y _ h => by simpa using h)]
    simp
  · rw [Finset.disjoint_left]
    intro p hp hq
    simp only [mem_image] at hp hq
    obtain ⟨v, _, rfl⟩ := hp
    obtain ⟨v', _, h⟩ := hq
    simp at h

lemma prevE_v0 (E : Finset ℕ) (v₀ : ℕ) (hE : ∀ v ∈ E, v₀ ≤ v) : prevE E v₀ = 0 := by
  unfold prevE
  have : E.filter (· < v₀) = ∅ := by
    ext v; simp only [mem_filter, Finset.notMem_empty, iff_false, not_and, not_lt]
    exact fun hv => hE v hv
  rw [this]; rfl

lemma prevE_mem (E : Finset ℕ) (v₀ v : ℕ) (h0 : v₀ ∈ E) (hv : v₀ < v) :
    prevE E v ∈ E ∧ v₀ ≤ prevE E v ∧ prevE E v < v := by
  unfold prevE
  have hne : (E.filter (· < v)).Nonempty := ⟨v₀, by simp [h0, hv]⟩
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image (E.filter (· < v)) id hne
  have hsup : (E.filter (· < v)).sup id = m := by
    apply le_antisymm
    · exact Finset.sup_le (fun x hx => hmax x hx)
    · exact Finset.le_sup (f := id) hm
  rw [hsup]
  rw [mem_filter] at hm
  refine ⟨hm.1, ?_, hm.2⟩
  exact hmax v₀ (by simp [h0, hv])

lemma nk_diff (P : Polynomial ℤ) (hd : P.natDegree = 1) (hlead : 0 < P.leadingCoeff)
    (k x₀ : ℕ) (hpos : ∀ y, 0 ≤ P.eval ((k * (x₀ + y) : ℕ) : ℤ)) (z z' : ℤ) (hz : 0 ≤ z)
    (hz' : 0 ≤ z') :
    (((P.eval ((k * (x₀ + z'.toNat) : ℕ) : ℤ)).toNat : ℕ) : ℤ)
      - (((P.eval ((k * (x₀ + z.toNat) : ℕ) : ℤ)).toNat : ℕ) : ℤ)
      = (((P.coeff 1).toNat * k : ℕ) : ℤ) * (z' - z) := by
  rcases le_total z z' with h | h
  · have e : z'.toNat = z.toNat + (z' - z).toNat := by omega
    rw [e, n_shift P hd hlead k x₀ z.toNat (z' - z).toNat (hpos _)]
    push_cast
    rw [Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ z' - z)]
    ring
  · have e : z.toNat = z'.toNat + (z - z').toNat := by omega
    rw [e, n_shift P hd hlead k x₀ z'.toNat (z - z').toNat (hpos _)]
    push_cast
    rw [Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ z - z')]
    ring

/-- the guard of the deleted block `p` at the point `z` (both the base and the shifted point). -/
def GPt (b : ℕ) (P : Polynomial ℤ) (x₀ t : ℕ) (E : Finset ℕ) (s : ℕ) (k₁ k₂ : ℕ)
    (p : Bool × ℕ) (z : ℤ) : Prop :=
  ¬ zoneP (b ^ prevE E p.2) (2 * b ^ (prevE E p.2 - s))
      ((P.eval (((if p.1 then k₁ else k₂) * (x₀ + z.toNat) : ℕ) : ℤ)).toNat) ∧
  ¬ zoneP (b ^ prevE E p.2) (2 * b ^ (prevE E p.2 - s))
      ((P.eval (((if p.1 then k₁ else k₂) * (x₀ + z.toNat) : ℕ) : ℤ)).toNat
        + (P.coeff 1).toNat * (if p.1 then k₁ else k₂) * t)

/-- LOW DELETION (PROVED): the bottom draws (multiples of `b^{v₀}`) and the restricted draws
delete every block except the retained one (label 1, ending at `b^w`), off the guard. -/
theorem low_delete (b : ℕ) (hb : 2 ≤ b) (P : Polynomial ℤ) (hd : P.natDegree = 1)
    (hlead : 0 < P.leadingCoeff) (γ : ℝ) (K η k₁ k₂ x₀ t K'' J Y : ℕ) (hY : 1 ≤ Y)
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂)
    (hpos : ∀ k, 1 ≤ k → ∀ y, 0 ≤ P.eval ((k * (x₀ + y) : ℕ) : ℤ))
    (E : Finset ℕ) (w : ℕ) (hw : w ∈ E) (hE : E.sup id = eH b K η) (v₀ : ℕ) (hv0E : v₀ ∈ E)
    (hEv : ∀ v ∈ E, v₀ ≤ v) (s : ℕ) (σ : Bool × ℕ → Fin (K'' + 1)) (h : Fin (K'' + 1) → ℤ)
    (hh : ∀ i, |h i| ≤ 2 * (J : ℤ))
    (hbot : ∀ p ∈ delSet E w, p.2 = v₀ → ((b ^ v₀ : ℕ) : ℤ) ∣ h (σ p))
    (hres : ∀ p ∈ delSet E w, p.2 ≠ v₀ → ∃ D : ℤ, |D| < ((2 * b ^ (prevE E p.2 - s) : ℕ) : ℤ) ∧
      ((b ^ p.2 : ℕ) : ℤ) ∣ (((P.coeff 1).toNat * (if p.1 then k₁ else k₂) : ℕ) : ℤ) * h (σ p) - D) :
    ‖avg Y (Int.claim_block_deletion_cube (K'' + 1) h
        (fun u : ℤ => Spec.e (PsiLow b P γ K η k₁ k₂ x₀ t u.toNat)))‖ ≤
      ‖avg Y (Int.claim_block_deletion_cube (K'' + 1) h (phiB b P γ x₀ t E true k₁ w))‖
      + 2 * (((Ico (0 : ℤ) Y).filter (fun u => u < ((2 * (K'' + 2) * J : ℕ) : ℤ) ∨
          ∃ S : Fin (K'' + 1) → Bool, ∃ p ∈ delSet E w, p.2 ≠ v₀ ∧ S (σ p) = false ∧
            ¬ GPt b P x₀ t E s k₁ k₂ p (u + ∑ i, if S i then h i else 0))).card : ℝ) / Y := by
  set a := (P.coeff 1).toNat with ha_def
  set M₀ : ℕ := 2 * (K'' + 2) * J with hM₀
  have hfun : (fun u : ℤ => Spec.e (PsiLow b P γ K η k₁ k₂ x₀ t u.toNat)) =
      fun u : ℤ => phiB b P γ x₀ t E true k₁ w u *
        ∏ p ∈ delSet E w, phiB b P γ x₀ t E p.1 (if p.1 then k₁ else k₂) p.2 u := by
    funext u; exact low_split b hb P γ K η k₁ k₂ x₀ t E hE w hw u
  rw [hfun]
  refine cube_del_many (K'' + 1) h (phiB b P γ x₀ t E true k₁ w) (delSet E w)
    (fun p => phiB b P γ x₀ t E p.1 (if p.1 then k₁ else k₂) p.2) σ
    (fun p z => PA.e_norm _) (fun z => PA.e_norm _) Y hY _ ?_
  intro u hu p hp S hS
  simp only [not_or, not_lt, not_exists, not_and, not_not] at hu
  obtain ⟨hu0, hG⟩ := hu
  set c := ∑ i, if S i then h i else 0 with hc
  have hcabs : |c| ≤ ((K'' + 1 : ℕ) : ℤ) * (2 * (J : ℤ)) := by
    have := abs_vertex_le (K'' + 1) h J hh S
    simpa [hc] using this
  have hhj := hh (σ p)
  have hM₀z : (M₀ : ℤ) = 2 * ((K'' : ℤ) + 2) * J := by rw [hM₀]; push_cast; ring
  have hz0 : 0 ≤ u + c := by
    have := neg_abs_le c
    have : ((K'' + 1 : ℕ) : ℤ) * (2 * (J : ℤ)) ≤ M₀ := by rw [hM₀z]; push_cast; nlinarith
    linarith
  have hzh0 : 0 ≤ u + c + h (σ p) := by
    have := neg_abs_le c
    have := neg_abs_le (h (σ p))
    have : ((K'' + 1 : ℕ) : ℤ) * (2 * (J : ℤ)) + 2 * J ≤ M₀ := by rw [hM₀z]; push_cast; nlinarith
    linarith
  set k := if p.1 then k₁ else k₂ with hk
  have hk1 : 1 ≤ k := by rw [hk]; split_ifs <;> assumption
  have hdiff := nk_diff P hd hlead k x₀ (hpos k hk1) (u + c) (u + c + h (σ p)) hz0 hzh0
  rw [show u + c + h (σ p) - (u + c) = h (σ p) by ring] at hdiff
  set n' := (P.eval ((k * (x₀ + (u + c).toNat) : ℕ) : ℤ)).toNat with hn'
  set n'' := (P.eval ((k * (x₀ + (u + c + h (σ p)).toNat) : ℕ) : ℤ)).toNat with hn''
  have hmem := (mem_delSet E w p).mp hp
  have hpE : p.2 ∈ E := hmem.1
  -- the two block equalities
  have key : n'' % b ^ p.2 / b ^ prevE E p.2 = n' % b ^ p.2 / b ^ prevE E p.2 ∧
      (n'' + a * k * t) % b ^ p.2 / b ^ prevE E p.2 = (n' + a * k * t) % b ^ p.2 / b ^ prevE E p.2 := by
    by_cases hb0 : p.2 = v₀
    · have hdv := hbot p hp hb0
      have hpr : prevE E p.2 = 0 := by rw [hb0]; exact prevE_v0 E v₀ hEv
      rw [hpr, pow_zero, Nat.div_one, Nat.div_one, Nat.div_one, Nat.div_one]
      have hd1 : ((b ^ p.2 : ℕ) : ℤ) ∣ (n'' : ℤ) - n' := by
        rw [hdiff, hb0]; exact Dvd.dvd.mul_left hdv _
      constructor
      · exact bot_inv _ _ _ hd1
      · apply bot_inv
        push_cast
        have : ((n'' : ℤ) + a * k * t) - (n' + a * k * t) = (n'' : ℤ) - n' := by ring
        rw [this]; exact_mod_cast hd1
    · obtain ⟨D, hD, hdvD⟩ := hres p hp hb0
      have hlt : v₀ < p.2 := lt_of_le_of_ne (hEv p.2 hpE) (Ne.symm hb0)
      obtain ⟨_, _, hprlt⟩ := prevE_mem E v₀ p.2 hv0E hlt
      have hGp := hG S p hp hb0 hS
      have g1 : ¬ zoneP (b ^ prevE E p.2) (2 * b ^ (prevE E p.2 - s)) n' := hGp.1
      have g2 : ¬ zoneP (b ^ prevE E p.2) (2 * b ^ (prevE E p.2 - s)) (n' + a * k * t) := hGp.2
      unfold zoneP at g1 g2
      have hBp : 0 < b ^ prevE E p.2 := by positivity
      have hBv : 0 < b ^ p.2 := by positivity
      have hdvd : b ^ prevE E p.2 ∣ b ^ p.2 := pow_dvd_pow b hprlt.le
      have hD' : |D| < ((2 * b ^ (prevE E p.2 - s) : ℕ) : ℤ) := hD
      constructor
      · refine blk_inv _ _ n' n'' D _ hBp hBv hdvd ?_ (by exact_mod_cast hD') (by omega) (by omega)
        rw [hdiff]; exact hdvD
      · refine blk_inv _ _ (n' + a * k * t) (n'' + a * k * t) D _ hBp hBv hdvd ?_
          (by exact_mod_cast hD') (by omega) (by omega)
        push_cast
        have : ((n'' : ℤ) + a * k * t) - (n' + a * k * t) - D = ((n'' : ℤ) - n') - D := by ring
        rw [this, hdiff]; exact hdvD
  show phiB b P γ x₀ t E p.1 k p.2 (u + c + h (σ p)) = phiB b P γ x₀ t E p.1 k p.2 (u + c)
  unfold phiB
  rw [← hn', ← hn'', key.1, key.2]

/-- one guard piece of a restricted block (Erdős–Turán). -/
lemma zone_piece_ET (b : ℕ) (hb : 2 ≤ b) (P : Polynomial ℤ) (hd : P.natDegree = 1)
    (hlead : 0 < P.leadingCoeff) (k x₀ pr s Y M extra Hn : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (hk : 1 ≤ k) (hpos : ∀ y, 0 ≤ P.eval ((k * (x₀ + y) : ℕ) : ℤ)) (hspr : s ≤ pr)
    (hbs : 4 ≤ b ^ s)
    (htest : ∀ n : ℕ, 1 ≤ n → n ≤ Hn →
      δ ≤ dist1 ((n : ℝ) * (((P.coeff 1).toNat * k : ℕ) : ℝ) / ((b ^ pr : ℕ) : ℝ)))
    (c : ℤ) (hc : |c| ≤ M) :
    ((((Ico (0 : ℤ) Y)).filter (fun u => (M : ℤ) ≤ u ∧
        zoneP (b ^ pr) (2 * b ^ (pr - s))
          ((P.eval ((k * (x₀ + (u + c).toNat) : ℕ) : ℤ)).toNat + extra))).card : ℝ)
      ≤ ((Y : ℝ) + M) * (4 / (b : ℝ) ^ s) + 8 * ((Y : ℝ) + M) / (Hn + 1) + Hn / δ := by
  set a := (P.coeff 1).toNat with ha_def
  set A := (P.eval ((k * (x₀ + 0) : ℕ) : ℤ)).toNat with hA
  have hn : ∀ v : ℕ, (P.eval ((k * (x₀ + v) : ℕ) : ℤ)).toNat = a * k * v + A := by
    intro v
    have := n_shift P hd hlead k x₀ 0 v (hpos 0)
    rw [zero_add] at this
    rw [this, hA]; ring
  set B := b ^ pr with hB
  set W := 2 * b ^ (pr - s) with hW
  have hB0 : 0 < B := by rw [hB]; positivity
  have hBW : B = b ^ (pr - s) * b ^ s := by rw [hB, ← pow_add]; congr 1; omega
  have hW2 : 2 * W ≤ B := by
    rw [hW, hBW]
    have : 0 < b ^ (pr - s) := by positivity
    nlinarith
  have hsub : ∀ u ∈ (Ico (0 : ℤ) Y).filter (fun u => (M : ℤ) ≤ u ∧
        zoneP B W ((P.eval ((k * (x₀ + (u + c).toNat) : ℕ) : ℤ)).toNat + extra)),
      (u + c).toNat ∈ (range (Y + M)).filter
        (fun v => (a * k * v + (A + extra)) % B < W ∨ B ≤ (a * k * v + (A + extra)) % B + W) := by
    intro u hu
    rw [mem_filter, mem_Ico] at hu
    rw [mem_filter, mem_range]
    have hcM : c ≤ M := le_trans (le_abs_self c) hc
    refine ⟨by omega, ?_⟩
    have := hu.2.2
    unfold zoneP at this
    rwa [hn, add_assoc] at this
  have hinj : Set.InjOn (fun u : ℤ => (u + c).toNat) ↑((Ico (0 : ℤ) Y).filter (fun u => (M : ℤ) ≤ u ∧
        zoneP B W ((P.eval ((k * (x₀ + (u + c).toNat) : ℕ) : ℤ)).toNat + extra))) := by
    intro u hu u' hu' huu
    rw [Finset.mem_coe, mem_filter] at hu hu'
    simp only at huu
    have := neg_abs_le c
    omega
  have hcard := card_le_card_of_injOn (fun u : ℤ => (u + c).toNat) hsub hinj
  have h1 : ((((Ico (0 : ℤ) Y)).filter (fun u => (M : ℤ) ≤ u ∧
        zoneP B W ((P.eval ((k * (x₀ + (u + c).toNat) : ℕ) : ℤ)).toNat + extra))).card : ℝ)
      ≤ (((range (Y + M)).filter
        (fun v => (a * k * v + (A + extra)) % B < W ∨ B ≤ (a * k * v + (A + extra)) % B + W)).card
          : ℝ) := by exact_mod_cast hcard
  have hET := zone_count_ET (a * k) (A + extra) B W (Y + M) Hn δ hB0 hW2 hδ htest
  refine h1.trans (hET.trans (le_of_eq ?_))
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have e1 : (2 * (W : ℝ) / B) = 4 / (b : ℝ) ^ s := by
    rw [hW, hBW]; push_cast
    have : (0 : ℝ) < (b : ℝ) ^ (pr - s) := by positivity
    field_simp; ring
  rw [e1]; push_cast; ring

/-- the guard count of the low deletion. -/
lemma low_count (b : ℕ) (hb : 2 ≤ b) (P : Polynomial ℤ) (hd : P.natDegree = 1)
    (hlead : 0 < P.leadingCoeff) (x₀ t K'' J Y : ℕ) (k₁ k₂ : ℕ) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂)
    (hpos : ∀ k, 1 ≤ k → ∀ y, 0 ≤ P.eval ((k * (x₀ + y) : ℕ) : ℤ))
    (E : Finset ℕ) (w v₀ s : ℕ) (hv0E : v₀ ∈ E) (hEv : ∀ v ∈ E, v₀ ≤ v) (hsv : s ≤ v₀)
    (hbs : 4 ≤ b ^ s) (σ : Bool × ℕ → Fin (K'' + 1)) (h : Fin (K'' + 1) → ℤ)
    (hh : ∀ i, |h i| ≤ 2 * (J : ℤ)) (Hn : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (htest : ∀ p ∈ delSet E w, p.2 ≠ v₀ → ∀ n : ℕ, 1 ≤ n → n ≤ Hn →
      δ ≤ dist1 ((n : ℝ) * (((P.coeff 1).toNat * (if p.1 then k₁ else k₂) : ℕ) : ℝ)
        / ((b ^ prevE E p.2 : ℕ) : ℝ))) :
    (((Ico (0 : ℤ) Y).filter (fun u => u < ((2 * (K'' + 2) * J : ℕ) : ℤ) ∨
          ∃ S : Fin (K'' + 1) → Bool, ∃ p ∈ delSet E w, p.2 ≠ v₀ ∧ S (σ p) = false ∧
            ¬ GPt b P x₀ t E s k₁ k₂ p (u + ∑ i, if S i then h i else 0))).card : ℝ)
      ≤ ((2 * (K'' + 2) * J : ℕ) : ℝ) + 2 ^ (K'' + 1) * (2 * E.card) * 2 *
          (((Y : ℝ) + ((2 * (K'' + 2) * J : ℕ) : ℝ)) * (4 / (b : ℝ) ^ s)
            + 8 * ((Y : ℝ) + ((2 * (K'' + 2) * J : ℕ) : ℝ)) / (Hn + 1) + Hn / δ) := by
  set M₀ : ℕ := 2 * (K'' + 2) * J with hM₀
  set Zp : ℝ := ((Y : ℝ) + (M₀ : ℝ)) * (4 / (b : ℝ) ^ s) + 8 * ((Y : ℝ) + (M₀ : ℝ)) / (Hn + 1)
    + Hn / δ with hZp
  have hZp0 : 0 ≤ Zp := by rw [hZp]; positivity
  set F := Ico (0 : ℤ) Y with hF
  set cS : (Fin (K'' + 1) → Bool) → ℤ := fun S => ∑ i, if S i then h i else 0 with hcS
  -- pieces
  set piece : (Fin (K'' + 1) → Bool) → Bool × ℕ → ℕ → Finset ℤ := fun S p ex =>
    F.filter (fun u => (M₀ : ℤ) ≤ u ∧ p.2 ≠ v₀ ∧ zoneP (b ^ prevE E p.2) (2 * b ^ (prevE E p.2 - s))
      ((P.eval (((if p.1 then k₁ else k₂) * (x₀ + (u + cS S).toNat) : ℕ) : ℤ)).toNat + ex))
    with hpiece
  set exOf : Bool × ℕ → ℕ := fun p => (P.coeff 1).toNat * (if p.1 then k₁ else k₂) * t with hexOf
  have hcover : F.filter (fun u => u < (M₀ : ℤ) ∨
          ∃ S : Fin (K'' + 1) → Bool, ∃ p ∈ delSet E w, p.2 ≠ v₀ ∧ S (σ p) = false ∧
            ¬ GPt b P x₀ t E s k₁ k₂ p (u + ∑ i, if S i then h i else 0)) ⊆
      F.filter (fun u => u < (M₀ : ℤ)) ∪ (univ : Finset (Fin (K'' + 1) → Bool)).biUnion
        (fun S => (delSet E w).biUnion (fun p => piece S p 0 ∪ piece S p (exOf p))) := by
    intro u hu
    rw [mem_filter] at hu
    obtain ⟨huF, hu⟩ := hu
    rw [mem_union]
    by_cases h0 : u < (M₀ : ℤ)
    · left; rw [mem_filter]; exact ⟨huF, h0⟩
    right
    rcases hu with hu | ⟨S, p, hp, hpv, _, hG⟩
    · exact absurd hu h0
    rw [mem_biUnion]
    refine ⟨S, mem_univ _, ?_⟩
    rw [mem_biUnion]
    refine ⟨p, hp, ?_⟩
    unfold GPt at hG
    rw [mem_union]
    by_cases hz : zoneP (b ^ prevE E p.2) (2 * b ^ (prevE E p.2 - s))
        ((P.eval (((if p.1 then k₁ else k₂) * (x₀ + (u + cS S).toNat) : ℕ) : ℤ)).toNat)
    · left; rw [hpiece, mem_filter]; exact ⟨huF, by omega, hpv, by simpa using hz⟩
    · right; rw [hpiece, mem_filter]
      refine ⟨huF, by omega, hpv, ?_⟩
      by_contra hz'
      exact hG ⟨hz, hz'⟩
  have hpc : ∀ S, ∀ p ∈ delSet E w, ∀ ex, ((piece S p ex).card : ℝ) ≤ Zp := by
    intro S p hp ex
    by_cases hpv : p.2 = v₀
    · have : piece S p ex = ∅ := by
        rw [hpiece]; ext u; simp [hpv]
      rw [this, card_empty, Nat.cast_zero]; exact hZp0
    · set k := if p.1 then k₁ else k₂ with hk
      have hk1 : 1 ≤ k := by rw [hk]; split_ifs <;> assumption
      have hcabs : |cS S| ≤ (M₀ : ℤ) := by
        have := abs_vertex_le (K'' + 1) h J hh S
        have hM : ((K'' + 1 : ℕ) : ℤ) * (2 * (J : ℤ)) ≤ M₀ := by
          rw [hM₀]; push_cast; nlinarith
        simp only [hcS]; push_cast at this; linarith
      have hpE : p.2 ∈ E := ((mem_delSet E w p).mp hp).1
      obtain ⟨_, hv0pr, _⟩ :=
        prevE_mem E v₀ p.2 hv0E (lt_of_le_of_ne (hEv p.2 hpE) (Ne.symm hpv))
      have hz := zone_piece_ET b hb P hd hlead k x₀ (prevE E p.2) s Y M₀ ex Hn δ hδ hk1
        (hpos k hk1) (by omega) hbs (htest p hp hpv) (cS S) hcabs
      refine le_trans ?_ hz
      have hsub : piece S p ex ⊆ F.filter (fun u => (M₀ : ℤ) ≤ u ∧
          zoneP (b ^ prevE E p.2) (2 * b ^ (prevE E p.2 - s))
            ((P.eval ((k * (x₀ + (u + cS S).toNat) : ℕ) : ℤ)).toNat + ex)) := by
        intro u hu
        rw [hpiece, mem_filter] at hu
        rw [mem_filter]
        exact ⟨hu.1, hu.2.1, hu.2.2.2⟩
      exact_mod_cast card_le_card hsub
  have hA1 : ((F.filter (fun u => u < (M₀ : ℤ))).card : ℝ) ≤ M₀ := by
    have hs : F.filter (fun u => u < (M₀ : ℤ)) ⊆ Ico (0 : ℤ) M₀ := by
      intro u hu
      rw [mem_filter, hF, mem_Ico] at hu
      rw [mem_Ico]; omega
    have := card_le_card hs
    rw [Int.card_Ico, sub_zero, Int.toNat_natCast] at this
    exact_mod_cast this
  have hB2 : (((univ : Finset (Fin (K'' + 1) → Bool)).biUnion
        (fun S => (delSet E w).biUnion (fun p => piece S p 0 ∪ piece S p (exOf p)))).card : ℝ)
      ≤ ∑ _S : Fin (K'' + 1) → Bool, ∑ _p ∈ delSet E w, 2 * Zp := by
    have e1 := card_biUnion_le (s := (univ : Finset (Fin (K'' + 1) → Bool)))
      (t := fun S => (delSet E w).biUnion (fun p => piece S p 0 ∪ piece S p (exOf p)))
    have e1' : (((univ : Finset (Fin (K'' + 1) → Bool)).biUnion
        (fun S => (delSet E w).biUnion (fun p => piece S p 0 ∪ piece S p (exOf p)))).card : ℝ)
        ≤ ∑ S : Fin (K'' + 1) → Bool,
          (((delSet E w).biUnion (fun p => piece S p 0 ∪ piece S p (exOf p))).card : ℝ) := by
      exact_mod_cast e1
    refine e1'.trans (sum_le_sum (fun S _ => ?_))
    have e2 := card_biUnion_le (s := delSet E w) (t := fun p => piece S p 0 ∪ piece S p (exOf p))
    have e2' : (((delSet E w).biUnion (fun p => piece S p 0 ∪ piece S p (exOf p))).card : ℝ)
        ≤ ∑ p ∈ delSet E w, ((piece S p 0 ∪ piece S p (exOf p)).card : ℝ) := by
      exact_mod_cast e2
    refine e2'.trans (sum_le_sum (fun p hp => ?_))
    have e3 := card_union_le (piece S p 0) (piece S p (exOf p))
    have e3' : ((piece S p 0 ∪ piece S p (exOf p)).card : ℝ)
        ≤ ((piece S p 0).card : ℝ) + ((piece S p (exOf p)).card : ℝ) := by exact_mod_cast e3
    linarith [hpc S p hp 0, hpc S p hp (exOf p)]
  have hdel : ((delSet E w).card : ℝ) ≤ 2 * E.card := by
    have h1 := card_union_le ((E.erase w).image (fun v => (true, v))) (E.image (fun v => (false, v)))
    have h2 := card_image_le (s := E.erase w) (f := fun v => (true, v))
    have h3 := card_image_le (s := E) (f := fun v => (false, v))
    have h4 := card_erase_le (s := E) (a := w)
    have : (delSet E w).card ≤ 2 * E.card := by unfold delSet; omega
    exact_mod_cast this
  have hc1 := card_le_card hcover
  have hc2 := hc1.trans (card_union_le _ _)
  have hc2' : ((F.filter (fun u => u < (M₀ : ℤ) ∨
          ∃ S : Fin (K'' + 1) → Bool, ∃ p ∈ delSet E w, p.2 ≠ v₀ ∧ S (σ p) = false ∧
            ¬ GPt b P x₀ t E s k₁ k₂ p (u + ∑ i, if S i then h i else 0))).card : ℝ)
      ≤ ((F.filter (fun u => u < (M₀ : ℤ))).card : ℝ) +
        (((univ : Finset (Fin (K'' + 1) → Bool)).biUnion
          (fun S => (delSet E w).biUnion (fun p => piece S p 0 ∪ piece S p (exOf p)))).card : ℝ) := by
    exact_mod_cast hc2
  refine hc2'.trans ?_
  rw [sum_const, sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    nsmul_eq_mul, nsmul_eq_mul] at hB2
  have hZ2 : (0 : ℝ) ≤ 2 * Zp := by positivity
  have hfin : (((2 ^ (K'' + 1) : ℕ) : ℝ)) * (((delSet E w).card : ℝ) * (2 * Zp))
      ≤ 2 ^ (K'' + 1) * (2 * E.card) * 2 * Zp := by
    push_cast
    have := mul_le_mul_of_nonneg_right hdel hZ2
    have h2p : (0 : ℝ) ≤ 2 ^ (K'' + 1) := by positivity
    nlinarith
  linarith

/-- algebra of the low guard cost. -/
lemma eps_low (K'' J Y Ecard Emax Hn : ℕ) (δ Hh ζ bs : ℝ) (hH : 0 < Hh) (hY1 : Hh ≤ 2 * Y)
    (hY2 : (Y : ℝ) ≤ Hh) (hJ : (J : ℝ) ≤ Hh * ζ) (hHn1 : 1 / ((Hn : ℝ) + 1) ≤ ζ)
    (hHn2 : (Hn : ℝ) / δ ≤ Hh * ζ) (hζ : 4 / bs ≤ 4 * ζ) (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1)
    (hδ : 0 < δ) (hbs : 0 < bs) (hE : Ecard ≤ Emax) :
    2 * (((2 * (K'' + 2) * J : ℕ) : ℝ) + 2 ^ (K'' + 1) * (2 * (Ecard : ℝ)) * 2 *
          (((Y : ℝ) + ((2 * (K'' + 2) * J : ℕ) : ℝ)) * (4 / bs)
            + 8 * ((Y : ℝ) + ((2 * (K'' + 2) * J : ℕ) : ℝ)) / (Hn + 1) + Hn / δ)) / Y
      ≤ 4 * (2 * ((K'' : ℝ) + 2) + 2 ^ (K'' + 3) * Emax * (12 * (2 * (K'' : ℝ) + 5) + 1)) * ζ := by
  have hY0 : (0 : ℝ) < Y := by linarith
  set M : ℝ := ((2 * (K'' + 2) * J : ℕ) : ℝ) with hM
  have hM' : M = 2 * ((K'' : ℝ) + 2) * J := by rw [hM]; push_cast; ring
  have hMH : M ≤ 2 * ((K'' : ℝ) + 2) * (Hh * ζ) := by
    rw [hM']; have : (0 : ℝ) ≤ 2 * ((K'' : ℝ) + 2) := by positivity
    exact mul_le_mul_of_nonneg_left hJ this
  have hMH' : M ≤ 2 * ((K'' : ℝ) + 2) * Hh := by
    have : Hh * ζ ≤ Hh := by nlinarith
    have h2 : (0 : ℝ) ≤ 2 * ((K'' : ℝ) + 2) := by positivity
    nlinarith
  have hM0 : 0 ≤ M := by rw [hM]; positivity
  have hYM : (Y : ℝ) + M ≤ (2 * (K'' : ℝ) + 5) * Hh := by nlinarith
  have hYM0 : 0 ≤ (Y : ℝ) + M := by positivity
  have hHn10 : 0 < (Hn : ℝ) + 1 := by positivity
  have t1 : ((Y : ℝ) + M) * (4 / bs) ≤ 4 * ((2 * (K'' : ℝ) + 5) * Hh) * ζ := by
    calc ((Y : ℝ) + M) * (4 / bs) ≤ ((2 * (K'' : ℝ) + 5) * Hh) * (4 * ζ) :=
          mul_le_mul hYM hζ (by positivity) (by positivity)
      _ = _ := by ring
  have t2 : 8 * ((Y : ℝ) + M) / (Hn + 1) ≤ 8 * ((2 * (K'' : ℝ) + 5) * Hh) * ζ := by
    rw [mul_div_assoc, div_eq_mul_one_div ((Y : ℝ) + M)]
    calc 8 * (((Y : ℝ) + M) * (1 / ((Hn : ℝ) + 1))) ≤ 8 * (((2 * (K'' : ℝ) + 5) * Hh) * ζ) := by
          gcongr
      _ = _ := by ring
  set Z : ℝ := ((Y : ℝ) + M) * (4 / bs) + 8 * ((Y : ℝ) + M) / (Hn + 1) + Hn / δ with hZ
  have hZb : Z ≤ (12 * (2 * (K'' : ℝ) + 5) + 1) * Hh * ζ := by
    rw [hZ]; nlinarith
  have hZ0 : 0 ≤ Z := by rw [hZ]; positivity
  have hE' : (Ecard : ℝ) ≤ Emax := by exact_mod_cast hE
  have h2K : (0 : ℝ) ≤ 2 ^ (K'' + 1) := by positivity
  have hinner : M + 2 ^ (K'' + 1) * (2 * (Ecard : ℝ)) * 2 * Z
      ≤ (2 * ((K'' : ℝ) + 2) + 2 ^ (K'' + 3) * Emax * (12 * (2 * (K'' : ℝ) + 5) + 1)) * (Hh * ζ) := by
    have a1 : 2 ^ (K'' + 1) * (2 * (Ecard : ℝ)) * 2 * Z ≤ 2 ^ (K'' + 1) * (2 * (Emax : ℝ)) * 2 * Z := by
      gcongr
    have a2 : 2 ^ (K'' + 1) * (2 * (Emax : ℝ)) * 2 * Z ≤
        2 ^ (K'' + 1) * (2 * (Emax : ℝ)) * 2 * ((12 * (2 * (K'' : ℝ) + 5) + 1) * Hh * ζ) := by
      gcongr
    have e : (2 : ℝ) ^ (K'' + 3) = 2 ^ (K'' + 1) * 4 := by ring
    rw [e]
    nlinarith
  rw [div_le_iff₀ hY0]
  have hfin : 2 * (M + 2 ^ (K'' + 1) * (2 * (Ecard : ℝ)) * 2 * Z)
      ≤ 2 * ((2 * ((K'' : ℝ) + 2) + 2 ^ (K'' + 3) * Emax * (12 * (2 * (K'' : ℝ) + 5) + 1)) * (Hh * ζ)) := by
    linarith
  have hC0 : 0 ≤ (2 * ((K'' : ℝ) + 2) + 2 ^ (K'' + 3) * Emax * (12 * (2 * (K'' : ℝ) + 5) + 1)) * ζ := by
    positivity
  calc 2 * (M + 2 ^ (K'' + 1) * (2 * (Ecard : ℝ)) * 2 * Z)
      ≤ 2 * ((2 * ((K'' : ℝ) + 2) + 2 ^ (K'' + 3) * Emax * (12 * (2 * (K'' : ℝ) + 5) + 1)) * (Hh * ζ)) := hfin
    _ = 2 * Hh * ((2 * ((K'' : ℝ) + 2) + 2 ^ (K'' + 3) * Emax * (12 * (2 * (K'' : ℝ) + 5) + 1)) * ζ) := by
        ring
    _ ≤ 2 * (2 * Y) * ((2 * ((K'' : ℝ) + 2) + 2 ^ (K'' + 3) * Emax * (12 * (2 * (K'' : ℝ) + 5) + 1)) * ζ) := by
        gcongr
    _ = _ := by ring

/-- `b^{-⌊η/1000⌋} ≤ b H^{-1/1000}`. -/
lemma inv_pow_gH_le (b η : ℕ) (hb : 2 ≤ b) :
    ((b : ℝ) ^ gH η)⁻¹ ≤ b * (((b ^ η : ℕ) : ℝ)) ^ (-(1 / 1000 : ℝ)) := by
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
  have hb0 : (0 : ℝ) < b := by linarith
  have hexp : (η : ℝ) / 1000 ≤ ((gH η + 1 : ℕ) : ℝ) := by
    have h := Nat.div_add_mod η 1000
    have hm := Nat.mod_lt η (by norm_num : 0 < 1000)
    have : η < 1000 * (η / 1000 + 1) := by omega
    have : (η : ℝ) < 1000 * ((η / 1000 + 1 : ℕ) : ℝ) := by exact_mod_cast this
    rw [gH]; linarith
  have hH : (((b ^ η : ℕ) : ℝ)) ^ (1 / 1000 : ℝ) = (b : ℝ) ^ ((η : ℝ) / 1000) := by
    rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul hb0.le]; ring_nf
  have h1 : (((b ^ η : ℕ) : ℝ)) ^ (1 / 1000 : ℝ) ≤ (b : ℝ) ^ (gH η + 1) := by
    rw [hH, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hb1 hexp
  have hpos : (0 : ℝ) < (((b ^ η : ℕ) : ℝ)) ^ (1 / 1000 : ℝ) := by positivity
  have e : ((b : ℝ) ^ gH η)⁻¹ = b * ((b : ℝ) ^ (gH η + 1))⁻¹ := by
    rw [pow_succ]; field_simp
  rw [e, Real.rpow_neg (by positivity)]
  gcongr

lemma shift_len (H J t : ℕ) (h2 : 2 * J ≤ H) (ht : t < J) : 1 ≤ H - t ∧ H ≤ 2 * (H - t) := by
  omega

/-- one draw pair of the low deletion (small context). -/
lemma low_step (b : ℕ) (hb : 2 ≤ b) (P : Polynomial ℤ) (hd : P.natDegree = 1)
    (hlead : 0 < P.leadingCoeff) (γ : ℝ) (K η k₁ k₂ x₀ t K'' J Y : ℕ) (hY : 1 ≤ Y)
    (hk₁1 : 1 ≤ k₁) (hk₂1 : 1 ≤ k₂)
    (hpos : ∀ k, 1 ≤ k → ∀ y, 0 ≤ P.eval ((k * (x₀ + y) : ℕ) : ℤ))
    (E : Finset ℕ) (w : ℕ) (hw : w ∈ E) (hEsup : E.sup id = eH b K η) (v₀ : ℕ) (hv0E : v₀ ∈ E)
    (hEv : ∀ v ∈ E, v₀ ≤ v) (s : ℕ) (σ : Bool × ℕ → Fin (K'' + 1)) (τ τ' : Fin (K'' + 1) → ℤ)
    (hτ : ∀ i, |τ i| ≤ ((J : ℕ) : ℤ)) (hτ' : ∀ i, |τ' i| ≤ ((J : ℕ) : ℤ))
    (hbτ : ∀ p ∈ delSet E w, p.2 = v₀ → ((b ^ v₀ : ℕ) : ℤ) ∣ τ (σ p))
    (hbτ' : ∀ p ∈ delSet E w, p.2 = v₀ → ((b ^ v₀ : ℕ) : ℤ) ∣ τ' (σ p))
    (hrτ : ∀ p ∈ delSet E w, p.2 ≠ v₀ → ∃ D : ℤ, |D| < ((b ^ (prevE E p.2 - s) : ℕ) : ℤ) ∧
      ((b ^ p.2 : ℕ) : ℤ) ∣ (((P.coeff 1).toNat * (if p.1 then k₁ else k₂) : ℕ) : ℤ) * τ (σ p) - D)
    (hrτ' : ∀ p ∈ delSet E w, p.2 ≠ v₀ → ∃ D : ℤ, |D| < ((b ^ (prevE E p.2 - s) : ℕ) : ℤ) ∧
      ((b ^ p.2 : ℕ) : ℤ) ∣ (((P.coeff 1).toNat * (if p.1 then k₁ else k₂) : ℕ) : ℤ) * τ' (σ p) - D)
    (hsv : s ≤ v₀) (hbs : 4 ≤ b ^ s) (Hn : ℕ) (δ : ℝ) (hδ0 : 0 < δ)
    (htest : ∀ p ∈ delSet E w, p.2 ≠ v₀ → ∀ n : ℕ, 1 ≤ n → n ≤ Hn →
      δ ≤ dist1 ((n : ℝ) * (((P.coeff 1).toNat * (if p.1 then k₁ else k₂) : ℕ) : ℝ)
        / ((b ^ prevE E p.2 : ℕ) : ℝ)))
    (Emax : ℕ) (hEcard : E.card ≤ Emax) (Hh ζ : ℝ) (hHh0 : 0 < Hh) (hY1 : Hh ≤ 2 * Y)
    (hY2 : (Y : ℝ) ≤ Hh) (hJζ : (J : ℝ) ≤ Hh * ζ) (hHn1 : 1 / ((Hn : ℝ) + 1) ≤ ζ)
    (hHn2 : (Hn : ℝ) / δ ≤ Hh * ζ) (hζ : ζ = ((b : ℝ) ^ s)⁻¹) (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1) :
    ‖avg Y (Int.claim_block_deletion_cube (K'' + 1) (τ - τ')
        (fun u : ℤ => Spec.e (PsiLow b P γ K η k₁ k₂ x₀ t u.toNat)))‖ ≤
      ‖avg Y (Int.claim_block_deletion_cube (K'' + 1) (τ - τ') (phiB b P γ x₀ t E true k₁ w))‖
      + 4 * (2 * ((K'' : ℝ) + 2) + 2 ^ (K'' + 3) * Emax * (12 * (2 * (K'' : ℝ) + 5) + 1)) * ζ := by
  have hbsr : (0 : ℝ) < (b : ℝ) ^ s := by positivity
  have hh : ∀ i, |(τ - τ') i| ≤ 2 * (J : ℤ) := by
    intro i
    rw [Pi.sub_apply]
    have a1 := hτ i
    have a2 := hτ' i
    have := abs_sub (τ i) (τ' i)
    linarith
  have hbot' : ∀ p ∈ delSet E w, p.2 = v₀ → ((b ^ v₀ : ℕ) : ℤ) ∣ (τ - τ') (σ p) := by
    intro p hp hpv
    rw [Pi.sub_apply]
    exact dvd_sub (hbτ p hp hpv) (hbτ' p hp hpv)
  have hres' : ∀ p ∈ delSet E w, p.2 ≠ v₀ → ∃ D : ℤ,
      |D| < ((2 * b ^ (prevE E p.2 - s) : ℕ) : ℤ) ∧
      ((b ^ p.2 : ℕ) : ℤ) ∣ (((P.coeff 1).toNat * (if p.1 then k₁ else k₂) : ℕ) : ℤ)
        * (τ - τ') (σ p) - D := by
    intro p hp hpv
    obtain ⟨D₁, hD₁, hd₁⟩ := hrτ p hp hpv
    obtain ⟨D₂, hD₂, hd₂⟩ := hrτ' p hp hpv
    refine ⟨D₁ - D₂, ?_, ?_⟩
    · have := abs_sub D₁ D₂
      push_cast at hD₁ hD₂ ⊢
      linarith
    · rw [Pi.sub_apply]
      have : (((P.coeff 1).toNat * (if p.1 then k₁ else k₂) : ℕ) : ℤ) * (τ (σ p) - τ' (σ p))
          - (D₁ - D₂) = ((((P.coeff 1).toNat * (if p.1 then k₁ else k₂) : ℕ) : ℤ) * τ (σ p) - D₁)
          - ((((P.coeff 1).toNat * (if p.1 then k₁ else k₂) : ℕ) : ℤ) * τ' (σ p) - D₂) := by ring
      rw [this]; exact dvd_sub hd₁ hd₂
  have hdel := low_delete b hb P hd hlead γ K η k₁ k₂ x₀ t K'' J Y hY hk₁1 hk₂1 hpos
    E w hw hEsup v₀ hv0E hEv s σ (τ - τ') hh hbot' hres'
  have hcnt := low_count b hb P hd hlead x₀ t K'' J Y k₁ k₂ hk₁1 hk₂1 hpos E w v₀ s
    hv0E hEv hsv hbs σ (τ - τ') hh Hn δ hδ0 htest
  refine hdel.trans (add_le_add le_rfl ?_)
  have heps := eps_low K'' J Y E.card Emax Hn δ Hh ζ ((b : ℝ) ^ s) hHh0 hY1 hY2 hJζ hHn1
    hHn2 (by rw [hζ, div_eq_mul_inv]) hζ0 hζ1 hδ0 hbsr hEcard
  refine le_trans ?_ heps
  gcongr

lemma zeta_bound (b η q₂ ns : ℕ) (hb : 2 ≤ b) (hq : 1 ≤ q₂) (hns : 1 ≤ ns) :
    ((b : ℝ) ^ (η / (q₂ * ns)))⁻¹ ≤ b * (((b ^ η : ℕ) : ℝ)) ^ (-(1 / ((q₂ : ℝ) * ns))) := by
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
  have hb0 : (0 : ℝ) < b := by linarith
  set m := q₂ * ns with hm
  have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm1
  have hexp : (η : ℝ) * (1 / ((q₂ : ℝ) * ns)) ≤ ((η / m + 1 : ℕ) : ℝ) := by
    have h := Nat.div_add_mod η m
    have hmod := Nat.mod_lt η (by omega : 0 < m)
    have : η < m * (η / m + 1) := by
      have : η % m < m := hmod
      calc η = m * (η / m) + η % m := h.symm
        _ < m * (η / m) + m := by omega
        _ = m * (η / m + 1) := by ring
    have : (η : ℝ) < (m : ℝ) * ((η / m + 1 : ℕ) : ℝ) := by exact_mod_cast this
    have e : ((q₂ : ℝ) * ns) = (m : ℝ) := by rw [hm]; push_cast; ring
    rw [e, mul_one_div, div_le_iff₀ hmr]
    linarith
  have h1 : (((b ^ η : ℕ) : ℝ)) ^ (1 / ((q₂ : ℝ) * ns)) ≤ (b : ℝ) ^ (η / m + 1) := by
    rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul hb0.le, ← Real.rpow_natCast (b : ℝ) (η / m + 1)]
    exact Real.rpow_le_rpow_of_exponent_le hb1 hexp
  have e : ((b : ℝ) ^ (η / m))⁻¹ = b * ((b : ℝ) ^ (η / m + 1))⁻¹ := by
    rw [pow_succ]; field_simp
  rw [e, Real.rpow_neg (by positivity)]
  gcongr

lemma final_combine (C Cε c c₂ b J Hh ζ S1 S2 : ℝ) (h1 : S1 ≤ S2 + J * (Cε * ζ))
    (h2 : S2 ≤ C * J * Hh ^ (-c)) (hζ : ζ ≤ b * Hh ^ (-c₂)) (hH : 1 ≤ Hh) (hJ : 0 ≤ J)
    (hCε : 0 ≤ Cε) (hb : 0 ≤ b) (hζ0 : 0 ≤ ζ) :
    S1 ≤ (|C| + Cε * b) * J * Hh ^ (-(min c c₂)) := by
  have e1 : Hh ^ (-c) ≤ Hh ^ (-(min c c₂)) :=
    Real.rpow_le_rpow_of_exponent_le hH (by have := min_le_left c c₂; linarith)
  have e2 : Hh ^ (-c₂) ≤ Hh ^ (-(min c c₂)) :=
    Real.rpow_le_rpow_of_exponent_le hH (by have := min_le_right c c₂; linarith)
  have hp : 0 ≤ Hh ^ (-c) := by positivity
  have t1 : C * J * Hh ^ (-c) ≤ |C| * J * Hh ^ (-(min c c₂)) := by
    have h3 : C * J * Hh ^ (-c) ≤ |C| * J * Hh ^ (-c) := by
      have : 0 ≤ J * Hh ^ (-c) := by positivity
      have := le_abs_self C
      nlinarith
    have h4 : |C| * J * Hh ^ (-c) ≤ |C| * J * Hh ^ (-(min c c₂)) :=
      mul_le_mul_of_nonneg_left e1 (by positivity)
    linarith
  have t2 : J * (Cε * ζ) ≤ Cε * b * J * Hh ^ (-(min c c₂)) := by
    have h5 : ζ ≤ b * Hh ^ (-(min c c₂)) := hζ.trans (mul_le_mul_of_nonneg_left e2 hb)
    have h6 : 0 ≤ J * Cε := by positivity
    calc J * (Cε * ζ) = (J * Cε) * ζ := by ring
      _ ≤ (J * Cε) * (b * Hh ^ (-(min c c₂))) := mul_le_mul_of_nonneg_left h5 h6
      _ = Cε * b * J * Hh ^ (-(min c c₂)) := by ring
  linarith

/-- the sum over carry arrays of the terminal cubes (carry automaton, PROVED in INT). -/
lemma carry_sum (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (K' Lx lv : ℕ) (c5 C5 : ℝ) (hc5 : 0 < c5)
    (hC5 : ∀ (Lx : ℕ) (κ : (Fin K' → Bool) → ℕ), Int.cubeCarry b hb γ Lx K' κ ≤ C5 * (b : ℝ) ^ (-(c5 * Lx)))
    (hLx : lv ≤ Lx) :
    ∑ κ : (Fin K' → Bool) → Fin (K' + 1), Int.cubeCarry b hb γ Lx K' (fun ω => (κ ω : ℕ))
      ≤ (Fintype.card ((Fin K' → Bool) → Fin (K' + 1)) : ℝ) * max C5 0 * (b : ℝ) ^ (-(c5 * lv)) := by
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
  have h1 : ∀ κ : (Fin K' → Bool) → Fin (K' + 1),
      Int.cubeCarry b hb γ Lx K' (fun ω => (κ ω : ℕ)) ≤ max C5 0 * (b : ℝ) ^ (-(c5 * lv)) := by
    intro κ
    refine (hC5 Lx _).trans ?_
    have e1 : (b : ℝ) ^ (-(c5 * Lx)) ≤ (b : ℝ) ^ (-(c5 * lv)) := by
      refine Real.rpow_le_rpow_of_exponent_le hb1 ?_
      have : (lv : ℝ) ≤ Lx := by exact_mod_cast hLx
      nlinarith
    have e0 : (0 : ℝ) ≤ (b : ℝ) ^ (-(c5 * Lx)) := by positivity
    calc C5 * (b : ℝ) ^ (-(c5 * Lx)) ≤ max C5 0 * (b : ℝ) ^ (-(c5 * Lx)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) e0
      _ ≤ max C5 0 * (b : ℝ) ^ (-(c5 * lv)) :=
          mul_le_mul_of_nonneg_left e1 (le_max_right _ _)
  refine (sum_le_sum (fun κ _ => h1 κ)).trans (le_of_eq ?_)
  rw [sum_const, card_univ, nsmul_eq_mul]; ring

/-- the density loss `L^{K'ρ}` is absorbed by the carry-automaton saving `L^{-c₅}`. -/
lemma dens_absorb (b : ℕ) (hb : 2 ≤ b) (η q₂ ns K'' : ℕ) (c5 : ℝ) (hc5 : 0 < c5) (hq : 1 ≤ q₂)
    (hns0 : (0 : ℝ) < ns) (hns : ((K'' : ℝ) + 2) / ns ≤ c5 / 4) :
    (b : ℝ) ^ (((η / q₂ : ℕ) : ℝ) * ((K'' : ℝ) + 2) / ns) * (b : ℝ) ^ (-(c5 * ((η / q₂ : ℕ) : ℝ)))
      ≤ (b : ℝ) ^ c5 * (((b ^ η : ℕ) : ℝ)) ^ (-(3 / 4 * c5 / q₂)) := by
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
  have hb0 : (0 : ℝ) < b := by linarith
  have hqr : (0 : ℝ) < q₂ := by exact_mod_cast hq
  set lv : ℝ := ((η / q₂ : ℕ) : ℝ) with hlv
  have hlv0 : 0 ≤ lv := by positivity
  have hlvη : (η : ℝ) / q₂ - 1 ≤ lv := by
    have h := Nat.div_add_mod η q₂
    have hm := Nat.mod_lt η (by omega : 0 < q₂)
    have : η < q₂ * (η / q₂ + 1) := by
      calc η = q₂ * (η / q₂) + η % q₂ := h.symm
        _ < q₂ * (η / q₂) + q₂ := by omega
        _ = q₂ * (η / q₂ + 1) := by ring
    have : (η : ℝ) < (q₂ : ℝ) * (lv + 1) := by
      rw [hlv]; exact_mod_cast this
    rw [div_sub_one hqr.ne', div_le_iff₀ hqr]
    linarith
  rw [← Real.rpow_add hb0]
  rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul hb0.le, ← Real.rpow_add hb0]
  refine Real.rpow_le_rpow_of_exponent_le hb1 ?_
  have h1 : lv * ((K'' : ℝ) + 2) / ns ≤ lv * (c5 / 4) := by
    rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hns hlv0
  have h2 : (η : ℝ) * (-(3 / 4 * c5 / q₂)) = -(3 / 4 * c5) * ((η : ℝ) / q₂) := by ring
  rw [h2]
  nlinarith

lemma ret_combine (S C J Hh R c c₃ A : ℝ) (hS : S ≤ C * J * (R + Hh ^ (-c)))
    (hR : R ≤ A * Hh ^ (-c₃)) (hR0 : 0 ≤ R) (hA : 0 ≤ A) (hJ : 0 ≤ J) (hH : 1 ≤ Hh) :
    S ≤ (|C| * (A + 1)) * J * Hh ^ (-(min c c₃)) := by
  have e1 : Hh ^ (-c) ≤ Hh ^ (-(min c c₃)) :=
    Real.rpow_le_rpow_of_exponent_le hH (by have := min_le_left c c₃; linarith)
  have e2 : Hh ^ (-c₃) ≤ Hh ^ (-(min c c₃)) :=
    Real.rpow_le_rpow_of_exponent_le hH (by have := min_le_right c c₃; linarith)
  have hp : 0 ≤ Hh ^ (-c) := by positivity
  have hX : R + Hh ^ (-c) ≤ (A + 1) * Hh ^ (-(min c c₃)) := by
    have : R ≤ A * Hh ^ (-(min c c₃)) := hR.trans (mul_le_mul_of_nonneg_left e2 hA)
    linarith
  have hX0 : 0 ≤ R + Hh ^ (-c) := by positivity
  have h1 : C * J * (R + Hh ^ (-c)) ≤ |C| * J * (R + Hh ^ (-c)) := by
    have := le_abs_self C
    have : 0 ≤ J * (R + Hh ^ (-c)) := by positivity
    nlinarith
  have h2 : |C| * J * (R + Hh ^ (-c)) ≤ |C| * J * ((A + 1) * Hh ^ (-(min c c₃))) :=
    mul_le_mul_of_nonneg_left hX (by positivity)
  calc S ≤ _ := hS
    _ ≤ _ := h1
    _ ≤ _ := h2
    _ = (|C| * (A + 1)) * J * Hh ^ (-(min c c₃)) := by ring

/-- the projected directions `(a k₁ t / U, a k₁ h_i / U)` of the retained block (`U = b^w`):
the shift `t` first, then the `K''+1` draw differences. -/
noncomputable def alphaR (b a k₁ w t K'' : ℕ) (h : Fin (K'' + 1) → ℤ) : Fin (K'' + 2) → ℝ :=
  Fin.cons (((a * k₁ : ℕ) : ℝ) * t / (b : ℝ) ^ w)
    (fun i => ((a * k₁ : ℕ) : ℝ) * (h i : ℝ) / (b : ℝ) ^ w)

/-- the scaled base `θ(z) = n₁(z) / U` (`U = b^w`). -/
noncomputable def thetaR (b : ℕ) (P : Polynomial ℤ) (k₁ x₀ w : ℕ) (z : ℤ) : ℝ :=
  (((P.eval ((k₁ * (x₀ + z.toNat) : ℕ) : ℤ)).toNat : ℕ) : ℝ) / (b : ℝ) ^ w

lemma gU_blk (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (x w p : ℕ) (hpw : p ≤ w) :
    Int.claim_block_deletion_gU b γ (w - p) ((x : ℝ) / (b : ℝ) ^ w)
      = Spec.e (γ * (CA.sd b (x % b ^ w / b ^ p) : ℝ)) := by
  unfold Int.claim_block_deletion_gU
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have e1 : (b : ℝ) ^ w = ((b ^ w : ℕ) : ℝ) := by push_cast; ring
  rw [e1, Int.fract_div_natCast_eq_div_natCast_mod]
  have e2 : (b : ℝ) ^ (w - p) * (((x % b ^ w : ℕ) : ℝ) / ((b ^ w : ℕ) : ℝ))
      = ((x % b ^ w : ℕ) : ℝ) / ((b ^ p : ℕ) : ℝ) := by
    have hw : b ^ w = b ^ (w - p) * b ^ p := by rw [← pow_add]; congr 1; omega
    rw [hw]; push_cast
    have : (0 : ℝ) < (b : ℝ) ^ p := by positivity
    have : (0 : ℝ) < (b : ℝ) ^ (w - p) := by positivity
    field_simp
  rw [e2, Int.floor_div_natCast, Int.floor_natCast]
  congr 2

lemma phiB_eq (b : ℕ) (hb : 2 ≤ b) (P : Polynomial ℤ) (γ : ℝ) (x₀ t : ℕ) (E : Finset ℕ)
    (k₁ w : ℕ) (hpw : prevE E w ≤ w) (z : ℤ) :
    phiB b P γ x₀ t E true k₁ w z =
      Int.claim_block_deletion_dstep ((((P.coeff 1).toNat * k₁ : ℕ) : ℝ) * t / (b : ℝ) ^ w)
        (Int.claim_block_deletion_gU b γ (w - prevE E w)) (thetaR b P k₁ x₀ w z) := by
  unfold phiB Int.claim_block_deletion_dstep thetaR
  set n := (P.eval ((k₁ * (x₀ + z.toNat) : ℕ) : ℤ)).toNat with hn
  have e1 : (n : ℝ) / (b : ℝ) ^ w + (((P.coeff 1).toNat * k₁ : ℕ) : ℝ) * t / (b : ℝ) ^ w
      = ((n + (P.coeff 1).toNat * k₁ * t : ℕ) : ℝ) / (b : ℝ) ^ w := by
    push_cast; ring
  rw [e1, gU_blk b hb γ _ w _ hpw, gU_blk b hb γ _ w _ hpw, conj_e, ← CA.e_add]
  simp only [ite_true]
  congr 1
  ring

lemma theta_shift (b : ℕ) (P : Polynomial ℤ) (hd : P.natDegree = 1) (hlead : 0 < P.leadingCoeff)
    (k₁ x₀ w : ℕ) (hpos : ∀ y, 0 ≤ P.eval ((k₁ * (x₀ + y) : ℕ) : ℤ)) (z c : ℤ) (hz : 0 ≤ z)
    (hzc : 0 ≤ z + c) :
    thetaR b P k₁ x₀ w (z + c) =
      thetaR b P k₁ x₀ w z + (((P.coeff 1).toNat * k₁ : ℕ) : ℝ) * c / (b : ℝ) ^ w := by
  unfold thetaR
  have h := nk_diff P hd hlead k₁ x₀ hpos z (z + c) hz hzc
  rw [show z + c - z = c by ring] at h
  have h' : ((((P.eval ((k₁ * (x₀ + (z + c).toNat) : ℕ) : ℤ)).toNat : ℕ) : ℝ))
      = (((P.eval ((k₁ * (x₀ + z.toNat) : ℕ) : ℤ)).toNat : ℕ) : ℝ)
        + (((P.coeff 1).toNat * k₁ : ℕ) : ℝ) * (c : ℝ) := by
    have : ((((P.eval ((k₁ * (x₀ + (z + c).toNat) : ℕ) : ℤ)).toNat : ℕ) : ℤ) : ℝ)
        = ((((P.eval ((k₁ * (x₀ + z.toNat) : ℕ) : ℤ)).toNat : ℕ) : ℤ) : ℝ)
          + ((((P.coeff 1).toNat * k₁ : ℕ) : ℤ) : ℝ) * (c : ℝ) := by
      rw [← Int.cast_mul, ← Int.cast_add]; congr 1; linarith
    rw [Int.cast_natCast, Int.cast_natCast, Int.cast_natCast] at this
    exact this
  rw [h', add_div, mul_div_assoc]

/-- the retained cube is the cube of `gU` along the scaled base, with the shift `t` as the first
direction (at points where all vertices are nonnegative). -/
lemma cube_phiB (b : ℕ) (hb : 2 ≤ b) (P : Polynomial ℤ) (hd : P.natDegree = 1)
    (hlead : 0 < P.leadingCoeff) (γ : ℝ) (x₀ t : ℕ) (E : Finset ℕ) (k₁ w K'' : ℕ)
    (hpw : prevE E w ≤ w) (hpos : ∀ y, 0 ≤ P.eval ((k₁ * (x₀ + y) : ℕ) : ℤ))
    (h : Fin (K'' + 1) → ℤ) (u : ℤ) (hu0 : 0 ≤ u)
    (hu : ∀ S : Fin (K'' + 1) → Bool, 0 ≤ u + ∑ i, if S i then h i else 0) :
    Int.claim_block_deletion_cube (K'' + 1) h (phiB b P γ x₀ t E true k₁ w) u =
      Int.claim_block_deletion_cube (K'' + 2) (alphaR b (P.coeff 1).toNat k₁ w t K'' h)
        (Int.claim_block_deletion_gU b γ (w - prevE E w)) (thetaR b P k₁ x₀ w u) := by
  show _ = Int.claim_block_deletion_cube (K'' + 1)
    (Fin.tail (alphaR b (P.coeff 1).toNat k₁ w t K'' h))
    (Int.claim_block_deletion_dstep (alphaR b (P.coeff 1).toNat k₁ w t K'' h 0)
      (Int.claim_block_deletion_gU b γ (w - prevE E w))) (thetaR b P k₁ x₀ w u)
  rw [Int.claim_block_deletion_cube_closed, Int.claim_block_deletion_cube_closed]
  refine Finset.prod_congr rfl (fun S _ => ?_)
  congr 1
  rw [phiB_eq b hb P γ x₀ t E k₁ w hpw,
    theta_shift b P hd hlead k₁ x₀ w hpos u _ hu0 (hu S)]
  simp only [alphaR, Fin.cons_zero, Fin.tail_cons]
  congr 1
  push_cast
  rw [Finset.mul_sum, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl (fun i _ => ?_)
  split_ifs <;> simp

/-- base uniformization for one shift and one draw pair (from `ap_uniform`). -/
lemma u1_bound (b : ℕ) (hb : 2 ≤ b) (P : Polynomial ℤ) (hd : P.natDegree = 1)
    (hlead : 0 < P.leadingCoeff) (γ : ℝ) (x₀ t : ℕ) (E : Finset ℕ) (k₁ w K'' : ℕ)
    (hpw : prevE E w ≤ w) (hpos : ∀ y, 0 ≤ P.eval ((k₁ * (x₀ + y) : ℕ) : ℤ))
    (h : Fin (K'' + 1) → ℤ) (Y M₀ : ℕ) (hY : 1 ≤ Y)
    (hM : ∀ S : Fin (K'' + 1) → Bool, |∑ i, (if S i then h i else 0)| ≤ (M₀ : ℤ))
    (C₀ : ℝ) (hAP : ∀ (Lx : ℕ) (α : Fin (K'' + 2) → ℝ) (θ₀ ξ δ : ℝ) (N Y : ℕ), 1 ≤ Y → 0 < δ →
      (∀ m : ℕ, 1 ≤ m → m ≤ N → δ ≤ dist1 ((m : ℝ) * ξ)) →
      ‖((Y : ℂ))⁻¹ * ∑ u ∈ range Y, Int.claim_block_deletion_cube (K'' + 2) α
          (Int.claim_block_deletion_gU b γ Lx) (θ₀ + u * ξ)
        - Int.claim_block_deletion_Phi b γ Lx (K'' + 2) α‖
        ≤ C₀ * (b : ℝ) ^ Lx * (1 / ((N : ℝ) + 1) + N / (δ * Y) + 1 / ((b : ℝ) ^ Lx) ^ 2))
    (N : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (htest : ∀ m : ℕ, 1 ≤ m → m ≤ N →
      δ ≤ dist1 ((m : ℝ) * ((((P.coeff 1).toNat * k₁ : ℕ) : ℝ) / (b : ℝ) ^ w))) :
    ‖avg Y (Int.claim_block_deletion_cube (K'' + 1) h (phiB b P γ x₀ t E true k₁ w))‖ ≤
      ‖Int.claim_block_deletion_Phi b γ (w - prevE E w) (K'' + 2)
          (alphaR b (P.coeff 1).toNat k₁ w t K'' h)‖
        + (2 * (M₀ : ℝ) / Y + C₀ * (b : ℝ) ^ (w - prevE E w) * (1 / ((N : ℝ) + 1) + N / (δ * Y)
            + 1 / ((b : ℝ) ^ (w - prevE E w)) ^ 2)) := by
  set ξ : ℝ := (((P.coeff 1).toNat * k₁ : ℕ) : ℝ) / (b : ℝ) ^ w with hξ
  set θ₀ : ℝ := thetaR b P k₁ x₀ w 0 with hθ₀
  set α := alphaR b (P.coeff 1).toNat k₁ w t K'' h with hα
  set gU := Int.claim_block_deletion_gU b γ (w - prevE E w) with hgU
  set F : ℤ → ℂ := Int.claim_block_deletion_cube (K'' + 1) h (phiB b P γ x₀ t E true k₁ w) with hF
  set G : ℕ → ℂ := fun u => Int.claim_block_deletion_cube (K'' + 2) α gU (θ₀ + u * ξ) with hG
  have hYr : (0 : ℝ) < Y := by exact_mod_cast hY
  have hθ : ∀ u : ℕ, thetaR b P k₁ x₀ w (u : ℤ) = θ₀ + u * ξ := by
    intro u
    have := theta_shift b P hd hlead k₁ x₀ w hpos 0 (u : ℤ) le_rfl (by positivity)
    rw [zero_add] at this
    rw [this, hθ₀, hξ]; push_cast; ring
  have hFG : ∀ u : ℕ, M₀ ≤ u → F u = G u := by
    intro u hu
    rw [hF, cube_phiB b hb P hd hlead γ x₀ t E k₁ w K'' hpw hpos h (u : ℤ) (by positivity)
      (fun S => by have := hM S; have := neg_abs_le (∑ i, (if S i then h i else 0)); omega),
      hθ u]
  have hFn : ∀ u, ‖F u‖ ≤ 1 := fun u =>
    Int.claim_block_deletion_cube_norm (K'' + 1) h _ (fun z => by
      unfold phiB; exact (PA.e_norm _).le) u
  have hGn : ∀ u, ‖G u‖ ≤ 1 := fun u =>
    Int.claim_block_deletion_cube_norm' (K'' + 2) α gU (fun z => by
      rw [hgU]; unfold Int.claim_block_deletion_gU; exact (PA.e_norm _).le) _
  have havg : avg Y F = ((Y : ℂ))⁻¹ * ∑ u ∈ range Y, F u := by
    unfold avg; rw [Ico_sum_eq_range]
  have hdiff : ‖∑ u ∈ range Y, F u - ∑ u ∈ range Y, G u‖ ≤ 2 * M₀ := by
    rw [← Finset.sum_sub_distrib]
    have hsplit : ∑ u ∈ range Y, (F u - G u) = ∑ u ∈ (range Y).filter (· < M₀), (F u - G u) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      split_ifs with hu
      · rfl
      · rw [hFG u (by omega), sub_self]
    rw [hsplit]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ u ∈ (range Y).filter (· < M₀), ‖F u - G u‖ ≤ ∑ u ∈ (range Y).filter (· < M₀), (2 : ℝ) := by
          refine sum_le_sum (fun u _ => ?_)
          refine (norm_sub_le _ _).trans ?_
          linarith [hFn u, hGn u]
      _ ≤ 2 * M₀ := by
          rw [sum_const, nsmul_eq_mul]
          have : ((range Y).filter (· < M₀)).card ≤ M₀ := by
            calc ((range Y).filter (· < M₀)).card ≤ (range M₀).card := by
                  apply card_le_card; intro u hu
                  rw [mem_filter] at hu; rw [mem_range]; exact hu.2
              _ = M₀ := card_range _
          have : (((range Y).filter (· < M₀)).card : ℝ) ≤ M₀ := by exact_mod_cast this
          linarith
  have hap := hAP (w - prevE E w) α θ₀ ξ δ N Y hY hδ htest
  rw [havg]
  have e1 : ((Y : ℂ))⁻¹ * ∑ u ∈ range Y, F u = (((Y : ℂ))⁻¹ * ∑ u ∈ range Y, G u
      - Int.claim_block_deletion_Phi b γ (w - prevE E w) (K'' + 2) α)
      + Int.claim_block_deletion_Phi b γ (w - prevE E w) (K'' + 2) α
      + ((Y : ℂ))⁻¹ * (∑ u ∈ range Y, F u - ∑ u ∈ range Y, G u) := by ring
  rw [e1]
  have hn3 : ‖((Y : ℂ))⁻¹ * (∑ u ∈ range Y, F u - ∑ u ∈ range Y, G u)‖ ≤ 2 * (M₀ : ℝ) / Y := by
    rw [norm_mul, norm_inv, Complex.norm_natCast, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right hdiff hYr.le
  calc _ ≤ ‖((Y : ℂ))⁻¹ * ∑ u ∈ range Y, G u - Int.claim_block_deletion_Phi b γ (w - prevE E w) (K'' + 2) α‖
        + ‖Int.claim_block_deletion_Phi b γ (w - prevE E w) (K'' + 2) α‖
        + ‖((Y : ℂ))⁻¹ * (∑ u ∈ range Y, F u - ∑ u ∈ range Y, G u)‖ := norm_add₃_le
    _ ≤ _ := by
        have : ‖((Y : ℂ))⁻¹ * ∑ u ∈ range Y, G u
            - Int.claim_block_deletion_Phi b γ (w - prevE E w) (K'' + 2) α‖
            ≤ C₀ * (b : ℝ) ^ (w - prevE E w) * (1 / ((N : ℝ) + 1) + N / (δ * Y)
              + 1 / ((b : ℝ) ^ (w - prevE E w)) ^ 2) := hap
        linarith

/-- algebra of the base-uniformization cost. -/
lemma eps_u1 (K'' J Y M₀ N : ℕ) (C₀ δ Hh ζ bL : ℝ) (hC₀ : 0 ≤ C₀) (hH : 0 < Hh)
    (hY1 : Hh ≤ 2 * Y) (hM₀ : (M₀ : ℝ) ≤ 2 * ((K'' : ℝ) + 1) * J) (hJ : (J : ℝ) ≤ Hh * ζ)
    (hbL : 0 < bL) (hδ : 0 < δ) (hA : bL * (1 / ((N : ℝ) + 1)) ≤ ζ) (hB : bL * N / δ ≤ Hh * ζ)
    (hC : 1 / bL ≤ ζ) :
    2 * (M₀ : ℝ) / Y + C₀ * bL * (1 / ((N : ℝ) + 1) + N / (δ * Y) + 1 / bL ^ 2)
      ≤ (8 * ((K'' : ℝ) + 1) + 4 * C₀) * ζ := by
  have hY0 : (0 : ℝ) < Y := by linarith
  have hζ0 : 0 ≤ ζ := le_trans (by positivity) hC
  have t1 : 2 * (M₀ : ℝ) / Y ≤ 8 * ((K'' : ℝ) + 1) * ζ := by
    rw [div_le_iff₀ hY0]
    have h1 : 2 * (M₀ : ℝ) ≤ 4 * ((K'' : ℝ) + 1) * (Hh * ζ) := by
      have : (0 : ℝ) ≤ 4 * ((K'' : ℝ) + 1) := by positivity
      nlinarith
    have h2 : 4 * ((K'' : ℝ) + 1) * (Hh * ζ) ≤ 8 * ((K'' : ℝ) + 1) * ζ * Y := by
      have : (0 : ℝ) ≤ 4 * ((K'' : ℝ) + 1) * ζ := by positivity
      nlinarith
    linarith
  have t2 : bL * (N / (δ * Y)) ≤ 2 * ζ := by
    have e : bL * (N / (δ * Y)) = (bL * N / δ) / Y := by field_simp
    rw [e, div_le_iff₀ hY0]
    nlinarith
  have t3 : bL * (1 / bL ^ 2) = 1 / bL := by field_simp
  have hsum : bL * (1 / ((N : ℝ) + 1) + N / (δ * Y) + 1 / bL ^ 2) ≤ 4 * ζ := by
    have : bL * (1 / ((N : ℝ) + 1) + N / (δ * Y) + 1 / bL ^ 2)
        = bL * (1 / ((N : ℝ) + 1)) + bL * (N / (δ * Y)) + bL * (1 / bL ^ 2) := by ring
    rw [this, t3]; linarith
  have : C₀ * bL * (1 / ((N : ℝ) + 1) + N / (δ * Y) + 1 / bL ^ 2) ≤ C₀ * (4 * ζ) := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hsum hC₀
  nlinarith

/-- the numerical side of the base uniformization: the cost is `O(b^{-ℓ})`. -/
lemma u1_err (b η q₂ K'' J Lx : ℕ) (hb : 2 ≤ b) (hq₂ : 2000 ≤ q₂) (hJ : J = Jη b η)
    (hLx1 : η / q₂ ≤ Lx) (hLx2 : Lx ≤ 2 * (η / q₂)) (Y : ℕ) (hY1 : ((b ^ η : ℕ) : ℝ) ≤ 2 * Y)
    (C₀ : ℝ) (hC₀ : 0 ≤ C₀) :
    2 * ((2 * (K'' + 1) * J : ℕ) : ℝ) / Y + C₀ * (b : ℝ) ^ Lx * (1 / ((((b ^ (η / q₂)) ^ 100 : ℕ) : ℝ) + 1)
        + (((b ^ (η / q₂)) ^ 100 : ℕ) : ℝ) / (Hr b η ^ (-(5 : ℝ) / 1000) * Y)
        + 1 / ((b : ℝ) ^ Lx) ^ 2)
      ≤ (8 * ((K'' : ℝ) + 1) + 4 * C₀) * ((b : ℝ) ^ (η / q₂))⁻¹ := by
  set lv := η / q₂ with hlv
  have hb1r : (1 : ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
  have hb0 : (0 : ℝ) < b := by linarith
  have hlv20 : 2000 * lv ≤ η := by
    rw [hlv]
    calc 2000 * (η / q₂) ≤ q₂ * (η / q₂) := Nat.mul_le_mul_right _ hq₂
      _ ≤ η := Nat.mul_div_le η q₂
  set Hh : ℝ := ((b ^ η : ℕ) : ℝ) with hHh
  have hHh0 : 0 < Hh := by rw [hHh]; exact_mod_cast (show 0 < b ^ η by positivity)
  have hHhHr : Hh = Hr b η := by rw [hHh, Hr]; push_cast; ring
  set ζ : ℝ := ((b : ℝ) ^ lv)⁻¹ with hζ
  have hbl : (0 : ℝ) < (b : ℝ) ^ lv := by positivity
  set bL : ℝ := (b : ℝ) ^ Lx with hbL
  have hbL0 : 0 < bL := by positivity
  set N : ℕ := (b ^ lv) ^ 100 with hN
  set δ : ℝ := Hr b η ^ (-(5 : ℝ) / 1000) with hδ
  have hHr0 : 0 < Hr b η := Hr_pos b η hb
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hJζ : (J : ℝ) ≤ Hh * ζ := by
    have n1 : J * b ^ lv ≤ b ^ η := by
      rw [hJ, Jη, ← pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega)
    have : (J : ℝ) * (b : ℝ) ^ lv ≤ Hh := by rw [hHh]; exact_mod_cast n1
    rw [hζ, ← div_eq_mul_inv, le_div_iff₀ hbl]; exact this
  have hA : bL * (1 / ((N : ℝ) + 1)) ≤ ζ := by
    have n2 : b ^ Lx * b ^ lv ≤ N := by
      rw [hN, ← pow_mul, ← pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega)
    have : bL * (b : ℝ) ^ lv ≤ (N : ℝ) + 1 := by
      have : ((b ^ Lx * b ^ lv : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast n2
      push_cast at this; rw [hbL]; linarith
    rw [hζ, mul_one_div, div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ hbl]
    linarith
  have hB : bL * N / δ ≤ Hh * ζ := by
    have n3 : b ^ Lx * N * b ^ lv ≤ b ^ (103 * lv) := by
      rw [hN, ← pow_mul, ← pow_add, ← pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega)
    have e2 : (b : ℝ) ^ (103 * lv) ≤ Hr b η ^ ((995 : ℝ) / 1000) := by
      rw [Hr, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hb0.le]
      refine Real.rpow_le_rpow_of_exponent_le hb1r ?_
      have : 1000 * (103 * lv) ≤ 995 * η := by omega
      have : (1000 : ℝ) * ((103 * lv : ℕ) : ℝ) ≤ 995 * (η : ℝ) := by exact_mod_cast this
      push_cast at this ⊢
      linarith
    have e3 : Hr b η ^ ((995 : ℝ) / 1000) * Hr b η ^ ((5 : ℝ) / 1000) = Hr b η := by
      rw [← Real.rpow_add hHr0]; norm_num
    have e4 : bL * N / δ = bL * N * Hr b η ^ ((5 : ℝ) / 1000) := by
      rw [hδ, div_eq_mul_inv, ← Real.rpow_neg hHr0.le]; congr 2; ring
    have h5 : 0 ≤ Hr b η ^ ((5 : ℝ) / 1000) := by positivity
    rw [e4, hζ, hHhHr, ← div_eq_mul_inv, le_div_iff₀ hbl]
    have : bL * N * (b : ℝ) ^ lv ≤ (b : ℝ) ^ (103 * lv) := by
      rw [hbL]; exact_mod_cast n3
    calc bL * N * Hr b η ^ ((5 : ℝ) / 1000) * (b : ℝ) ^ lv
        = (bL * N * (b : ℝ) ^ lv) * Hr b η ^ ((5 : ℝ) / 1000) := by ring
      _ ≤ Hr b η ^ ((995 : ℝ) / 1000) * Hr b η ^ ((5 : ℝ) / 1000) :=
          mul_le_mul_of_nonneg_right (this.trans e2) h5
      _ = Hr b η := e3
  have hC : 1 / bL ≤ ζ := by
    rw [hζ, one_div]
    exact inv_anti₀ hbl (by rw [hbL]; exact pow_le_pow_right₀ hb1r hLx1)
  have := eps_u1 K'' J Y (2 * (K'' + 1) * J) N C₀ δ Hh ζ bL hC₀ hHh0 hY1
    (by push_cast; ring_nf; exact le_refl _) hJζ hbL0 hδ0 hA hB hC
  exact this

/-- the joint density of the projected directions from the one-coordinate densities (the draws are
independent across coordinates: `PL.E_prod`). -/
lemma dens_from_coords (b K'' Lx w a k₁ J : ℕ) (T : ℕ → Fin (K'' + 1) → Finset ℤ)
    (π : ℕ → Fin (K'' + 1) → ℤ → ℝ) (h0 : ∀ t i τ, 0 ≤ π t i τ) (Cm ρ₁ : ℝ) (hCm : 0 ≤ Cm)
    (hρ₁ : 1 ≤ ρ₁)
    (hDt : ∀ m : ZMod (b ^ Lx), ∑ t ∈ range J,
        (if ((⌊(b : ℝ) ^ Lx * ((((a * k₁ : ℕ) : ℝ)) * t / (b : ℝ) ^ w)⌋ : ℤ) : ZMod (b ^ Lx)) = m
          then (1 : ℝ) else 0) ≤ Cm * J * ((b ^ Lx : ℕ) : ℝ)⁻¹)
    (hDi : ∀ t i (m : ZMod (b ^ Lx)), ∑ τ ∈ T t i, ∑ τ' ∈ T t i, π t i τ * π t i τ' *
        (if ((⌊(b : ℝ) ^ Lx * ((((a * k₁ : ℕ) : ℝ)) * (((τ - τ' : ℤ)) : ℝ) / (b : ℝ) ^ w)⌋ : ℤ)
          : ZMod (b ^ Lx)) = m then (1 : ℝ) else 0) ≤ Cm * ρ₁ * ((b ^ Lx : ℕ) : ℝ)⁻¹) :
    ∀ n : Fin (K'' + 2) → ZMod (b ^ Lx), ∑ t ∈ range J, Int.claim_block_deletion_E (T t) (π t)
        (fun h => if Int.claim_block_deletion_nvec b Lx (K'' + 2) (alphaR b a k₁ w t K'' h) = n
          then 1 else 0)
      ≤ Cm ^ (K'' + 2) * J * ρ₁ ^ (K'' + 2) * ((b ^ Lx : ℕ) : ℝ)⁻¹ ^ (K'' + 2) := by
  intro n
  set Li : ℝ := ((b ^ Lx : ℕ) : ℝ)⁻¹ with hLi
  have hLi0 : 0 ≤ Li := by rw [hLi]; positivity
  set It : ℕ → ℝ := fun t =>
    if ((⌊(b : ℝ) ^ Lx * ((((a * k₁ : ℕ) : ℝ)) * t / (b : ℝ) ^ w)⌋ : ℤ) : ZMod (b ^ Lx)) = n 0
      then 1 else 0 with hIt
  set g : Fin (K'' + 1) → ℤ → ℝ := fun i z =>
    if ((⌊(b : ℝ) ^ Lx * ((((a * k₁ : ℕ) : ℝ)) * ((z : ℤ) : ℝ) / (b : ℝ) ^ w)⌋ : ℤ)
      : ZMod (b ^ Lx)) = n i.succ then 1 else 0 with hg
  have hind : ∀ t (h : Fin (K'' + 1) → ℤ),
      (if Int.claim_block_deletion_nvec b Lx (K'' + 2) (alphaR b a k₁ w t K'' h) = n then (1 : ℝ)
        else 0) = (∏ i, g i (h i)) * It t := by
    intro t h
    have hiff : Int.claim_block_deletion_nvec b Lx (K'' + 2) (alphaR b a k₁ w t K'' h) = n ↔
        ((⌊(b : ℝ) ^ Lx * ((((a * k₁ : ℕ) : ℝ)) * t / (b : ℝ) ^ w)⌋ : ℤ) : ZMod (b ^ Lx)) = n 0 ∧
        ∀ i : Fin (K'' + 1), ((⌊(b : ℝ) ^ Lx * ((((a * k₁ : ℕ) : ℝ)) * ((h i : ℤ) : ℝ)
          / (b : ℝ) ^ w)⌋ : ℤ) : ZMod (b ^ Lx)) = n i.succ := by
      constructor
      · intro he
        refine ⟨?_, fun i => ?_⟩
        · have := congrFun he 0
          simpa [Int.claim_block_deletion_nvec, alphaR] using this
        · have := congrFun he i.succ
          simpa [Int.claim_block_deletion_nvec, alphaR] using this
      · rintro ⟨h0', hs⟩
        funext j
        refine Fin.cases ?_ (fun i => ?_) j
        · simpa [Int.claim_block_deletion_nvec, alphaR] using h0'
        · simpa [Int.claim_block_deletion_nvec, alphaR] using hs i
    by_cases hP : ((⌊(b : ℝ) ^ Lx * ((((a * k₁ : ℕ) : ℝ)) * t / (b : ℝ) ^ w)⌋ : ℤ)
        : ZMod (b ^ Lx)) = n 0
    · have hIt1 : It t = 1 := by simp only [hIt]; rw [if_pos hP]
      rw [hIt1, mul_one]
      by_cases hQ : ∀ i : Fin (K'' + 1), ((⌊(b : ℝ) ^ Lx * ((((a * k₁ : ℕ) : ℝ))
          * ((h i : ℤ) : ℝ) / (b : ℝ) ^ w)⌋ : ℤ) : ZMod (b ^ Lx)) = n i.succ
      · rw [if_pos (hiff.mpr ⟨hP, hQ⟩)]
        symm
        exact Finset.prod_eq_one (fun i _ => by simp only [hg]; rw [if_pos (hQ i)])
      · push_neg at hQ
        obtain ⟨i, hi⟩ := hQ
        rw [if_neg (fun he => hi ((hiff.mp he).2 i))]
        symm
        exact Finset.prod_eq_zero (mem_univ i) (by simp only [hg]; rw [if_neg hi])
    · have hIt0 : It t = 0 := by simp only [hIt]; rw [if_neg hP]
      rw [hIt0, mul_zero, if_neg (fun he => hP (hiff.mp he).1)]
  have hEt : ∀ t, Int.claim_block_deletion_E (T t) (π t)
      (fun h => if Int.claim_block_deletion_nvec b Lx (K'' + 2) (alphaR b a k₁ w t K'' h) = n
        then 1 else 0)
      = (∏ i, ∑ τ ∈ T t i, ∑ τ' ∈ T t i, π t i τ * π t i τ' * g i (τ - τ')) * It t := by
    intro t
    simp_rw [hind t]
    rw [Int.claim_block_deletion_E_smul, E_prod]
  have hEi : ∀ t i, 0 ≤ ∑ τ ∈ T t i, ∑ τ' ∈ T t i, π t i τ * π t i τ' * g i (τ - τ') := by
    intro t i
    refine sum_nonneg (fun τ _ => sum_nonneg (fun τ' _ => ?_))
    have : 0 ≤ g i (τ - τ') := by simp only [hg]; split_ifs <;> norm_num
    exact mul_nonneg (mul_nonneg (h0 _ _ _) (h0 _ _ _)) this
  have hEi' : ∀ t i, ∑ τ ∈ T t i, ∑ τ' ∈ T t i, π t i τ * π t i τ' * g i (τ - τ')
      ≤ Cm * ρ₁ * Li := fun t i => hDi t i (n i.succ)
  have hIt0 : ∀ t, 0 ≤ It t := fun t => by simp only [hIt]; split_ifs <;> norm_num
  have hX0 : 0 ≤ Cm * ρ₁ * Li := by have : (0 : ℝ) ≤ ρ₁ := by linarith
                                    positivity
  have hprodb : ∀ t, (∏ i, ∑ τ ∈ T t i, ∑ τ' ∈ T t i, π t i τ * π t i τ' * g i (τ - τ'))
      ≤ (Cm * ρ₁ * Li) ^ (K'' + 1) := by
    intro t
    calc (∏ i, ∑ τ ∈ T t i, ∑ τ' ∈ T t i, π t i τ * π t i τ' * g i (τ - τ'))
        ≤ ∏ _i : Fin (K'' + 1), Cm * ρ₁ * Li :=
          Finset.prod_le_prod₀ (fun i _ => hEi t i) (fun i _ => hEi' t i)
      _ = (Cm * ρ₁ * Li) ^ (K'' + 1) := by rw [prod_const, card_univ, Fintype.card_fin]
  simp_rw [hEt]
  calc ∑ t ∈ range J, (∏ i, ∑ τ ∈ T t i, ∑ τ' ∈ T t i, π t i τ * π t i τ' * g i (τ - τ')) * It t
      ≤ ∑ t ∈ range J, (Cm * ρ₁ * Li) ^ (K'' + 1) * It t :=
        sum_le_sum (fun t _ => mul_le_mul_of_nonneg_right (hprodb t) (hIt0 t))
    _ = (Cm * ρ₁ * Li) ^ (K'' + 1) * ∑ t ∈ range J, It t := by rw [Finset.mul_sum]
    _ ≤ (Cm * ρ₁ * Li) ^ (K'' + 1) * (Cm * J * Li) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact hDt (n 0)
    _ = Cm ^ (K'' + 2) * J * ρ₁ ^ (K'' + 1) * Li ^ (K'' + 2) := by ring
    _ ≤ Cm ^ (K'' + 2) * J * ρ₁ ^ (K'' + 2) * Li ^ (K'' + 2) := by
        have : ρ₁ ^ (K'' + 1) ≤ ρ₁ ^ (K'' + 2) := pow_le_pow_right₀ hρ₁ (by omega)
        have h2 : 0 ≤ Cm ^ (K'' + 2) * (J : ℝ) * Li ^ (K'' + 2) := by positivity
        nlinarith

/-- the numerical side of the shift density. -/
lemma dt_num (b η q₂ Lx : ℕ) (hb : 2 ≤ b) (hq₂ : 2000 ≤ q₂) (hη : 100 ≤ η)
    (hLx2 : Lx ≤ 2 * (η / q₂)) :
    (Jη b η : ℝ) / ((b ^ Lx : ℕ) : ℝ) + 8 * (Jη b η : ℝ) / ((((b ^ (η / q₂)) ^ 100 : ℕ) : ℝ) + 1)
      + (((b ^ (η / q₂)) ^ 100 : ℕ) : ℝ) / Hr b η ^ (-(5 : ℝ) / 1000)
      ≤ 10 * (Jη b η : ℝ) * ((b ^ Lx : ℕ) : ℝ)⁻¹ := by
  set lv := η / q₂ with hlv
  have hb1r : (1 : ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
  have hb0 : (0 : ℝ) < b := by linarith
  have hlv20 : 2000 * lv ≤ η := by
    rw [hlv]
    calc 2000 * (η / q₂) ≤ q₂ * (η / q₂) := Nat.mul_le_mul_right _ hq₂
      _ ≤ η := Nat.mul_div_le η q₂
  set L' : ℝ := ((b ^ Lx : ℕ) : ℝ) with hL'
  have hL'0 : 0 < L' := by rw [hL']; exact_mod_cast (show 0 < b ^ Lx by positivity)
  set N : ℝ := (((b ^ lv) ^ 100 : ℕ) : ℝ) with hN
  set J : ℝ := (Jη b η : ℝ) with hJ
  have hJ0 : 0 ≤ J := by positivity
  have hHr0 : 0 < Hr b η := Hr_pos b η hb
  -- `L' ≤ N + 1`
  have hLN : L' ≤ N + 1 := by
    have n1 : b ^ Lx ≤ (b ^ lv) ^ 100 := by
      rw [← pow_mul]; exact Nat.pow_le_pow_right (by omega) (by omega)
    have : L' ≤ N := by rw [hL', hN]; exact_mod_cast n1
    linarith
  have t2 : 8 * J / (N + 1) ≤ 8 * J / L' :=
    div_le_div_of_nonneg_left (by positivity) hL'0 hLN
  -- `N / δ ≤ J / L'`
  have t3 : N / Hr b η ^ (-(5 : ℝ) / 1000) ≤ J / L' := by
    have e4 : N / Hr b η ^ (-(5 : ℝ) / 1000) = N * Hr b η ^ ((5 : ℝ) / 1000) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg hHr0.le]; congr 2; ring
    rw [e4, le_div_iff₀ hL'0]
    have n2 : (b ^ lv) ^ 100 * b ^ Lx ≤ b ^ (102 * lv) := by
      rw [← pow_mul, ← pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega)
    have r2 : N * L' ≤ (b : ℝ) ^ (102 * lv) := by rw [hN, hL']; exact_mod_cast n2
    have r3 : (b : ℝ) ^ (102 * lv) * Hr b η ^ ((5 : ℝ) / 1000) ≤ J := by
      have eJ : J = (b : ℝ) ^ ((18 * η / 100 : ℕ) : ℝ) := by
        rw [hJ, Jη, Real.rpow_natCast]; push_cast; ring
      have eH : Hr b η ^ ((5 : ℝ) / 1000) = (b : ℝ) ^ ((η : ℝ) * (5 / 1000)) := by
        rw [Hr, ← Real.rpow_natCast, ← Real.rpow_mul hb0.le]
      have eB : (b : ℝ) ^ (102 * lv) = (b : ℝ) ^ ((102 * lv : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
      rw [eJ, eH, eB, ← Real.rpow_add hb0]
      refine Real.rpow_le_rpow_of_exponent_le hb1r ?_
      have hfl : 200 * (102 * lv) + η ≤ 200 * (18 * η / 100) := by omega
      have : (200 : ℝ) * ((102 * lv : ℕ) : ℝ) + η ≤ 200 * ((18 * η / 100 : ℕ) : ℝ) := by
        exact_mod_cast hfl
      push_cast at this ⊢
      linarith
    have h5 : 0 ≤ Hr b η ^ ((5 : ℝ) / 1000) := by positivity
    calc N * Hr b η ^ ((5 : ℝ) / 1000) * L' = (N * L') * Hr b η ^ ((5 : ℝ) / 1000) := by ring
      _ ≤ (b : ℝ) ^ (102 * lv) * Hr b η ^ ((5 : ℝ) / 1000) := mul_le_mul_of_nonneg_right r2 h5
      _ ≤ J := r3
  have e1 : J / L' + 8 * J / L' + J / L' = 10 * J * L'⁻¹ := by ring
  linarith

/-! ## The explicit schedule (Q10117 order: degree 1 for primes): endpoints, numerics, one-draw
counts. Used by `restricted_tests` and `schedule_explicit` below. -/


/-- the explicit endpoints: `v₀ + j ℓ` for `j < m = ⌊(e - v₀)/ℓ⌋`, then `e`. -/
def apV (v₀ e lv j : ℕ) : ℕ := if j < (e - v₀) / lv then v₀ + j * lv else e

/-- the explicit endpoint set `{apV j : j ≤ m}`. -/
def apE (v₀ e lv : ℕ) : Finset ℕ := (range ((e - v₀) / lv + 1)).image (apV v₀ e lv)

section AP
variable (v₀ e lv : ℕ)

lemma ap_m_mul (hlv : 0 < lv) : (e - v₀) / lv * lv ≤ e - v₀ ∧ e - v₀ < ((e - v₀) / lv + 1) * lv := by
  have h := Nat.div_add_mod (e - v₀) lv
  have h2 := Nat.mod_lt (e - v₀) hlv
  constructor
  · rw [Nat.mul_comm]; omega
  · rw [Nat.add_mul, one_mul, Nat.mul_comm]; omega

lemma ap_m_pos (hlv : 0 < lv) (hle : v₀ + lv ≤ e) : 1 ≤ (e - v₀) / lv := by
  rw [Nat.le_div_iff_mul_le hlv]; omega

lemma apV_lt_m (j : ℕ) (hj : j < (e - v₀) / lv) : apV v₀ e lv j = v₀ + j * lv := by
  unfold apV; rw [if_pos hj]

lemma apV_m : apV v₀ e lv ((e - v₀) / lv) = e := by
  unfold apV; rw [if_neg (lt_irrefl _)]

lemma apV_succ_le (hlv : 0 < lv) (j : ℕ) (hj : j < (e - v₀) / lv) :
    apV v₀ e lv j + lv ≤ e := by
  rw [apV_lt_m v₀ e lv j hj]
  have h1 := (ap_m_mul v₀ e lv hlv).1
  have h2 : (j + 1) * lv ≤ (e - v₀) / lv * lv := Nat.mul_le_mul_right _ hj
  rw [Nat.add_mul, one_mul] at h2
  omega

lemma apV_strict (hlv : 0 < lv) (i j : ℕ) (hij : i < j) (hj : j ≤ (e - v₀) / lv) :
    apV v₀ e lv i < apV v₀ e lv j := by
  have hi : i < (e - v₀) / lv := by omega
  rcases Nat.lt_or_ge j ((e - v₀) / lv) with hj' | hj'
  · rw [apV_lt_m v₀ e lv i hi, apV_lt_m v₀ e lv j hj']
    have : i * lv < j * lv := Nat.mul_lt_mul_of_pos_right hij hlv
    omega
  · have hjm : j = (e - v₀) / lv := by omega
    rw [hjm, apV_m]
    have := apV_succ_le v₀ e lv hlv i hi
    omega

lemma apV_mono (hlv : 0 < lv) (i j : ℕ) (hij : i ≤ j) (hj : j ≤ (e - v₀) / lv) :
    apV v₀ e lv i ≤ apV v₀ e lv j := by
  rcases Nat.lt_or_ge i j with h | h
  · exact (apV_strict v₀ e lv hlv i j h hj).le
  · rw [show i = j by omega]

lemma apV_zero (hlv : 0 < lv) (hle : v₀ + lv ≤ e) : apV v₀ e lv 0 = v₀ := by
  rw [apV_lt_m v₀ e lv 0 (by have := ap_m_pos v₀ e lv hlv hle; omega)]; simp

lemma apV_bounds (hlv : 0 < lv) (hle : v₀ + lv ≤ e) (j : ℕ) (hj : j ≤ (e - v₀) / lv) :
    v₀ ≤ apV v₀ e lv j ∧ apV v₀ e lv j ≤ e := by
  constructor
  · have := apV_mono v₀ e lv hlv 0 j (Nat.zero_le _) hj
    rwa [apV_zero v₀ e lv hlv hle] at this
  · have := apV_mono v₀ e lv hlv j _ hj le_rfl
    rwa [apV_m v₀ e lv] at this

lemma apV_idx (hlv : 0 < lv) (j : ℕ) (hj : j ≤ (e - v₀) / lv) :
    (apV v₀ e lv j - v₀) / lv = j := by
  rcases Nat.lt_or_ge j ((e - v₀) / lv) with hj' | hj'
  · rw [apV_lt_m v₀ e lv j hj', show v₀ + j * lv - v₀ = j * lv by omega, Nat.mul_div_cancel _ hlv]
  · rw [show j = (e - v₀) / lv by omega, apV_m]

lemma mem_apE (v : ℕ) : v ∈ apE v₀ e lv ↔ ∃ j, j ≤ (e - v₀) / lv ∧ apV v₀ e lv j = v := by
  unfold apE; rw [mem_image]
  constructor
  · rintro ⟨j, hj, rfl⟩; rw [mem_range] at hj; exact ⟨j, by omega, rfl⟩
  · rintro ⟨j, hj, rfl⟩; exact ⟨j, by rw [mem_range]; omega, rfl⟩

lemma apE_card : (apE v₀ e lv).card ≤ (e - v₀) / lv + 1 := by
  unfold apE; exact card_image_le.trans (by rw [card_range])

lemma apE_sup (hlv : 0 < lv) (hle : v₀ + lv ≤ e) : (apE v₀ e lv).sup id = e := by
  apply le_antisymm
  · refine Finset.sup_le (fun v hv => ?_)
    obtain ⟨j, hj, rfl⟩ := (mem_apE v₀ e lv v).mp hv
    exact (apV_bounds v₀ e lv hlv hle j hj).2
  · have : e ∈ apE v₀ e lv := (mem_apE v₀ e lv e).mpr ⟨_, le_rfl, apV_m v₀ e lv⟩
    exact le_sup (f := id) this

lemma apE_prev (hlv : 0 < lv) (j : ℕ) (hj1 : 1 ≤ j) (hj : j ≤ (e - v₀) / lv) :
    prevE (apE v₀ e lv) (apV v₀ e lv j) = apV v₀ e lv (j - 1) := by
  unfold prevE
  apply le_antisymm
  · refine Finset.sup_le (fun u hu => ?_)
    rw [mem_filter] at hu
    obtain ⟨i, hi, rfl⟩ := (mem_apE v₀ e lv u).mp hu.1
    have hij : i < j := by
      by_contra hc
      have := apV_mono v₀ e lv hlv j i (by omega) hi
      omega
    exact apV_mono v₀ e lv hlv i (j - 1) (by omega) (by omega)
  · have hm : apV v₀ e lv (j - 1) ∈ (apE v₀ e lv).filter (· < apV v₀ e lv j) := by
      rw [mem_filter]
      exact ⟨(mem_apE v₀ e lv _).mpr ⟨j - 1, by omega, rfl⟩,
        apV_strict v₀ e lv hlv (j - 1) j (by omega) hj⟩
    exact le_sup (f := id) hm

lemma apV_gap (hlv : 0 < lv) (j : ℕ) (hj1 : 1 ≤ j) (hj : j ≤ (e - v₀) / lv) :
    lv ≤ apV v₀ e lv j - apV v₀ e lv (j - 1) ∧ apV v₀ e lv j - apV v₀ e lv (j - 1) < 2 * lv := by
  have hj0 : j - 1 < (e - v₀) / lv := by omega
  rw [apV_lt_m v₀ e lv (j - 1) hj0]
  rcases Nat.lt_or_ge j ((e - v₀) / lv) with hj' | hj'
  · rw [apV_lt_m v₀ e lv j hj']
    have : (j - 1) * lv + lv = j * lv := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hj1]
    omega
  · have hjm : j = (e - v₀) / lv := by omega
    rw [hjm, apV_m]
    have hmm := ap_m_mul v₀ e lv hlv
    have : ((e - v₀) / lv - 1) * lv + lv = (e - v₀) / lv * lv := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
    rw [Nat.add_mul, one_mul] at hmm
    omega

end AP

lemma se_Hr_eq (b η : ℕ) (hb : 2 ≤ b) (c : ℝ) : Hr b η ^ c = (b : ℝ) ^ ((η : ℝ) * c) := by
  unfold Hr
  rw [← Real.rpow_natCast (b : ℝ) η, ← Real.rpow_mul (by positivity)]

lemma se_Hr_le (b η : ℕ) (hb : 2 ≤ b) (c : ℝ) (m : ℕ) (h : (η : ℝ) * c ≤ m) :
    Hr b η ^ c ≤ (b : ℝ) ^ m := by
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
  rw [se_Hr_eq b η hb, ← Real.rpow_natCast (b : ℝ) m]
  exact Real.rpow_le_rpow_of_exponent_le hb1 h

lemma se_le_Hr (b η : ℕ) (hb : 2 ≤ b) (c : ℝ) (m : ℕ) (h : (m : ℝ) ≤ (η : ℝ) * c) :
    (b : ℝ) ^ m ≤ Hr b η ^ c := by
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
  rw [se_Hr_eq b η hb, ← Real.rpow_natCast (b : ℝ) m]
  exact Real.rpow_le_rpow_of_exponent_le hb1 h

lemma se_lt_Hr_mul (b η : ℕ) (hb : 2 ≤ b) (c : ℝ) (m l : ℕ) (h : (m : ℝ) < l + (η : ℝ) * c) :
    (b : ℝ) ^ m < (b : ℝ) ^ l * Hr b η ^ c := by
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  rw [se_Hr_eq b η hb, ← Real.rpow_natCast (b : ℝ) m, ← Real.rpow_natCast (b : ℝ) l,
    ← Real.rpow_add (by positivity)]
  exact Real.rpow_lt_rpow_of_exponent_lt hb1 h

lemma se_div_Hr (b η : ℕ) (hb : 2 ≤ b) (X c : ℝ) : X / Hr b η ^ (-c) = X * Hr b η ^ c := by
  rw [Real.rpow_neg (Hr_pos b η hb).le, div_inv_eq_mul]

lemma se_pow_le (b : ℕ) (hb : 2 ≤ b) {x y : ℕ} (h : x ≤ y) : (b : ℝ) ^ x ≤ (b : ℝ) ^ y :=
  pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ b)) h

lemma se_two_pow (b : ℕ) (hb : 2 ≤ b) (k : ℕ) : (2 : ℝ) ^ k ≤ (b : ℝ) ^ k :=
  pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hb) k

/-- the numerical side of a one-draw count: `N/δ ≤ n/L'` from exponents. -/
lemma se_hn (b η : ℕ) (hb : 2 ≤ b) (c : ℝ) (mc : ℕ) (hmc : (η : ℝ) * c ≤ mc) (eN eL en : ℕ)
    (h : eN + mc + eL ≤ en) :
    ((b ^ eN : ℕ) : ℝ) / Hr b η ^ (-c) ≤ ((b ^ en : ℕ) : ℝ) / ((b ^ eL : ℕ) : ℝ) := by
  rw [se_div_Hr b η hb]
  have hL0 : (0 : ℝ) < ((b ^ eL : ℕ) : ℝ) := by exact_mod_cast (show 0 < b ^ eL by positivity)
  rw [le_div_iff₀ hL0]
  have h1 := se_Hr_le b η hb c mc hmc
  push_cast
  have h2 : (b : ℝ) ^ eN * (b : ℝ) ^ mc * (b : ℝ) ^ eL ≤ (b : ℝ) ^ en := by
    rw [← pow_add, ← pow_add]; exact se_pow_le b hb h
  have h3 : (0 : ℝ) ≤ (b : ℝ) ^ eN := by positivity
  have h4 : (0 : ℝ) ≤ (b : ℝ) ^ eL := by positivity
  calc (b : ℝ) ^ eN * Hr b η ^ c * (b : ℝ) ^ eL ≤ (b : ℝ) ^ eN * (b : ℝ) ^ mc * (b : ℝ) ^ eL := by
        gcongr
    _ ≤ _ := h2

/-- one-draw arc count for a scaled progression `{s m : m < n}` (from `free_arc_count`). -/
lemma se_free (s n N L' : ℕ) (hL : 0 < L') (hs : 0 < s) (ξ δ c : ℝ) (hδ : 0 < δ)
    (htest : ∀ m : ℕ, 1 ≤ m → m ≤ N → δ ≤ dist1 ((m : ℝ) * ((s : ℝ) * ξ)))
    (hLN : 8 * L' ≤ N) (hn : (N : ℝ) / δ ≤ n / L') :
    ((((range n).image (fun m : ℕ => ((s * m : ℕ) : ℤ))).filter
      (fun τ : ℤ => Int.fract ((τ : ℝ) * ξ - c) < 1 / (L' : ℝ))).card : ℝ)
      ≤ 3 * (((range n).image (fun m : ℕ => ((s * m : ℕ) : ℤ))).card : ℝ) / L' := by
  have hinj : Function.Injective (fun m : ℕ => ((s * m : ℕ) : ℤ)) := by
    intro x y hxy
    have h1 : s * x = s * y := by simp only at hxy; exact_mod_cast hxy
    exact Nat.eq_of_mul_eq_mul_left hs h1
  rw [filter_image, card_image_of_injective _ hinj, card_image_of_injective _ hinj, card_range]
  have hfa := free_arc_count n N L' hL ((s : ℝ) * ξ) δ c hδ htest
  have heq : (range n).filter (fun m : ℕ => Int.fract (((((s * m : ℕ) : ℤ)) : ℝ) * ξ - c) < 1 / (L' : ℝ))
      = (range n).filter (fun τ : ℕ => Int.fract ((τ : ℝ) * ((s : ℝ) * ξ) - c) < 1 / (L' : ℝ)) := by
    refine filter_congr (fun m _ => ?_)
    push_cast; ring_nf
  rw [heq]
  refine hfa.trans ?_
  have hLr : (0 : ℝ) < L' := by exact_mod_cast hL
  have h8 : 8 * (n : ℝ) / ((N : ℝ) + 1) ≤ n / L' := by
    have : (8 : ℝ) * L' ≤ N := by exact_mod_cast hLN
    rw [div_le_div_iff₀ (by positivity) hLr]
    have hn0 : (0 : ℝ) ≤ n := by positivity
    nlinarith
  have e : 3 * (n : ℝ) / L' = n / L' + n / L' + n / L' := by ring
  linarith

lemma se_8L (b lv : ℕ) (hb : 2 ≤ b) (hlv : 1 ≤ lv) : 8 * b ^ lv ≤ (b ^ lv) ^ 100 := by
  have h2 : 2 ≤ b ^ lv := le_trans hb (Nat.le_self_pow (by omega) b)
  have h99 : 2 ^ 99 ≤ (b ^ lv) ^ 99 := Nat.pow_le_pow_left h2 99
  have : (b ^ lv) ^ 100 = b ^ lv * (b ^ lv) ^ 99 := by ring
  rw [this, Nat.mul_comm 8]
  exact Nat.mul_le_mul_left _ (le_trans (by norm_num) h99)


lemma se_J (b η : ℕ) : ((Jη b η : ℕ) : ℝ) = (b : ℝ) ^ (18 * η / 100) := by
  unfold Jη; push_cast; rfl

lemma se_N (b lv : ℕ) : ((((b ^ lv) ^ 100 : ℕ)) : ℝ) = (b : ℝ) ^ (lv * 100) := by
  push_cast; rw [pow_mul]

/-- the numerical certificate of a restricted coordinate with `ε = b^{P-s}/(2 b^v)`. -/
lemma se_restr_num (b : ℕ) (hb : 2 ≤ b) (η lv P v s : ℕ) (hsl : s ≤ lv)
    (hgap1 : P + lv ≤ v) (hgap2 : v < P + 2 * lv) (hlv : 2 ≤ lv)
    (hη : 4 + 103 * lv + (15 * η / 100 + 1) ≤ 18 * η / 100) :
    0 < ((b ^ (P - s) : ℕ) : ℝ) / (2 * ((b ^ v : ℕ) : ℝ)) ∧
    ((b ^ (P - s) : ℕ) : ℝ) / (2 * ((b ^ v : ℕ) : ℝ)) ≤ 1 / 6 ∧
    1 / (6 * (((b ^ (P - s) : ℕ) : ℝ) / (2 * ((b ^ v : ℕ) : ℝ))))
      ≤ ((((b ^ lv) ^ 100 : ℕ)) : ℝ) ∧
    ((b ^ (P - s) : ℕ) : ℝ) / (2 * ((b ^ v : ℕ) : ℝ)) * ((b ^ v : ℕ) : ℝ)
      < ((b ^ (P - s) : ℕ) : ℝ) ∧
    8 * (Jη b η : ℝ) / ((((b ^ lv) ^ 100 : ℕ) : ℝ) + 1)
        + (1 + Real.log ((((b ^ lv) ^ 100 : ℕ)) : ℝ)) / Hr b η ^ (-(15 : ℝ) / 100)
      ≤ ((b ^ (P - s) : ℕ) : ℝ) / (2 * ((b ^ v : ℕ) : ℝ)) * Jη b η ∧
    8 / Hr b η ^ (-(15 : ℝ) / 100)
      ≤ ((b ^ (P - s) : ℕ) : ℝ) / (2 * ((b ^ v : ℕ) : ℝ)) * Jη b η / ((b ^ lv : ℕ) : ℝ) := by
  have hR : ((b ^ (P - s) : ℕ) : ℝ) = (b : ℝ) ^ (P - s) := by push_cast; rfl
  have hV : ((b ^ v : ℕ) : ℝ) = (b : ℝ) ^ v := by push_cast; rfl
  have hL : ((b ^ lv : ℕ) : ℝ) = (b : ℝ) ^ lv := by push_cast; rfl
  have hJ : ((Jη b η : ℕ) : ℝ) = (b : ℝ) ^ (18 * η / 100) := se_J b η
  rw [hR, hV, hL, hJ, se_N b lv]
  set R : ℝ := (b : ℝ) ^ (P - s) with hRd
  set V : ℝ := (b : ℝ) ^ v with hVd
  set N : ℝ := (b : ℝ) ^ (lv * 100) with hNd
  set J : ℝ := (b : ℝ) ^ (18 * η / 100) with hJd
  have hR0 : 0 < R := by positivity
  have hV0 : 0 < V := by positivity
  have hN0 : 0 < N := by positivity
  have hJ0 : 0 < J := by positivity
  have hm15 : (η : ℝ) * ((15 : ℝ) / 100) ≤ ((15 * η / 100 + 1 : ℕ) : ℝ) := by
    have h1 : 15 * η < 100 * (15 * η / 100 + 1) := by omega
    have h2 : ((15 * η : ℕ) : ℝ) < ((100 * (15 * η / 100 + 1) : ℕ) : ℝ) := by exact_mod_cast h1
    push_cast at h2 ⊢; linarith
  have hδ : ∀ X : ℝ, 0 ≤ X → X / Hr b η ^ (-(15 : ℝ) / 100) ≤ X * (b : ℝ) ^ (15 * η / 100 + 1) := by
    intro X hX
    rw [show (-(15 : ℝ) / 100) = -((15 : ℝ) / 100) by ring, se_div_Hr b η hb]
    exact mul_le_mul_of_nonneg_left (se_Hr_le b η hb _ _ hm15) hX
  set m15 := 15 * η / 100 + 1 with hm15d
  refine ⟨by positivity, ?_, ?_, ?_, ?_, ?_⟩
  · -- ε ≤ 1/6
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have h1 : (b : ℝ) ^ 2 * R ≤ V := by
      rw [hRd, hVd, ← pow_add]; exact se_pow_le b hb (by omega)
    have h2 := se_two_pow b hb 2
    nlinarith
  · have e : 1 / (6 * (R / (2 * V))) = V / (3 * R) := by field_simp; ring
    rw [e, div_le_iff₀ (by positivity)]
    have h1 : V ≤ R * N := by rw [hRd, hVd, hNd, ← pow_add]; exact se_pow_le b hb (by omega)
    nlinarith
  · have e : R / (2 * V) * V = R / 2 := by field_simp
    rw [e]; linarith
  · have hlog : 1 + Real.log N ≤ N := by have := Real.log_le_sub_one_of_pos hN0; linarith
    have h1 : 8 * J / (N + 1) ≤ R / (2 * V) * J / 2 := by
      rw [div_le_iff₀ (by positivity)]
      have h5 : (2 : ℝ) ^ 5 * V ≤ R * N := by
        refine le_trans (mul_le_mul_of_nonneg_right (se_two_pow b hb 5) hV0.le) ?_
        rw [hRd, hVd, hNd, ← pow_add, ← pow_add]; exact se_pow_le b hb (by omega)
      have e : R / (2 * V) * J / 2 * (N + 1) = J * (R * N + R) / (4 * V) := by field_simp; ring
      rw [e, le_div_iff₀ (by positivity)]
      nlinarith
    have h2 : (1 + Real.log N) / Hr b η ^ (-(15 : ℝ) / 100) ≤ R / (2 * V) * J / 2 := by
      have hl0 : 0 ≤ 1 + Real.log N := by
        have : 0 ≤ Real.log N := Real.log_nonneg (one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ b)))
        linarith
      refine (hδ _ hl0).trans ?_
      have h3 : (2 : ℝ) ^ 2 * V * (N * (b : ℝ) ^ m15) ≤ R * J := by
        refine le_trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (se_two_pow b hb 2) hV0.le) (by positivity)) ?_
        rw [hRd, hVd, hNd, hJd, ← pow_add, ← pow_add, ← pow_add, ← pow_add]
        exact se_pow_le b hb (by omega)
      have e : R / (2 * V) * J / 2 = R * J / (4 * V) := by field_simp; ring
      rw [e, le_div_iff₀ (by positivity)]
      have : (1 + Real.log N) * (b : ℝ) ^ m15 ≤ N * (b : ℝ) ^ m15 :=
        mul_le_mul_of_nonneg_right hlog (by positivity)
      nlinarith
    linarith
  · refine (hδ 8 (by norm_num)).trans ?_
    have e : R / (2 * V) * J / (b : ℝ) ^ lv = R * J / (2 * V * (b : ℝ) ^ lv) := by field_simp
    rw [e, le_div_iff₀ (by positivity)]
    have h3 : (2 : ℝ) ^ 4 * (V * (b : ℝ) ^ lv * (b : ℝ) ^ m15) ≤ R * J := by
      refine le_trans (mul_le_mul_of_nonneg_right (se_two_pow b hb 4) (by positivity)) ?_
      rw [hRd, hVd, hJd, ← pow_add, ← pow_add, ← pow_add, ← pow_add]
      exact se_pow_le b hb (by omega)
    nlinarith

/-- the exceptional-count certificate for label 1 (`w ≤ P`). -/
lemma se_restr_lab (b : ℕ) (hb : 2 ≤ b) (P v s w lv ns : ℕ) (hsP : s ≤ P) (hwP : w ≤ P)
    (hs : s = lv / ns) :
    2 * (1 / (6 * (((b ^ (P - s) : ℕ) : ℝ) / (2 * ((b ^ v : ℕ) : ℝ))))) * (b : ℝ) ^ w / (b : ℝ) ^ v
      ≤ (b : ℝ) ^ ((lv : ℝ) / ns) := by
  have hR : ((b ^ (P - s) : ℕ) : ℝ) = (b : ℝ) ^ (P - s) := by push_cast; rfl
  have hV : ((b ^ v : ℕ) : ℝ) = (b : ℝ) ^ v := by push_cast; rfl
  rw [hR, hV]
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hR0 : (0 : ℝ) < (b : ℝ) ^ (P - s) := by positivity
  have hV0 : (0 : ℝ) < (b : ℝ) ^ v := by positivity
  have e : 2 * (1 / (6 * ((b : ℝ) ^ (P - s) / (2 * (b : ℝ) ^ v)))) * (b : ℝ) ^ w / (b : ℝ) ^ v
      = 2 / 3 * ((b : ℝ) ^ w / (b : ℝ) ^ (P - s)) := by field_simp; ring
  rw [e]
  have h1 : (b : ℝ) ^ w / (b : ℝ) ^ (P - s) ≤ (b : ℝ) ^ s := by
    rw [div_le_iff₀ hR0, ← pow_add]; exact se_pow_le b hb (by omega)
  have h2 : (b : ℝ) ^ s ≤ (b : ℝ) ^ ((lv : ℝ) / ns) := by
    rw [← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ b)) ?_
    rw [hs]; exact Nat.cast_div_le
  have h3 : (0 : ℝ) ≤ (b : ℝ) ^ w / (b : ℝ) ^ (P - s) := by positivity
  nlinarith

/-- SUB-LEMMA (PROVED) `restricted_tests` (exceptional pairs and test plumbing): for a good pair,
`U = b^w` in the `T5` window and `V = b^v` in the `T1` window, the 2D test of
`Int.claim_block_deletion_fejer2` holds with `δ = H^{-.15}` off an exceptional set `Ex` (the pairs
with `h₁ U + h₂ V = 0`, label 1 only), of size `≤ 2 (1/(6ε)) U/V + 1` when label 1 and `V > U`, and
`≤ 1` otherwise (for label 1 below `U` the box excludes them since `L' V ≤ U`). Uses `T1` (`h₂ = 0`),
`T5` (`h₁ = 0`), `T3` (label 2) and `T4` (label 1). -/
theorem restricted_tests (b a η lv K k₁ k₂ w v Lx : ℕ) (hb : 2 ≤ b)
    (hgood : Good b a η lv K k₁ k₂) (hUR : UR b η lv w) (hVR : VR b η K v)
    (hLx : (b : ℝ) ^ Lx ≤ 3 * ((((b ^ lv) ^ 100 : ℕ)) : ℝ)) (lab : Bool) (ε : ℝ) (hε : 0 < ε)
    (hεN : 1 / (6 * ε) ≤ ((((b ^ lv) ^ 100 : ℕ)) : ℝ))
    (hlab : lab = true → v ≠ w ∧ (w < v ∨ (b : ℝ) ^ Lx * (b : ℝ) ^ v ≤ (b : ℝ) ^ w)) :
    ∃ Ex : Finset (ℤ × ℤ),
      ((Ex.card : ℝ) ≤ if lab = true ∧ w < v then 2 * (1 / (6 * ε)) * (b : ℝ) ^ w / (b : ℝ) ^ v + 1
        else 1) ∧
      ∀ h₁ h₂ : ℤ, |h₁| ≤ (⌊1 / (6 * ε)⌋₊ : ℤ) →
        |h₂| ≤ (⌊1 / (3 * (1 / ((b ^ Lx : ℕ) : ℝ)))⌋₊ : ℤ) → (h₁, h₂) ≠ (0, 0) → (h₁, h₂) ∉ Ex →
        Hr b η ^ (-(15 : ℝ) / 100) ≤ dist1 (h₁ * ((((a * (if lab then k₁ else k₂)) : ℕ) : ℝ)
          / (b : ℝ) ^ v) + h₂ * (((a * k₁ : ℕ) : ℝ) / (b : ℝ) ^ w)) := by
  obtain ⟨hT1a, hT1b, _hT2, hT3, hT4, hT5⟩ := hgood
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
  have hHr1 := Hr_one_le b η hb
  set M1 : ℕ := ⌊1 / (6 * ε)⌋₊ with hM1
  set M2 : ℕ := ⌊1 / (3 * (1 / ((b ^ Lx : ℕ) : ℝ)))⌋₊ with hM2
  set Nn : ℕ := (b ^ lv) ^ 100 with hNn
  set Lr : ℝ := ((b ^ Lx : ℕ) : ℝ) with hLr
  have hLr0 : 0 < Lr := by rw [hLr]; exact_mod_cast (show 0 < b ^ Lx by positivity)
  have hLrb : Lr = (b : ℝ) ^ Lx := by rw [hLr]; push_cast; rfl
  have hM1N : (M1 : ℝ) ≤ Nn := (Nat.floor_le (by positivity)).trans hεN
  have hM1e : (M1 : ℝ) ≤ 1 / (6 * ε) := Nat.floor_le (by positivity)
  have hM2L : (M2 : ℝ) ≤ Lr / 3 := by
    have := Nat.floor_le (show (0 : ℝ) ≤ 1 / (3 * (1 / Lr)) by positivity)
    rw [hM2]; refine this.trans (le_of_eq ?_); field_simp
  have hM2N : (M2 : ℝ) ≤ Nn := by rw [← hLrb] at hLx; linarith
  have hNbz : Nb b lv = (Nn : ℤ) := by unfold Nb; rfl
  have hbd1 : ∀ h : ℤ, |h| ≤ (M1 : ℤ) → |h| ≤ Nb b lv := by
    intro h hh; rw [hNbz]
    have : (M1 : ℤ) ≤ (Nn : ℤ) := by exact_mod_cast (show (M1 : ℝ) ≤ (Nn : ℝ) from hM1N)
    linarith
  have hbd2 : ∀ h : ℤ, |h| ≤ (M2 : ℤ) → |h| ≤ Nb b lv := by
    intro h hh; rw [hNbz]
    have : (M2 : ℤ) ≤ (Nn : ℤ) := by exact_mod_cast (show (M2 : ℝ) ≤ (Nn : ℝ) from hM2N)
    linarith
  set kl : ℕ := if lab then k₁ else k₂ with hkl
  have hT1l : T1 b a η lv K kl := by rw [hkl]; split_ifs; exacts [hT1a, hT1b]
  -- the exceptional set
  set Bq : ℤ := ((b : ℤ) ^ (v - w)) with hBq
  set R : ℤ := (M1 : ℤ) / Bq with hR
  set Ex : Finset (ℤ × ℤ) := if lab = true ∧ w < v then
      (Icc (-R) R).image (fun h₂ : ℤ => (-h₂ * Bq, h₂)) else ∅ with hEx
  have hBq0 : 0 < Bq := by rw [hBq]; positivity
  refine ⟨Ex, ?_, ?_⟩
  · split_ifs with hc
    · rw [hEx, if_pos hc]
      refine (Nat.cast_le.mpr card_image_le).trans ?_
      rw [Int.card_Icc]
      have hR0 : 0 ≤ R := by rw [hR]; exact Int.ediv_nonneg (by positivity) hBq0.le
      have e1 : ((R + 1 - -R).toNat : ℝ) = 2 * (R : ℝ) + 1 := by
        have : R + 1 - -R = 2 * R + 1 := by ring
        rw [this]
        have h2 : (0 : ℤ) ≤ 2 * R + 1 := by linarith
        rw [show (((2 * R + 1).toNat : ℕ) : ℝ) = (((2 * R + 1).toNat : ℤ) : ℝ) by norm_cast,
          Int.toNat_of_nonneg h2]
        push_cast; ring
      rw [e1]
      have hRB : (R : ℝ) * Bq ≤ M1 := by
        have := Int.ediv_mul_le (M1 : ℤ) hBq0.ne'
        rw [← hR] at this; exact_mod_cast this
      have hBqr : (Bq : ℝ) = (b : ℝ) ^ v / (b : ℝ) ^ w := by
        rw [hBq]; push_cast; rw [pow_sub₀ _ hb0.ne' hc.2.le]; field_simp
      have hBq0r : (0 : ℝ) < Bq := by exact_mod_cast hBq0
      have : (R : ℝ) ≤ (1 / (6 * ε)) * (b : ℝ) ^ w / (b : ℝ) ^ v := by
        have h1 : (R : ℝ) ≤ M1 / Bq := by rw [le_div_iff₀ hBq0r]; exact hRB
        refine h1.trans ?_
        rw [hBqr, div_div_eq_mul_div]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hM1e (by positivity))
          (by positivity)
      have e2 : 2 * (1 / (6 * ε)) * (b : ℝ) ^ w / (b : ℝ) ^ v
          = 2 * ((1 / (6 * ε)) * (b : ℝ) ^ w / (b : ℝ) ^ v) := by ring
      linarith
    · rw [hEx, if_neg hc]; simp
  · intro h₁ h₂ hh₁ hh₂ hne hnEx
    have hδ5 : Hr b η ^ (-(15 : ℝ) / 100) ≤ Hr b η ^ (-(5 : ℝ) / 1000) :=
      Real.rpow_le_rpow_of_exponent_le hHr1 (by norm_num)
    by_cases h20 : h₂ = 0
    · have h10 : h₁ ≠ 0 := by rintro rfl; exact hne (by rw [h20])
      have := hT1l v hVR h₁ h10 (hbd1 h₁ hh₁)
      convert this using 2
      rw [h20]; push_cast; ring
    by_cases h10 : h₁ = 0
    · have := hT5 w hUR h₂ h20 (hbd2 h₂ hh₂)
      refine hδ5.trans (this.trans (le_of_eq ?_))
      congr 1
      rw [h10]; push_cast; ring
    cases hlb : lab
    · have := hT3 w v hUR hVR h₂ h₁ h20 h10 (hbd2 h₂ hh₂) (hbd1 h₁ hh₁)
      convert this using 2
      simp only [hkl, hlb, Bool.false_eq_true, ↓reduceIte]
      push_cast; ring
    · obtain ⟨hvw, hpos⟩ := hlab hlb
      have hnz : (h₂ : ℝ) / (b : ℝ) ^ w + (h₁ : ℝ) / (b : ℝ) ^ v ≠ 0 := by
        intro h0
        have hU0 : (0 : ℝ) < (b : ℝ) ^ w := by positivity
        have hV0 : (0 : ℝ) < (b : ℝ) ^ v := by positivity
        have key : (h₂ : ℝ) * (b : ℝ) ^ v + (h₁ : ℝ) * (b : ℝ) ^ w = 0 := by
          field_simp at h0; linarith
        by_cases hwv : w < v
        · apply hnEx
          have hc : lab = true ∧ w < v := ⟨hlb, hwv⟩
          rw [hEx, if_pos hc, mem_image]
          have hsplit : (b : ℝ) ^ v = (b : ℝ) ^ w * (Bq : ℝ) := by
            rw [hBq]; push_cast; rw [← pow_add]; congr 1; omega
          have hh1 : (h₁ : ℝ) = -(h₂ : ℝ) * Bq := by
            rw [hsplit] at key
            have : (b : ℝ) ^ w * ((h₂ : ℝ) * Bq + h₁) = 0 := by linarith
            rcases mul_eq_zero.mp this with h | h
            · linarith
            · linarith
          have hh1z : h₁ = -h₂ * Bq := by exact_mod_cast hh1
          refine ⟨h₂, ?_, by rw [hh1z]⟩
          rw [mem_Icc]
          have habs : |h₂| * Bq ≤ (M1 : ℤ) := by
            have : |h₁| = |h₂| * Bq := by rw [hh1z, abs_mul, abs_neg, abs_of_pos hBq0]
            rw [← this]; exact hh₁
          have := Int.le_ediv_of_mul_le hBq0 habs
          rw [← hR] at this
          exact abs_le.mp this
        · have hvw' : v < w := by omega
          have hX : (b : ℝ) ^ Lx * (b : ℝ) ^ v ≤ (b : ℝ) ^ w := by
            rcases hpos with h | h
            · exact absurd h hwv
            · exact h
          have habs : |(h₂ : ℝ)| * (b : ℝ) ^ v = |(h₁ : ℝ)| * (b : ℝ) ^ w := by
            have : (h₂ : ℝ) * (b : ℝ) ^ v = -((h₁ : ℝ) * (b : ℝ) ^ w) := by linarith
            rw [← abs_of_pos hV0, ← abs_of_pos hU0, ← abs_mul, ← abs_mul, this, abs_neg]
          have h1r : (1 : ℝ) ≤ |(h₁ : ℝ)| := by
            have : (1 : ℤ) ≤ |h₁| := Int.one_le_abs h10
            exact_mod_cast this
          have hh2r : |(h₂ : ℝ)| ≤ (M2 : ℝ) := by
            have : |h₂| ≤ (M2 : ℤ) := hh₂
            exact_mod_cast this
          have h3 : (b : ℝ) ^ Lx * (b : ℝ) ^ v ≤ |(h₂ : ℝ)| * (b : ℝ) ^ v := by
            rw [habs]
            calc (b : ℝ) ^ Lx * (b : ℝ) ^ v ≤ (b : ℝ) ^ w := hX
              _ ≤ |(h₁ : ℝ)| * (b : ℝ) ^ w := by nlinarith
          have h4 : (b : ℝ) ^ Lx ≤ |(h₂ : ℝ)| := le_of_mul_le_mul_right h3 hV0
          rw [← hLrb] at h4
          linarith
      have := hT4 w v hUR hVR h₂ h₁ h20 h10 (hbd2 h₂ hh₂) (hbd1 h₁ hh₁) hnz
      convert this using 2
      simp only [hkl, hlb, ↓reduceIte]
      push_cast; ring

/-- SUB-LEMMA (PROVED) `schedule_explicit` (the explicit schedule): endpoints `E` (`v₀ + j⌊η/q₂⌋`
and `e`), retained endpoint `U = b^w` in the `T5` window, an injective coordinate assignment `σ`,
the interval coordinate `[0, Δ)`, the bottom coordinate (multiples of `b^{v₀}`), restricted
coordinates `{τ < J : ‖a k_i τ / V‖ ≤ ε}` with `ε b^v < b^{p - s}` (so the deletion restriction holds by
`PL.dist1_restr`), free coordinates `[0, J)`; uniform laws; for the free / interval / bottom
coordinates the one-draw arc count (from `PL.free_arc_count` with `T5`, `T2`), for the restricted
ones the certificate of the parameters (window `VR`, `ε` range, position of `V` relative to `U`,
the exceptional-count and Erdős–Turán size conditions). -/
theorem schedule_explicit (b : ℕ) (hb : 2 ≤ b) (P : Polynomial ℤ) (hd : P.natDegree = 1)
    (hlead : 0 < P.leadingCoeff) (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ)
    (q₁ : ℕ) (hq₁ : 1 ≤ q₁) :
    ∃ q₂₁ : ℕ, ∀ q₂, q₂₁ ≤ q₂ → ∃ K'' : ℕ, D < K'' + 1 ∧ ∀ ns : ℕ, 1 ≤ ns → ∃ Emax : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∃ η₀ : ℕ,
      ∀ η, η₀ ≤ η → ∀ X K : ℕ, Hr b η ^ 2 ≤ K → K ≤ X → K ≤ b ^ (q₁ * (η + 1)) →
        ∀ k₁ ∈ Ico K (2 * K), ∀ k₂ ∈ Ico K (2 * K),
        Good b (P.coeff 1).toNat η (η / q₂) K k₁ k₂ → ∀ x₀ : ℕ, X ≤ x₀ →
        ∃ E : Finset ℕ, ∃ w ∈ E, v0L η ∈ E ∧ (∀ v ∈ E, v0L η ≤ v ∧ v ≤ eH b K η) ∧
          E.sup id = eH b K η ∧ E.card ≤ Emax ∧ η / q₂ ≤ w - prevE E w ∧
          w - prevE E w ≤ 2 * (η / q₂) ∧ UR b η (η / q₂) w ∧ 3 ≤ b ^ (w - prevE E w) ∧
        ∃ σ : Bool × ℕ → Fin (K'' + 1),
        ∃ T : ℕ → Fin (K'' + 1) → Finset ℤ, ∃ π : ℕ → Fin (K'' + 1) → ℤ → ℝ,
          (∀ t i τ, 0 ≤ π t i τ) ∧ (∀ t i, ∑ τ ∈ T t i, π t i τ = 1) ∧
          (∀ t i, ∀ τ ∈ T t i, |τ| ≤ ((Jη b η : ℕ) : ℤ)) ∧
          (∀ t, ∀ τ ∈ T t 0, 0 ≤ τ ∧ τ < (ΔH b (P.coeff 1).toNat K η : ℤ)) ∧
          (∀ t, ∀ p ∈ delSet E w, p.2 = v0L η → ∀ τ ∈ T t (σ p), ((b ^ v0L η : ℕ) : ℤ) ∣ τ) ∧
          (∀ t, ∀ p ∈ delSet E w, p.2 ≠ v0L η → ∀ τ ∈ T t (σ p), ∃ D : ℤ,
              |D| < ((b ^ (prevE E p.2 - (η / q₂) / ns) : ℕ) : ℤ) ∧
              ((b ^ p.2 : ℕ) : ℤ) ∣ (((P.coeff 1).toNat * (if p.1 then k₁ else k₂) : ℕ) : ℤ) * τ - D) ∧
          (∀ t i, (T t i).Nonempty ∧ (∀ τ ∈ T t i, π t i τ = ((T t i).card : ℝ)⁻¹) ∧
            ((∀ c : ℝ, (((T t i).filter (fun τ : ℤ => Int.fract ((τ : ℝ) *
                ((((P.coeff 1).toNat * k₁ : ℕ) : ℝ) / (b : ℝ) ^ w) - c)
                  < 1 / ((b ^ (w - prevE E w) : ℕ) : ℝ))).card : ℝ)
              ≤ C * (b : ℝ) ^ (((η / q₂ : ℕ) : ℝ) / ns) * ((T t i).card : ℝ)
                / ((b ^ (w - prevE E w) : ℕ) : ℝ)) ∨
            ∃ lab : Bool, ∃ v : ℕ, ∃ ε : ℝ,
              T t i = ((range (Jη b η)).filter (fun τ : ℕ => dist1 ((τ : ℝ) *
                ((((P.coeff 1).toNat * (if lab then k₁ else k₂) : ℕ) : ℝ) / (b : ℝ) ^ v)) ≤ ε)).image
                  (fun τ : ℕ => (τ : ℤ)) ∧
              VR b η K v ∧ 0 < ε ∧ ε ≤ 1 / 6 ∧
              1 / (6 * ε) ≤ ((((b ^ (η / q₂)) ^ 100 : ℕ)) : ℝ) ∧
              (lab = true → v ≠ w ∧ (w < v ∨ (b : ℝ) ^ (w - prevE E w) * (b : ℝ) ^ v ≤ (b : ℝ) ^ w)) ∧
              (lab = true → w < v →
                2 * (1 / (6 * ε)) * (b : ℝ) ^ w / (b : ℝ) ^ v ≤ (b : ℝ) ^ (((η / q₂ : ℕ) : ℝ) / ns)) ∧
              8 * (Jη b η : ℝ) / ((((b ^ (η / q₂)) ^ 100 : ℕ) : ℝ) + 1)
                + (1 + Real.log ((((b ^ (η / q₂)) ^ 100 : ℕ)) : ℝ)) / Hr b η ^ (-(15 : ℝ) / 100)
                  ≤ ε * Jη b η ∧
              8 / Hr b η ^ (-(15 : ℝ) / 100) ≤ ε * Jη b η / ((b ^ (w - prevE E w) : ℕ) : ℝ))) := by
  have ha : 1 ≤ (P.coeff 1).toNat := by
    have hc : P.coeff 1 = P.leadingCoeff := by rw [Polynomial.leadingCoeff, hd]
    rw [hc]; omega
  set a := (P.coeff 1).toNat with ha_def
  refine ⟨1000000, fun q₂ hq₂ => ?_⟩
  refine ⟨2 * (4 * q₂ * (q₁ + 1)) + D + 3, by omega, fun ns hns => ?_⟩
  refine ⟨4 * q₂ * (q₁ + 1) + 1, 3, by norm_num, 100000 * (q₂ + a + 1), ?_⟩
  intro η hη X K hK hKX hKq k₁ hk₁ k₂ hk₂ hgood x₀ hx₀
  set Em := 4 * q₂ * (q₁ + 1) with hEm
  set K'' := 2 * Em + D + 3 with hK''
  set lv := η / q₂ with hlv
  set v₀ := v0L η with hv₀
  set e := eH b K η with he
  set s := lv / ns with hs
  have hv₀d : v₀ = η / 100 + 1 := rfl
  have hq₂0 : 0 < q₂ := by omega
  have hη1 : 100000 * q₂ + 100000 * a + 100000 ≤ η := by
    have : 100000 * (q₂ + a + 1) = 100000 * q₂ + 100000 * a + 100000 := by ring
    omega
  have hqlv : q₂ * lv ≤ η := Nat.mul_div_le η q₂
  have hdm : q₂ * lv + η % q₂ = η := Nat.div_add_mod η q₂
  have hmod := Nat.mod_lt η hq₂0
  have hlv6 : 1000000 * lv ≤ η := by
    have : 1000000 * lv ≤ q₂ * lv := Nat.mul_le_mul_right _ hq₂
    omega
  have hlv5 : 5 ≤ lv := by
    rw [hlv, Nat.le_div_iff_mul_le hq₂0]; omega
  have hlv0 : 0 < lv := by omega
  -- the size of `K`
  have hK2 : b ^ (2 * η) ≤ K := by
    have h1 : ((b ^ (2 * η) : ℕ) : ℝ) ≤ (K : ℝ) := by
      refine le_trans (le_of_eq ?_) hK
      unfold Hr; push_cast; rw [← pow_mul, Nat.mul_comm]
    exact_mod_cast h1
  have hlogK : 2 * η ≤ Nat.log b K := Nat.le_log_of_pow_le (by omega) hK2
  have hlogK' : Nat.log b K ≤ q₁ * (η + 1) := by
    have := Nat.log_mono_right (b := b) hKq; rwa [Nat.log_pow (by omega)] at this
  have hK0 : 1 ≤ K := le_trans (Nat.one_le_pow _ _ (by omega)) hK2
  have hed : e = Nat.log b K + η / 100 := rfl
  have hle : v₀ + lv ≤ e := by rw [hed, hv₀d]; omega
  set m := (e - v₀) / lv with hm
  have hmEm : m ≤ Em := by
    rw [hm]; apply Nat.div_le_of_le_mul
    have h1 : η ≤ 2 * (q₂ * lv) := by
      have : q₂ ≤ q₂ * lv := Nat.le_mul_of_pos_right _ hlv0
      omega
    have h2 : e ≤ (q₁ + 1) * (2 * η) := by
      have : q₁ ≤ q₁ * η := Nat.le_mul_of_pos_right _ (by omega)
      have e2 : (q₁ + 1) * (2 * η) = 2 * (q₁ * η) + 2 * η := by ring
      have e3 : q₁ * (η + 1) = q₁ * η + q₁ := by ring
      omega
    calc e - v₀ ≤ e := Nat.sub_le _ _
      _ ≤ (q₁ + 1) * (2 * η) := h2
      _ ≤ (q₁ + 1) * (2 * (2 * (q₂ * lv))) := Nat.mul_le_mul_left _ (by omega)
      _ = lv * Em := by rw [hEm]; ring
  set E := apE v₀ e lv with hE
  -- the retained endpoint `w`: the least `v₀ + j ℓ` with `100 w ≥ 5 η`
  obtain ⟨A, hA⟩ : ∃ A, A = 5 * η - 100 * v₀ := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = 100 * lv := ⟨_, rfl⟩
  obtain ⟨jw, hjw⟩ : ∃ jw, jw = (A + B - 1) / B := ⟨_, rfl⟩
  obtain ⟨rr, hrr⟩ : ∃ rr, rr = (A + B - 1) % B := ⟨_, rfl⟩
  have hB0 : 0 < B := by omega
  have hjwd : B * jw + rr = A + B - 1 := by rw [hjw, hrr]; exact Nat.div_add_mod _ _
  have hjwr : rr < B := by rw [hrr]; exact Nat.mod_lt _ hB0
  have hA0 : 0 < A := by omega
  have hBj1 : A ≤ B * jw := by omega
  have hBj2 : B * jw < A + B := by omega
  have hBj : B * jw = 100 * (jw * lv) := by rw [hB]; ring
  have hjw1 : 1 ≤ jw := by
    rcases Nat.eq_zero_or_pos jw with h | h
    · rw [h, Nat.mul_zero] at hBj1; omega
    · exact h
  have hjwm : jw < m := by
    have : jw + 1 ≤ m := by
      rw [hm, Nat.le_div_iff_mul_le hlv0]
      have : (jw + 1) * lv = jw * lv + lv := by ring
      omega
    omega
  set w := apV v₀ e lv jw with hw
  have hwd : w = v₀ + jw * lv := apV_lt_m v₀ e lv jw hjwm
  have hwE : w ∈ E := (mem_apE v₀ e lv w).mpr ⟨jw, hjwm.le, rfl⟩
  have hpw : prevE E w = v₀ + (jw - 1) * lv := by
    rw [hw, hE, apE_prev v₀ e lv hlv0 jw hjw1 hjwm.le, apV_lt_m v₀ e lv _ (by omega)]
  have hgw : w - prevE E w = lv := by
    rw [hpw, hwd]
    have : (jw - 1) * lv + lv = jw * lv := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hjw1]
    omega
  have hw100 : 5 * η ≤ 100 * w ∧ 100 * w < 100 * lv + 5 * η := by
    rw [hwd]; omega
  have hUR : UR b η lv w := by
    constructor
    · refine se_Hr_le b η hb _ w ?_
      have : ((5 * η : ℕ) : ℝ) ≤ ((100 * w : ℕ) : ℝ) := by exact_mod_cast hw100.1
      push_cast at this; linarith
    · refine se_lt_Hr_mul b η hb _ w lv ?_
      have : ((100 * w : ℕ) : ℝ) < ((100 * lv + 5 * η : ℕ) : ℝ) := by exact_mod_cast hw100.2
      push_cast at this; linarith
  have hle_prev : ∀ u v, u ∈ E → u < v → u ≤ prevE E v := fun u v hu huv => by
    unfold prevE; exact le_sup (f := id) (mem_filter.mpr ⟨hu, huv⟩)
  -- numerics
  have hm5 : (η : ℝ) * ((5 : ℝ) / 1000) ≤ ((5 * η / 1000 + 1 : ℕ) : ℝ) := by
    have h1 : 5 * η < 1000 * (5 * η / 1000 + 1) := by omega
    have h2 : ((5 * η : ℕ) : ℝ) < ((1000 * (5 * η / 1000 + 1) : ℕ) : ℝ) := by exact_mod_cast h1
    push_cast at h2 ⊢; linarith
  have hm15 : (η : ℝ) * ((15 : ℝ) / 100) ≤ ((15 * η / 100 + 1 : ℕ) : ℝ) := by
    have h1 : 15 * η < 100 * (15 * η / 100 + 1) := by omega
    have h2 : ((15 * η : ℕ) : ℝ) < ((100 * (15 * η / 100 + 1) : ℕ) : ℝ) := by exact_mod_cast h1
    push_cast at h2 ⊢; linarith
  have hN : (b ^ lv) ^ 100 = b ^ (lv * 100) := by rw [← pow_mul]
  have h8L := se_8L b lv hb (by omega)
  have hJd : Jη b η = b ^ (18 * η / 100) := rfl
  have hNbz : Nb b lv = (((b ^ lv) ^ 100 : ℕ) : ℤ) := rfl
  have hρ1 : (1 : ℝ) ≤ (b : ℝ) ^ (((lv : ℕ) : ℝ) / ns) :=
    Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ b)) (by positivity)
  have hL0 : 0 < b ^ lv := by positivity
  obtain ⟨_hT1a, _hT1b, hT2, _hT3, _hT4, hT5⟩ := hgood
  set ξ : ℝ := ((a * k₁ : ℕ) : ℝ) / (b : ℝ) ^ w with hξ
  have hT5' : ∀ m' : ℕ, 1 ≤ m' → m' ≤ (b ^ lv) ^ 100 →
      Hr b η ^ (-(5 : ℝ) / 1000) ≤ dist1 ((m' : ℝ) * (((1 : ℕ) : ℝ) * ξ)) := by
    intro m' h1 h2
    have := hT5 w hUR (m' : ℤ) (by exact_mod_cast (show m' ≠ 0 by omega))
      (by rw [hNbz, abs_of_nonneg (by positivity)]; exact_mod_cast h2)
    convert this using 2
    rw [hξ]; push_cast; ring
  -- the generic free count
  have hcount : ∀ (sc n : ℕ), 0 < sc → ∀ (δ : ℝ), 0 < δ →
      (∀ m' : ℕ, 1 ≤ m' → m' ≤ (b ^ lv) ^ 100 → δ ≤ dist1 ((m' : ℝ) * ((sc : ℝ) * ξ))) →
      ((((b ^ lv) ^ 100 : ℕ) : ℝ) / δ ≤ n / ((b ^ lv : ℕ) : ℝ)) →
      ∀ c : ℝ, ((((range n).image (fun m' : ℕ => ((sc * m' : ℕ) : ℤ))).filter
        (fun τ : ℤ => Int.fract ((τ : ℝ) * ξ - c) < 1 / ((b ^ lv : ℕ) : ℝ))).card : ℝ)
        ≤ 3 * (b : ℝ) ^ (((lv : ℕ) : ℝ) / ns)
          * (((range n).image (fun m' : ℕ => ((sc * m' : ℕ) : ℤ))).card : ℝ) / ((b ^ lv : ℕ) : ℝ) := by
    intro sc n hsc δ hδ htest hn c
    refine (se_free sc n ((b ^ lv) ^ 100) (b ^ lv) hL0 hsc ξ δ c hδ htest h8L hn).trans ?_
    have h0 : (0 : ℝ) ≤ 3 * (((range n).image (fun m' : ℕ => ((sc * m' : ℕ) : ℤ))).card : ℝ)
        / ((b ^ lv : ℕ) : ℝ) := by positivity
    calc 3 * (((range n).image (fun m' : ℕ => ((sc * m' : ℕ) : ℤ))).card : ℝ) / ((b ^ lv : ℕ) : ℝ)
        = 1 * (3 * (((range n).image (fun m' : ℕ => ((sc * m' : ℕ) : ℤ))).card : ℝ)
          / ((b ^ lv : ℕ) : ℝ)) := by ring
      _ ≤ (b : ℝ) ^ (((lv : ℕ) : ℝ) / ns) * (3 * (((range n).image
          (fun m' : ℕ => ((sc * m' : ℕ) : ℤ))).card : ℝ) / ((b ^ lv : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right hρ1 h0
      _ = _ := by ring
  have hδ5 : (0 : ℝ) < Hr b η ^ (-(5 : ℝ) / 1000) := by have := Hr_pos b η hb; positivity
  have hδ15 : (0 : ℝ) < Hr b η ^ (-(15 : ℝ) / 100) := by have := Hr_pos b η hb; positivity
  have hneg5 : (-(5 : ℝ) / 1000) = -((5 : ℝ) / 1000) := by ring
  have hneg15 : (-(15 : ℝ) / 100) = -((15 : ℝ) / 100) := by ring
  -- the three free kinds of coordinates
  set Tint : Finset ℤ := (range (b ^ (η / 150))).image (fun m' : ℕ => ((1 * m' : ℕ) : ℤ)) with hTint
  set Tfree : Finset ℤ := (range (Jη b η)).image (fun m' : ℕ => ((1 * m' : ℕ) : ℤ)) with hTfree
  set Tbot : Finset ℤ := (range (b ^ (18 * η / 100 - v₀))).image
    (fun m' : ℕ => ((b ^ v₀ * m' : ℕ) : ℤ)) with hTbot
  have hcInt := hcount 1 (b ^ (η / 150)) one_pos _ hδ5 hT5' (by
    rw [hneg5, hN]
    exact se_hn b η hb _ _ hm5 (lv * 100) lv (η / 150) (by omega))
  have hcFree := hcount 1 (Jη b η) one_pos _ hδ5 hT5' (by
    rw [hneg5, hN, hJd]
    exact se_hn b η hb _ _ hm5 (lv * 100) lv (18 * η / 100) (by omega))
  have hV0R : V0R b η lv v₀ := by
    constructor
    · refine se_Hr_le b η hb _ v₀ ?_
      have : ((η : ℕ) : ℝ) ≤ ((100 * v₀ : ℕ) : ℝ) := by exact_mod_cast (by omega : η ≤ 100 * v₀)
      push_cast at this; linarith
    · refine se_lt_Hr_mul b η hb _ v₀ lv ?_
      have : ((100 * v₀ : ℕ) : ℝ) < ((100 * lv + η : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 100 * v₀ < 100 * lv + η)
      push_cast at this; linarith
  have hcBot := hcount (b ^ v₀) (b ^ (18 * η / 100 - v₀)) (by positivity) _ hδ15 (by
    intro m' h1 h2
    have := hT2 w v₀ hUR hV0R (m' : ℤ) (by exact_mod_cast (show m' ≠ 0 by omega))
      (by rw [hNbz, abs_of_nonneg (by positivity)]; exact_mod_cast h2)
    convert this using 2
    rw [hξ]; push_cast; ring) (by
    rw [hneg15, hN]
    exact se_hn b η hb _ _ hm15 (lv * 100) lv (18 * η / 100 - v₀) (by omega))
  -- the interval coordinate fits in `[0, Δ)`
  have hΔ : b ^ (η / 150) ≤ ΔH b a K η := by
    unfold ΔH WH gH
    rw [Nat.le_div_iff_mul_le (by positivity)]
    have h1 : 2 * a < b ^ (2 * a) :=
      lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left hb _)
    have h2 : K < b ^ (Nat.log b K + 1) := Nat.lt_pow_succ_log_self (by omega) K
    calc b ^ (η / 150) * (2 * a * K)
        ≤ b ^ (η / 150) * (b ^ (2 * a) * b ^ (Nat.log b K + 1)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul h1.le h2.le)
      _ = b ^ (η / 150 + 2 * a + (Nat.log b K + 1)) := by rw [pow_add, pow_add]; ring
      _ ≤ b ^ (eH b K η - η / 1000) := Nat.pow_le_pow_right (by omega) (by unfold eH; omega)
  have hΔJ : b ^ (η / 150) ≤ Jη b η := by rw [hJd]; exact Nat.pow_le_pow_right (by omega) (by omega)
  have hbotJ : ∀ m' : ℕ, m' < b ^ (18 * η / 100 - v₀) → b ^ v₀ * m' < Jη b η := by
    intro m' hm'
    rw [hJd, show 18 * η / 100 = v₀ + (18 * η / 100 - v₀) by omega, pow_add]
    exact Nat.mul_lt_mul_of_pos_left hm' (by positivity)
  -- the restricted coordinates
  set εf : ℕ → ℝ := fun v => ((b ^ (prevE E v - s) : ℕ) : ℝ) / (2 * ((b ^ v : ℕ) : ℝ)) with hεf
  set Tres : Bool → ℕ → Finset ℤ := fun lab v => ((range (Jη b η)).filter (fun τ : ℕ => dist1 ((τ : ℝ) *
      (((a * (if lab then k₁ else k₂) : ℕ) : ℝ) / (b : ℝ) ^ v)) ≤ εf v)).image
        (fun τ : ℕ => (τ : ℤ)) with hTres
  -- facts on a deleted endpoint `v ≠ v₀`
  have hres : ∀ v ∈ E, v ≠ v₀ → s ≤ prevE E v ∧ prevE E v + lv ≤ v ∧ v < prevE E v + 2 * lv ∧
      v₀ < v := by
    intro v hv hv0
    obtain ⟨j, hj, rfl⟩ := (mem_apE v₀ e lv v).mp hv
    have hj1 : 1 ≤ j := by
      rcases Nat.eq_zero_or_pos j with h | h
      · rw [h, apV_zero v₀ e lv hlv0 hle] at hv0; exact absurd rfl hv0
      · exact h
    rw [hE, apE_prev v₀ e lv hlv0 j hj1 hj]
    have hg := apV_gap v₀ e lv hlv0 j hj1 hj
    have hb1 := apV_bounds v₀ e lv hlv0 hle (j - 1) (by omega)
    have hsl : s ≤ lv := Nat.div_le_self _ _
    refine ⟨by omega, by omega, by omega, by omega⟩
  have hEb : ∀ v ∈ E, v₀ ≤ v ∧ v ≤ e := by
    intro v hv
    obtain ⟨j, hj, rfl⟩ := (mem_apE v₀ e lv v).mp hv
    exact apV_bounds v₀ e lv hlv0 hle j hj
  -- the coordinate assignment and the draw sets
  have hσlt : ∀ p : Bool × ℕ, min (1 + 2 * ((p.2 - v₀) / lv) + (if p.1 then 1 else 0)) K'' < K'' + 1 :=
    fun p => Nat.lt_succ_of_le (min_le_right _ _)
  set σ : Bool × ℕ → Fin (K'' + 1) := fun p =>
    ⟨min (1 + 2 * ((p.2 - v₀) / lv) + (if p.1 then 1 else 0)) K'', hσlt p⟩ with hσ
  set Tsel : Fin (K'' + 1) → Finset ℤ := fun i =>
    if (i : ℕ) = 0 then Tint else
      if (decide (((i : ℕ) - 1) % 2 = 1), apV v₀ e lv (((i : ℕ) - 1) / 2)) ∈ delSet E w then
        (if apV v₀ e lv (((i : ℕ) - 1) / 2) = v₀ then Tbot
          else Tres (decide (((i : ℕ) - 1) % 2 = 1)) (apV v₀ e lv (((i : ℕ) - 1) / 2)))
      else Tfree with hTsel
  have hdec : ∀ p ∈ delSet E w, Tsel (σ p) = if p.2 = v₀ then Tbot else Tres p.1 p.2 := by
    intro p hp
    obtain ⟨lab, v⟩ := p
    have hvE : v ∈ E := ((mem_delSet E w _).mp hp).1
    obtain ⟨j, hj, hjv⟩ := (mem_apE v₀ e lv v).mp hvE
    have hidx : (v - v₀) / lv = j := by rw [← hjv]; exact apV_idx v₀ e lv hlv0 j hj
    have hσv : ((σ (lab, v) : Fin (K'' + 1)) : ℕ) = 1 + 2 * j + (if lab then 1 else 0) := by
      show min _ _ = _
      simp only [hidx]
      cases lab <;> simp <;> omega
    have h1 : (1 + 2 * j + (if lab then 1 else 0)) ≠ 0 := by cases lab <;> simp
    have h2 : decide ((1 + 2 * j + (if lab then 1 else 0) - 1) % 2 = 1) = lab := by
      cases lab <;> simp <;> omega
    have h3 : (1 + 2 * j + (if lab then 1 else 0) - 1) / 2 = j := by cases lab <;> simp <;> omega
    simp only [hTsel, hσv]
    rw [if_neg h1, h2, h3, hjv, if_pos hp]
  have hT0 : Tsel 0 = Tint := by simp [hTsel]
  have hcases : ∀ i, Tsel i = Tint ∨ Tsel i = Tfree ∨ Tsel i = Tbot ∨
      ∃ lab v, (lab, v) ∈ delSet E w ∧ v ≠ v₀ ∧ Tsel i = Tres lab v := by
    intro i
    simp only [hTsel]
    split_ifs with h0 hd hv
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr ⟨_, _, hd, hv, rfl⟩))
    · exact Or.inr (Or.inl rfl)
  have hVR : ∀ v ∈ E, VR b η K v := by
    intro v hv
    obtain ⟨h1, h2⟩ := hEb v hv
    constructor
    · refine se_Hr_le b η hb _ v ?_
      have : ((η : ℕ) : ℝ) ≤ ((100 * v : ℕ) : ℝ) := by exact_mod_cast (by omega : η ≤ 100 * v)
      push_cast at this; linarith
    · have hb0 : (0 : ℝ) ≤ b := by positivity
      have e1 : (b : ℝ) ^ v ≤ (b : ℝ) ^ (Nat.log b K) * (b : ℝ) ^ (η / 100) := by
        rw [← pow_add]; exact se_pow_le b hb (by omega)
      have e2 : (b : ℝ) ^ (Nat.log b K) ≤ K := by
        exact_mod_cast Nat.pow_log_le_self b (by omega : K ≠ 0)
      have e3 : (b : ℝ) ^ (η / 100) ≤ Hr b η ^ ((1 : ℝ) / 100) := by
        refine se_le_Hr b η hb _ _ ?_
        have := (Nat.cast_div_le (m := η) (n := 100) (α := ℝ))
        push_cast at this ⊢; linarith
      refine e1.trans ?_
      exact mul_le_mul e2 e3 (by positivity) (by positivity)
  have hJ0 : 0 < Jη b η := by rw [hJd]; positivity
  have hεf0 : ∀ v, 0 < εf v := fun v => by simp only [hεf]; positivity
  have hne : ∀ i, (Tsel i).Nonempty := by
    intro i
    rcases hcases i with h | h | h | ⟨lab, v, _, _, h⟩ <;> rw [h]
    · exact (nonempty_range_iff.mpr (by positivity)).image _
    · exact (nonempty_range_iff.mpr (by omega)).image _
    · exact (nonempty_range_iff.mpr (by positivity)).image _
    · refine ⟨0, mem_image.mpr ⟨0, mem_filter.mpr ⟨mem_range.mpr hJ0, ?_⟩, rfl⟩⟩
      simp only [Nat.cast_zero, zero_mul]
      unfold dist1; simp only [round_zero, Int.cast_zero, sub_zero, abs_zero]
      exact (hεf0 v).le
  have hbd : ∀ i, ∀ τ ∈ Tsel i, |τ| ≤ ((Jη b η : ℕ) : ℤ) := by
    intro i τ hτ
    rcases hcases i with h | h | h | ⟨lab, v, _, _, h⟩ <;> rw [h] at hτ <;>
      obtain ⟨m', hm', rfl⟩ := mem_image.mp hτ
    · rw [mem_range] at hm'
      rw [abs_of_nonneg (by positivity)]; exact_mod_cast (by omega : 1 * m' ≤ Jη b η)
    · rw [mem_range] at hm'
      rw [abs_of_nonneg (by positivity)]; exact_mod_cast (by omega : 1 * m' ≤ Jη b η)
    · rw [mem_range] at hm'
      rw [abs_of_nonneg (by positivity)]; exact_mod_cast (hbotJ m' hm').le
    · rw [mem_filter, mem_range] at hm'
      rw [abs_of_nonneg (by positivity)]; exact_mod_cast hm'.1.le
  have hpow : ∀ x : ℕ, (((b ^ x : ℕ) : ℝ)) = (b : ℝ) ^ x := fun x => by push_cast; rfl
  refine ⟨E, w, hwE, (mem_apE v₀ e lv v₀).mpr ⟨0, Nat.zero_le _, apV_zero v₀ e lv hlv0 hle⟩, hEb,
    apE_sup v₀ e lv hlv0 hle, (apE_card v₀ e lv).trans (by omega), by rw [hgw], by rw [hgw]; omega,
    hUR, ?_, σ, fun _ => Tsel, fun _ i _ => ((Tsel i).card : ℝ)⁻¹, fun _ _ _ => inv_nonneg.mpr (Nat.cast_nonneg _),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hgw]
    calc 3 ≤ 2 ^ 5 := by norm_num
      _ ≤ b ^ 5 := Nat.pow_le_pow_left hb 5
      _ ≤ b ^ lv := Nat.pow_le_pow_right (by omega) hlv5
  · intro t i
    have hc : (Tsel i).card ≠ 0 := (Finset.card_pos.mpr (hne i)).ne'
    simp only [sum_const, nsmul_eq_mul]
    exact mul_inv_cancel₀ (by exact_mod_cast hc)
  · intro t i τ hτ; exact hbd i τ hτ
  · intro t τ hτ
    simp only [hT0] at hτ
    obtain ⟨m', hm', rfl⟩ := mem_image.mp hτ
    rw [mem_range] at hm'
    refine ⟨by positivity, ?_⟩
    exact_mod_cast (by omega : 1 * m' < ΔH b a K η)
  · intro t p hp hpv τ hτ
    simp only [hdec p hp, if_pos hpv] at hτ
    obtain ⟨m', _, rfl⟩ := mem_image.mp hτ
    exact ⟨(m' : ℤ), by push_cast; ring⟩
  · intro t p hp hpv τ hτ
    simp only [hdec p hp, if_neg hpv] at hτ
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hτ
    rw [mem_filter] at hn
    have hpE : p.2 ∈ E := ((mem_delSet E w p).mp hp).1
    obtain ⟨hsP, hg1, hg2, _⟩ := hres p.2 hpE hpv
    have hnum := se_restr_num b hb η lv (prevE E p.2) p.2 s (Nat.div_le_self _ _) hg1 hg2
      (by omega) (by omega)
    refine dist1_restr (a * (if p.1 then k₁ else k₂)) (b ^ p.2) (by positivity) (n : ℤ) (εf p.2)
      (b ^ (prevE E p.2 - s)) ?_ hnum.2.2.2.1
    have := hn.2
    convert this using 2
    push_cast; ring
  · intro t i
    refine ⟨hne i, fun τ _ => rfl, ?_⟩
    simp only [hgw]
    rcases hcases i with h | h | h | ⟨lab, v, hd, hv, h⟩ <;> simp only [h]
    · exact Or.inl hcInt
    · exact Or.inl hcFree
    · exact Or.inl hcBot
    · right
      have hvE : v ∈ E := ((mem_delSet E w _).mp hd).1
      obtain ⟨hsP, hg1, hg2, _⟩ := hres v hvE hv
      have hnum := se_restr_num b hb η lv (prevE E v) v s (Nat.div_le_self _ _) hg1 hg2
        (by omega) (by omega)
      refine ⟨lab, v, εf v, rfl, hVR v hvE, hnum.1, hnum.2.1, hnum.2.2.1, ?_, ?_,
        hnum.2.2.2.2.1, hnum.2.2.2.2.2⟩
      · intro hl
        have hne' : (lab, v) ≠ (true, w) := ((mem_delSet E w _).mp hd).2
        have hvw : v ≠ w := by intro h'; apply hne'; rw [hl, h']
        refine ⟨hvw, ?_⟩
        rcases Nat.lt_or_ge w v with h' | h'
        · exact Or.inl h'
        · right
          have hvw' : v < w := lt_of_le_of_ne h' hvw
          have := hle_prev v w hvE hvw'
          rw [← pow_add]; exact se_pow_le b hb (by omega)
      · intro _ hwv
        exact se_restr_lab b hb (prevE E v) v s w lv ns hsP (hle_prev w v hwE hwv) rfl

/-- SUB-LEMMA `schedule_counts` (PROVED from `schedule_explicit`, `restricted_tests`, `PL.restricted_lower`, `PL.restricted_arc_count`): the PR's schedule exists with uniform draw laws on
nonempty draw sets, the deletion restrictions, and the ONE-DRAW arc count: for every coordinate,
at most `C L^{1/ns} |T| / L'` draws `τ` have `a k₁ τ / U mod 1` in any arc of length `1/L'`
(`L' = b^{Lx}`). Per coordinate type this is: free / interval draws — Erdős–Turán with `T5`;
bottom draws (multiples of `V₀`) — `T2`; restricted draws `‖a k_i τ/V‖ ≤ ε` — the 2D Fejér bound
`Int.claim_block_deletion_fejer2` with tests `T1`, `T3`, `T4`, `T5` (exceptional pairs
`h₁/V + h₂/U = 0` only for label 1, `V = U L`, at most `O(L^{1/ns})` of them) and the lower bound
`|T| ≫ ε J` (`Int.claim_block_deletion_ET_lower`, `T1`). -/
theorem schedule_counts (b : ℕ) (hb : 2 ≤ b) (P : Polynomial ℤ) (hd : P.natDegree = 1)
    (hlead : 0 < P.leadingCoeff) (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ)
    (q₁ : ℕ) (hq₁ : 1 ≤ q₁) :
    ∃ q₂₁ : ℕ, ∀ q₂, q₂₁ ≤ q₂ → ∃ K'' : ℕ, D < K'' + 1 ∧ ∀ ns : ℕ, 1 ≤ ns → ∃ Emax : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∃ η₀ : ℕ,
      ∀ η, η₀ ≤ η → ∀ X K : ℕ, Hr b η ^ 2 ≤ K → K ≤ X → K ≤ b ^ (q₁ * (η + 1)) →
        ∀ k₁ ∈ Ico K (2 * K), ∀ k₂ ∈ Ico K (2 * K),
        Good b (P.coeff 1).toNat η (η / q₂) K k₁ k₂ → ∀ x₀ : ℕ, X ≤ x₀ →
        ∃ E : Finset ℕ, ∃ w ∈ E, v0L η ∈ E ∧ (∀ v ∈ E, v0L η ≤ v ∧ v ≤ eH b K η) ∧
          E.sup id = eH b K η ∧ E.card ≤ Emax ∧ η / q₂ ≤ w - prevE E w ∧
          w - prevE E w ≤ 2 * (η / q₂) ∧ UR b η (η / q₂) w ∧
        ∃ σ : Bool × ℕ → Fin (K'' + 1),
        ∃ T : ℕ → Fin (K'' + 1) → Finset ℤ, ∃ π : ℕ → Fin (K'' + 1) → ℤ → ℝ,
          (∀ t i τ, 0 ≤ π t i τ) ∧ (∀ t i, ∑ τ ∈ T t i, π t i τ = 1) ∧
          (∀ t i, ∀ τ ∈ T t i, |τ| ≤ ((Jη b η : ℕ) : ℤ)) ∧
          (∀ t, ∀ τ ∈ T t 0, 0 ≤ τ ∧ τ < (ΔH b (P.coeff 1).toNat K η : ℤ)) ∧
          (∀ t, ∀ p ∈ delSet E w, p.2 = v0L η → ∀ τ ∈ T t (σ p), ((b ^ v0L η : ℕ) : ℤ) ∣ τ) ∧
          (∀ t, ∀ p ∈ delSet E w, p.2 ≠ v0L η → ∀ τ ∈ T t (σ p), ∃ D : ℤ,
              |D| < ((b ^ (prevE E p.2 - (η / q₂) / ns) : ℕ) : ℤ) ∧
              ((b ^ p.2 : ℕ) : ℤ) ∣ (((P.coeff 1).toNat * (if p.1 then k₁ else k₂) : ℕ) : ℤ) * τ - D) ∧
          (∀ t i, (T t i).Nonempty ∧ (∀ τ ∈ T t i, π t i τ = ((T t i).card : ℝ)⁻¹) ∧
            ∀ c : ℝ, (((T t i).filter (fun τ : ℤ => Int.fract ((τ : ℝ) *
                ((((P.coeff 1).toNat * k₁ : ℕ) : ℝ) / (b : ℝ) ^ w) - c)
                  < 1 / ((b ^ (w - prevE E w) : ℕ) : ℝ))).card : ℝ)
              ≤ C * (b : ℝ) ^ (((η / q₂ : ℕ) : ℝ) / ns) * ((T t i).card : ℝ)
                / ((b ^ (w - prevE E w) : ℕ) : ℝ)) := by
  obtain ⟨q₂₁, hX⟩ := schedule_explicit b hb P hd hlead γ hγ D q₁ hq₁
  refine ⟨q₂₁, fun q₂ hq₂ => ?_⟩
  obtain ⟨K'', hK'', hXn⟩ := hX q₂ hq₂
  refine ⟨K'', hK'', fun ns hns => ?_⟩
  obtain ⟨Emax, C, hC, η₀, hXη⟩ := hXn ns hns
  refine ⟨Emax, max C 866, le_trans hC (le_max_left _ _), η₀, ?_⟩
  intro η hη X K hK hKX hKq k₁ hk₁ k₂ hk₂ hgood x₀ hx₀
  obtain ⟨E, w, hw, hv0E, hEv, hEsup, hEcard, hLx, hLx2, hUR, hL3, σ, T, π, h0, h1, hT, hT0, hbot,
    hres, hcert⟩ := hXη η hη X K hK hKX hKq k₁ hk₁ k₂ hk₂ hgood x₀ hx₀
  refine ⟨E, w, hw, hv0E, hEv, hEsup, hEcard, hLx, hLx2, hUR, σ, T, π, h0, h1, hT, hT0, hbot,
    hres, ?_⟩
  intro t i
  obtain ⟨hne, hπ, hcase⟩ := hcert t i
  refine ⟨hne, hπ, fun c => ?_⟩
  set Lx := w - prevE E w with hLxdef
  set L' : ℝ := ((b ^ Lx : ℕ) : ℝ) with hL'
  have hL'0 : 0 < L' := by rw [hL']; exact_mod_cast (show 0 < b ^ Lx by positivity)
  set ρ : ℝ := (b : ℝ) ^ (((η / q₂ : ℕ) : ℝ) / ns) with hρ
  have hρ1 : 1 ≤ ρ := Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ b)) (by positivity)
  have hn0 : (0 : ℝ) ≤ ((T t i).card : ℝ) := by positivity
  rcases hcase with hfree | ⟨lab, v, ε, hTeq, hVR, hε0, hε6, hεN, hlab, hlabX, hnum, hasy⟩
  · refine (hfree c).trans ?_
    have : C ≤ max C 866 := le_max_left _ _
    have h2 : 0 ≤ ρ * ((T t i).card : ℝ) / L' := by positivity
    calc C * ρ * ((T t i).card : ℝ) / L' = C * (ρ * ((T t i).card : ℝ) / L') := by ring
      _ ≤ max C 866 * (ρ * ((T t i).card : ℝ) / L') := mul_le_mul_of_nonneg_right this h2
      _ = _ := by ring
  · set lv := η / q₂ with hlv
    set Nb' : ℕ := (b ^ lv) ^ 100 with hNb'
    set δ : ℝ := Hr b η ^ (-(15 : ℝ) / 100) with hδ
    have hδ0 : 0 < δ := by have := Hr_pos b η hb; rw [hδ]; positivity
    set kl : ℕ := if lab then k₁ else k₂ with hkl
    set ξ₁ : ℝ := (((P.coeff 1).toNat * kl : ℕ) : ℝ) / (b : ℝ) ^ v with hξ₁
    set ξ₂ : ℝ := (((P.coeff 1).toNat * k₁ : ℕ) : ℝ) / (b : ℝ) ^ w with hξ₂
    have hLN : (b : ℝ) ^ Lx ≤ 3 * (Nb' : ℝ) := by
      have n1 : b ^ Lx ≤ Nb' := by
        rw [hNb', ← pow_mul]; exact Nat.pow_le_pow_right (by omega) (by omega)
      have : (b : ℝ) ^ Lx ≤ (Nb' : ℝ) := by exact_mod_cast n1
      have : (0 : ℝ) ≤ Nb' := by positivity
      linarith
    obtain ⟨Ex, hExc, htestE⟩ := restricted_tests b (P.coeff 1).toNat η lv K k₁ k₂ w v Lx hb hgood
      hUR hVR hLN lab ε hε0 hεN hlab
    have htest1 : ∀ h : ℕ, 1 ≤ h → h ≤ Nb' → δ ≤ dist1 ((h : ℝ) * ξ₁) := by
      intro h hh1 hhN
      have hT1 : T1 b (P.coeff 1).toNat η lv K kl := by
        obtain ⟨t1, t2, _⟩ := hgood
        rw [hkl]; split_ifs
        · exact t1
        · exact t2
      have := hT1 v hVR (h : ℤ) (by exact_mod_cast (show h ≠ 0 by omega))
        (by rw [Nb]; push_cast; rw [abs_of_nonneg (by positivity)]; exact_mod_cast hhN)
      rw [hδ]; convert this using 2
      rw [hξ₁]; push_cast; ring
    have hlow := restricted_lower (Jη b η) Nb' ξ₁ ε δ hε0.le (by linarith) hδ0 htest1 hnum
    have hL3' : 3 ≤ b ^ Lx := hL3
    have hasy' : 8 / δ ≤ 1 * (ε * (Jη b η : ℝ)) / ((b ^ Lx : ℕ) : ℝ) := by
      rw [one_mul]; exact hasy
    have htestE' : ∀ h₁ h₂ : ℤ, |h₁| ≤ (⌊1 / (6 * ε)⌋₊ : ℤ) →
        |h₂| ≤ (⌊1 / (3 * (1 / ((b ^ Lx : ℕ) : ℝ)))⌋₊ : ℤ) → (h₁, h₂) ≠ (0, 0) → (h₁, h₂) ∉ Ex →
        δ ≤ dist1 (h₁ * ξ₁ + h₂ * ξ₂) := by
      intro h₁ h₂ a1 a2 a3 a4
      have := htestE h₁ h₂ a1 a2 a3 a4
      rw [hδ, hξ₁, hξ₂, hkl]; exact this
    have hrc := restricted_arc_count (Jη b η) (b ^ Lx) ξ₁ ξ₂ c ε δ 1 hε0 hε6 hL3' hδ0 Ex htestE'
      hlow hasy' (by norm_num)
    have hinj : Function.Injective (fun τ : ℕ => (τ : ℤ)) := Nat.cast_injective
    have hcardT : ((T t i).card : ℝ)
        = (((range (Jη b η)).filter (fun τ : ℕ => dist1 ((τ : ℝ) * ξ₁) ≤ ε)).card : ℝ) := by
      rw [hTeq, Finset.card_image_of_injective _ hinj]
    have hcntT : (((T t i).filter (fun τ : ℤ => Int.fract ((τ : ℝ) * ξ₂ - c) < 1 / L')).card : ℝ)
        = (((range (Jη b η)).filter (fun τ : ℕ => dist1 ((τ : ℝ) * ξ₁) ≤ ε ∧
            Int.fract ((τ : ℝ) * ξ₂ - c) < 1 / L')).card : ℝ) := by
      rw [hTeq, Finset.filter_image, Finset.card_image_of_injective _ hinj, Finset.filter_filter]
      simp only [Int.cast_natCast]
    rw [hcntT]
    refine hrc.trans ?_
    rw [← hcardT]
    have hEx : (Ex.card : ℝ) ≤ ρ + 1 := by
      refine hExc.trans ?_
      split_ifs with hc
      · have := hlabX hc.1 hc.2; linarith
      · linarith
    have hX : 288 * (1 + (Ex.card : ℝ)) + 1 ≤ max C 866 * ρ := by
      have : (866 : ℝ) ≤ max C 866 := le_max_right _ _
      nlinarith
    have h2 : 0 ≤ ((T t i).card : ℝ) / L' := by positivity
    calc (288 * (1 + (Ex.card : ℝ)) + 1) / ((b ^ Lx : ℕ) : ℝ) * ((T t i).card : ℝ)
        = (288 * (1 + (Ex.card : ℝ)) + 1) * (((T t i).card : ℝ) / L') := by ring
      _ ≤ (max C 866 * ρ) * (((T t i).card : ℝ) / L') := mul_le_mul_of_nonneg_right hX h2
      _ = _ := by ring

/-- SUB-LEMMA `retained_split` (PROVED from `schedule_counts` + `pair_density`) (PR "Linear polynomials", pair case; INT §8 ¶2–3): the
PR's draws (with the deletion restrictions of `retained_core`, guard parameter `ns`, `ρ = 1/ns`),
a retained endpoint `U = b^w` in the window of the test `T5` (`H^{.05} ≤ U < L H^{.05}`) and a
retained block of `Lx ∈ [ℓ, 2ℓ]` digits (`ℓ = ⌊η/q₂⌋`, `L = b^ℓ`), such that the integer parts
`⌊b^{Lx} {a k₁ θ / U}⌋ mod b^{Lx}` of the projected directions have the one-coordinate density
(Di) `O(L^{1/ns})` relative to uniform for the difference `τ - τ'` of two independent draws of every
coordinate `i` (PR: tests `T2`–`T5`, Fejér majorants; "the integer directions jointly have density
`O_{K'}(L^{K'ρ})`" — the joint bound follows by independence, `dens_from_coords`; the shift
coordinate (Dt) is PROVED, `PL.shift_density`). -/
theorem retained_split (b : ℕ) (hb : 2 ≤ b) (P : Polynomial ℤ) (hd : P.natDegree = 1)
    (hlead : 0 < P.leadingCoeff) (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ)
    (q₁ : ℕ) (hq₁ : 1 ≤ q₁) :
    ∃ q₂₁ : ℕ, ∀ q₂, q₂₁ ≤ q₂ → ∃ K'' : ℕ, D < K'' + 1 ∧ ∀ ns : ℕ, 1 ≤ ns → ∃ Emax : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∃ η₀ : ℕ,
      ∀ η, η₀ ≤ η → ∀ X K : ℕ, Hr b η ^ 2 ≤ K → K ≤ X → K ≤ b ^ (q₁ * (η + 1)) →
        ∀ k₁ ∈ Ico K (2 * K), ∀ k₂ ∈ Ico K (2 * K),
        Good b (P.coeff 1).toNat η (η / q₂) K k₁ k₂ → ∀ x₀ : ℕ, X ≤ x₀ →
        ∃ E : Finset ℕ, ∃ w ∈ E, v0L η ∈ E ∧ (∀ v ∈ E, v0L η ≤ v ∧ v ≤ eH b K η) ∧
          E.sup id = eH b K η ∧ E.card ≤ Emax ∧ η / q₂ ≤ w - prevE E w ∧
          w - prevE E w ≤ 2 * (η / q₂) ∧ UR b η (η / q₂) w ∧
        ∃ σ : Bool × ℕ → Fin (K'' + 1),
        ∃ T : ℕ → Fin (K'' + 1) → Finset ℤ, ∃ π : ℕ → Fin (K'' + 1) → ℤ → ℝ,
          (∀ t i τ, 0 ≤ π t i τ) ∧ (∀ t i, ∑ τ ∈ T t i, π t i τ = 1) ∧
          (∀ t i, ∀ τ ∈ T t i, |τ| ≤ ((Jη b η : ℕ) : ℤ)) ∧
          (∀ t, ∀ τ ∈ T t 0, 0 ≤ τ ∧ τ < (ΔH b (P.coeff 1).toNat K η : ℤ)) ∧
          (∀ t, ∀ p ∈ delSet E w, p.2 = v0L η → ∀ τ ∈ T t (σ p), ((b ^ v0L η : ℕ) : ℤ) ∣ τ) ∧
          (∀ t, ∀ p ∈ delSet E w, p.2 ≠ v0L η → ∀ τ ∈ T t (σ p), ∃ D : ℤ,
              |D| < ((b ^ (prevE E p.2 - (η / q₂) / ns) : ℕ) : ℤ) ∧
              ((b ^ p.2 : ℕ) : ℤ) ∣ (((P.coeff 1).toNat * (if p.1 then k₁ else k₂) : ℕ) : ℤ) * τ - D) ∧
          (∀ t i (m : ZMod (b ^ (w - prevE E w))), ∑ τ ∈ T t i, ∑ τ' ∈ T t i,
            π t i τ * π t i τ' *
              (if ((⌊(b : ℝ) ^ (w - prevE E w) * ((((P.coeff 1).toNat * k₁ : ℕ) : ℝ)
                * (((τ - τ' : ℤ)) : ℝ) / (b : ℝ) ^ w)⌋ : ℤ) : ZMod (b ^ (w - prevE E w))) = m
                then (1 : ℝ) else 0)
              ≤ C * (b : ℝ) ^ (((η / q₂ : ℕ) : ℝ) / ns) * ((b ^ (w - prevE E w) : ℕ) : ℝ)⁻¹) := by
  obtain ⟨q₂₁, hS⟩ := schedule_counts b hb P hd hlead γ hγ D q₁ hq₁
  refine ⟨q₂₁, fun q₂ hq₂ => ?_⟩
  obtain ⟨K'', hK'', hSn⟩ := hS q₂ hq₂
  refine ⟨K'', hK'', fun ns hns => ?_⟩
  obtain ⟨Emax, C, hC, η₀, hSη⟩ := hSn ns hns
  refine ⟨Emax, C, hC, η₀, ?_⟩
  intro η hη X K hK hKX hKq k₁ hk₁ k₂ hk₂ hgood x₀ hx₀
  obtain ⟨E, w, hw, hv0E, hEv, hEsup, hEcard, hLx, hLx2, hUR, σ, T, π, h0, h1, hT, hT0, hbot,
    hres, hcnt⟩ := hSη η hη X K hK hKX hKq k₁ hk₁ k₂ hk₂ hgood x₀ hx₀
  refine ⟨E, w, hw, hv0E, hEv, hEsup, hEcard, hLx, hLx2, hUR, σ, T, π, h0, h1, hT, hT0, hbot,
    hres, ?_⟩
  intro t i m
  obtain ⟨hne, hπ, hc⟩ := hcnt t i
  have hL : 0 < b ^ (w - prevE E w) := by positivity
  have hconv : ∀ τ τ' : ℤ, (b : ℝ) ^ (w - prevE E w) * ((((P.coeff 1).toNat * k₁ : ℕ) : ℝ)
      * (((τ - τ' : ℤ)) : ℝ) / (b : ℝ) ^ w) = ((b ^ (w - prevE E w) : ℕ) : ℝ) *
        ((((τ - τ' : ℤ)) : ℝ) * ((((P.coeff 1).toNat * k₁ : ℕ) : ℝ) / (b : ℝ) ^ w)) := by
    intro τ τ'; push_cast; ring
  simp only [hconv]
  have hpd := pair_density (b ^ (w - prevE E w)) hL (T t i) hne (π t i) hπ
    ((((P.coeff 1).toNat * k₁ : ℕ) : ℝ) / (b : ℝ) ^ w) _ hc m
  refine hpd.trans (le_of_eq ?_)
  have hn : (0 : ℝ) < (T t i).card := by exact_mod_cast hne.card_pos
  field_simp

set_option maxHeartbeats 4000000 in
/-- SUB-LEMMA `retained_uniform` (PROVED from `retained_split` + `carry_density`; (PR "Linear polynomials", pair case; INT §8 ¶2–3 up to the
carry automaton): for every guard parameter `ns` (`ρ = 1/ns`), with the deletion draws as in
`retained_core` and a retained block of at least `⌊η/q₂⌋` digits (`L = b^{⌊η/q₂⌋}`), the
shift-averaged retained cube mean is at most the density loss `L^{(K''+2)/ns}` times the sum over
the vertex-carry arrays of the uniform terminal cubes `Int.cubeCarry` (directions: the shift `t`
and the `K''+1` draws), plus a power of `H`. This is the PR's projection of the draws to
`a k₁ τ / U mod 1` (tests `T2`–`T5`, Fejér majorants, density `O(L^{K'ρ})`), and the replacement of
the base by uniform (discrepancy, `O(2^{K'} L · L^{-12})`). -/
theorem retained_uniform (b : ℕ) (hb : 2 ≤ b) (P : Polynomial ℤ) (hd : P.natDegree = 1)
    (hlead : 0 < P.leadingCoeff) (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ)
    (q₁ : ℕ) (hq₁ : 1 ≤ q₁) :
    ∃ q₂₁ : ℕ, ∀ q₂, q₂₁ ≤ q₂ → ∃ K'' : ℕ, D < K'' + 1 ∧ ∀ ns : ℕ, 1 ≤ ns → ∃ Emax : ℕ,
      ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∃ η₀ : ℕ,
      ∀ η, η₀ ≤ η → ∀ X K : ℕ, Hr b η ^ 2 ≤ K → K ≤ X → K ≤ b ^ (q₁ * (η + 1)) →
        ∀ k₁ ∈ Ico K (2 * K), ∀ k₂ ∈ Ico K (2 * K),
        Good b (P.coeff 1).toNat η (η / q₂) K k₁ k₂ → ∀ x₀ : ℕ, X ≤ x₀ →
        ∃ E : Finset ℕ, ∃ w ∈ E, v0L η ∈ E ∧ (∀ v ∈ E, v0L η ≤ v ∧ v ≤ eH b K η) ∧
          E.sup id = eH b K η ∧ E.card ≤ Emax ∧ η / q₂ ≤ w - prevE E w ∧
        ∃ σ : Bool × ℕ → Fin (K'' + 1),
        ∃ T : ℕ → Fin (K'' + 1) → Finset ℤ, ∃ π : ℕ → Fin (K'' + 1) → ℤ → ℝ,
          (∀ t i τ, 0 ≤ π t i τ) ∧ (∀ t i, ∑ τ ∈ T t i, π t i τ = 1) ∧
          (∀ t i, ∀ τ ∈ T t i, |τ| ≤ ((Jη b η : ℕ) : ℤ)) ∧
          (∀ t, ∀ τ ∈ T t 0, 0 ≤ τ ∧ τ < (ΔH b (P.coeff 1).toNat K η : ℤ)) ∧
          (∀ t, ∀ p ∈ delSet E w, p.2 = v0L η → ∀ τ ∈ T t (σ p), ((b ^ v0L η : ℕ) : ℤ) ∣ τ) ∧
          (∀ t, ∀ p ∈ delSet E w, p.2 ≠ v0L η → ∀ τ ∈ T t (σ p), ∃ D : ℤ,
              |D| < ((b ^ (prevE E p.2 - (η / q₂) / ns) : ℕ) : ℤ) ∧
              ((b ^ p.2 : ℕ) : ℤ) ∣ (((P.coeff 1).toNat * (if p.1 then k₁ else k₂) : ℕ) : ℤ) * τ - D) ∧
          ∑ t ∈ range (Jη b η), Int.claim_block_deletion_E (T t) (π t)
              (fun h => ‖avg (b ^ η - t) (Int.claim_block_deletion_cube (K'' + 1) h
                (phiB b P γ x₀ t E true k₁ w))‖)
            ≤ C * (Jη b η : ℝ) * ((b : ℝ) ^ (((η / q₂ : ℕ) : ℝ) * ((K'' : ℝ) + 2) / ns)
                * ∑ κ : (Fin (K'' + 2) → Bool) → Fin (K'' + 2 + 1),
                    Int.cubeCarry b hb γ (w - prevE E w) (K'' + 2) (fun ω => (κ ω : ℕ))
                + ((b ^ η : ℕ) : ℝ) ^ (-c)) := by
  obtain ⟨q₂₁, hS⟩ := retained_split b hb P hd hlead γ hγ D q₁ hq₁
  refine ⟨max q₂₁ 2000, fun q₂ hq₂ => ?_⟩
  have hq₂2000 : 2000 ≤ q₂ := le_trans (le_max_right _ _) hq₂
  obtain ⟨K'', hK'', hSn⟩ := hS q₂ (le_trans (le_max_left _ _) hq₂)
  obtain ⟨C₀, hC₀0, hAP⟩ := ap_uniform b hb γ (K'' + 2)
  refine ⟨K'', hK'', fun ns hns => ?_⟩
  obtain ⟨Emax, Cr, hCr, η₀, hSη⟩ := hSn ns hns
  set Cm : ℝ := max Cr 10 with hCm
  set C : ℝ := Cm ^ (K'' + 2) with hCdef
  set C₁ : ℝ := (8 * ((K'' : ℝ) + 1) + 4 * C₀) * b with hC₁
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hC₁0 : 0 ≤ C₁ := by rw [hC₁]; positivity
  set c₁ : ℝ := 1 / ((q₂ : ℝ) * ((1 : ℕ) : ℝ)) with hc₁
  have hq₂r : (0 : ℝ) < q₂ := by exact_mod_cast (by omega : 0 < q₂)
  have hc₁0 : 0 < c₁ := by rw [hc₁]; push_cast; positivity
  refine ⟨Emax, c₁, hc₁0, |C| + C₁, max (max η₀ 100) (1 + (P.coeff 0).natAbs), ?_⟩
  intro η hη X K hK hKX hKq k₁ hk₁ k₂ hk₂ hgood x₀ hx₀
  obtain ⟨E, w, hw, hv0E, hEv, hEsup, hEcard, hLx, hLx2, hUR, σ, T, π, h0, h1, hT, hT0, hbot,
    hres, hDi⟩ := hSη η (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hη) X K hK hKX hKq k₁ hk₁ k₂ hk₂ hgood x₀ hx₀
  have hη100 : 100 ≤ η := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hη
  refine ⟨E, w, hw, hv0E, hEv, hEsup, hEcard, hLx, σ, T, π, h0, h1, hT, hT0, hbot, hres, ?_⟩
  haveI : NeZero (b ^ (w - prevE E w)) := ⟨pow_ne_zero _ (by omega)⟩
  set a := (P.coeff 1).toNat with ha_def
  have hlc : P.leadingCoeff = P.coeff 1 := by rw [Polynomial.leadingCoeff, hd]
  set H := b ^ η with hH
  set J := Jη b η with hJ
  have hb1 : 1 < b := by omega
  have h2JH : 2 * J ≤ H := by
    have hm : 18 * η / 100 + 1 ≤ η := by
      have : 1 + (P.coeff 0).natAbs ≤ η := le_trans (le_max_right _ _) hη
      omega
    calc 2 * J ≤ b * J := Nat.mul_le_mul_right _ hb
      _ = b ^ (18 * η / 100 + 1) := by rw [hJ, Jη, pow_succ, mul_comm]
      _ ≤ H := Nat.pow_le_pow_right (by omega) hm
  have hH1 : 1 ≤ H := Nat.one_le_pow _ _ (by omega)
  have hKH : H ≤ K := by
    have h1' := Hr_one_le b η hb
    have : Hr b η ≤ K := by nlinarith
    have : ((b ^ η : ℕ) : ℝ) ≤ K := by rw [Hr] at this; push_cast; exact this
    exact_mod_cast this
  have hc0 : (P.coeff 0).natAbs < H := by
    have := Nat.lt_pow_self (n := η) hb1
    have : 1 + (P.coeff 0).natAbs ≤ η := le_trans (le_max_right _ _) hη
    omega
  have hpos₁ : ∀ y, 0 ≤ P.eval ((k₁ * (x₀ + y) : ℕ) : ℤ) := by
    intro y
    rw [lin_eval P hd]
    have hc1 : 1 ≤ P.coeff 1 := by have := hlead; rw [hlc] at this; omega
    have hk1 : 1 ≤ k₁ := by rw [mem_Ico] at hk₁; have : 1 ≤ K := le_trans hH1 hKH; omega
    have hn : x₀ ≤ k₁ * (x₀ + y) := by nlinarith
    have : ((x₀ : ℕ) : ℤ) ≤ ((k₁ * (x₀ + y) : ℕ) : ℤ) := by exact_mod_cast hn
    have hx : (H : ℤ) ≤ x₀ := by exact_mod_cast (le_trans hKH (le_trans hKX hx₀))
    have : -((P.coeff 0).natAbs : ℤ) ≤ P.coeff 0 := by omega
    have : ((P.coeff 0).natAbs : ℤ) < H := by exact_mod_cast hc0
    nlinarith
  have hpw : prevE E w ≤ w := by
    unfold prevE
    exact Finset.sup_le (fun v hv => (mem_filter.mp hv).2.le)
  -- the test `T5` at `U = b^w`
  have htest : ∀ m : ℕ, 1 ≤ m → m ≤ (b ^ (η / q₂)) ^ 100 →
      Hr b η ^ (-(5 : ℝ) / 1000) ≤ dist1 ((m : ℝ) * (((a * k₁ : ℕ) : ℝ) / (b : ℝ) ^ w)) := by
    intro m hm1 hmN
    have hT5 := hgood.2.2.2.2.2
    have := hT5 w hUR (m : ℤ) (by exact_mod_cast (show m ≠ 0 by omega))
      (by rw [Nb]; push_cast; rw [abs_of_nonneg (by positivity)]; exact_mod_cast hmN)
    convert this using 2
    push_cast; ring
  have hζb := zeta_bound b η q₂ 1 hb (by omega) le_rfl
  rw [Nat.mul_one] at hζb
  set Hh : ℝ := ((b ^ η : ℕ) : ℝ) with hHh
  -- per shift and draw pair
  have hU1 : ∀ t ∈ range J, ∀ τ ∈ Fintype.piFinset (T t), ∀ τ' ∈ Fintype.piFinset (T t),
      ‖avg (H - t) (Int.claim_block_deletion_cube (K'' + 1) (τ - τ')
          (phiB b P γ x₀ t E true k₁ w))‖
        ≤ ‖Int.claim_block_deletion_Phi b γ (w - prevE E w) (K'' + 2)
            (alphaR b (P.coeff 1).toNat k₁ w t K'' (τ - τ'))‖ + C₁ * Hh ^ (-c₁) := by
    intro t ht τ hτ τ' hτ'
    rw [mem_range] at ht
    obtain ⟨hY, hYH⟩ := shift_len H J t h2JH ht
    have hY1 : ((b ^ η : ℕ) : ℝ) ≤ 2 * ((H - t : ℕ) : ℝ) := by
      have h' : ((H : ℕ) : ℝ) ≤ ((2 * (H - t) : ℕ) : ℝ) := Nat.cast_le.mpr hYH
      rw [Nat.cast_mul, Nat.cast_ofNat] at h'
      exact h'
    rw [Fintype.mem_piFinset] at hτ hτ'
    have hh : ∀ i, |(τ - τ') i| ≤ 2 * (J : ℤ) := by
      intro i
      rw [Pi.sub_apply]
      have a1 := hT t i (τ i) (hτ i)
      have a2 := hT t i (τ' i) (hτ' i)
      have := abs_sub (τ i) (τ' i)
      linarith
    have hM : ∀ S : Fin (K'' + 1) → Bool,
        |∑ i, (if S i then (τ - τ') i else 0)| ≤ ((2 * (K'' + 1) * J : ℕ) : ℤ) := by
      intro S
      have := abs_vertex_le (K'' + 1) (τ - τ') J hh S
      push_cast at this ⊢; linarith
    have hub := u1_bound b hb P hd hlead γ x₀ t E k₁ w K'' hpw hpos₁ (τ - τ') (H - t)
      (2 * (K'' + 1) * J) hY hM C₀ hAP ((b ^ (η / q₂)) ^ 100) (Hr b η ^ (-(5 : ℝ) / 1000))
      (by have := Hr_pos b η hb; positivity) htest
    have herr := u1_err b η q₂ K'' J (w - prevE E w) hb hq₂2000 hJ hLx hLx2 (H - t) hY1 C₀ hC₀0
    refine hub.trans (add_le_add le_rfl (herr.trans ?_))
    rw [hC₁, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have : ((b : ℝ) ^ (η / q₂))⁻¹ ≤ b * Hh ^ (-(1 / ((q₂ : ℝ) * ((1 : ℕ) : ℝ)))) := hζb
    rw [hc₁]; exact this
  set ρf : ℝ := (b : ℝ) ^ (((η / q₂ : ℕ) : ℝ) * ((K'' : ℝ) + 2) / ns) with hρf
  have hρf0 : 0 ≤ ρf := by positivity
  set Sc := ∑ κ : (Fin (K'' + 2) → Bool) → Fin (K'' + 2 + 1),
    Int.cubeCarry b hb γ (w - prevE E w) (K'' + 2) (fun ω => (κ ω : ℕ)) with hSc
  have hSc0 : 0 ≤ Sc := by
    rw [hSc]; refine sum_nonneg (fun κ _ => ?_)
    unfold Int.cubeCarry; positivity
  have hstep : ∀ t ∈ range J, Int.claim_block_deletion_E (T t) (π t)
        (fun h => ‖avg (b ^ η - t) (Int.claim_block_deletion_cube (K'' + 1) h
          (phiB b P γ x₀ t E true k₁ w))‖)
      ≤ Int.claim_block_deletion_E (T t) (π t)
        (fun h => ‖Int.claim_block_deletion_Phi b γ (w - prevE E w) (K'' + 2)
          (alphaR b (P.coeff 1).toNat k₁ w t K'' h)‖) + C₁ * Hh ^ (-c₁) := by
    intro t ht
    rw [← Int.claim_block_deletion_E_const (T t) (π t) (h1 t)]
    exact Int.claim_block_deletion_E_mono (T t) (π t) (h0 t) _ _
      (fun τ hτ τ' hτ' => hU1 t ht τ hτ τ' hτ')
  have hsum1 := sum_le_sum hstep
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul] at hsum1
  have hρ₁ : (1 : ℝ) ≤ (b : ℝ) ^ (((η / q₂ : ℕ) : ℝ) / ns) :=
    Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ b)) (by positivity)
  have hρpow : ((b : ℝ) ^ (((η / q₂ : ℕ) : ℝ) / ns)) ^ (K'' + 2) = ρf := by
    rw [hρf, ← Real.rpow_natCast, ← Real.rpow_mul hb0.le]
    congr 1; push_cast; ring
  have hCm0 : 0 ≤ Cm := le_trans (by norm_num) (le_max_right Cr 10)
  have hDt : ∀ m : ZMod (b ^ (w - prevE E w)), ∑ t ∈ range J,
      (if ((⌊(b : ℝ) ^ (w - prevE E w) * ((((P.coeff 1).toNat * k₁ : ℕ) : ℝ) * t
          / (b : ℝ) ^ w)⌋ : ℤ) : ZMod (b ^ (w - prevE E w))) = m then (1 : ℝ) else 0)
        ≤ Cm * J * ((b ^ (w - prevE E w) : ℕ) : ℝ)⁻¹ := by
    intro m
    have hconv : ∀ t : ℕ, (b : ℝ) ^ (w - prevE E w) * ((((P.coeff 1).toNat * k₁ : ℕ) : ℝ) * t
        / (b : ℝ) ^ w) = ((b ^ (w - prevE E w) : ℕ) : ℝ) * (t * ((((P.coeff 1).toNat * k₁ : ℕ) : ℝ)
          / (b : ℝ) ^ w)) := by
      intro t; push_cast; ring
    simp only [hconv]
    have hsd := shift_density (b ^ (w - prevE E w)) J ((b ^ (η / q₂)) ^ 100) (by positivity)
      ((((P.coeff 1).toNat * k₁ : ℕ) : ℝ) / (b : ℝ) ^ w) (Hr b η ^ (-(5 : ℝ) / 1000))
      (by have := Hr_pos b η hb; positivity) htest m
    refine hsd.trans ((dt_num b η q₂ (w - prevE E w) hb hq₂2000 hη100 hLx2).trans ?_)
    have : (10 : ℝ) ≤ Cm := le_max_right Cr 10
    have h0' : (0 : ℝ) ≤ (J : ℝ) * ((b ^ (w - prevE E w) : ℕ) : ℝ)⁻¹ := by positivity
    rw [hJ]
    nlinarith
  have hDi' : ∀ t i (m : ZMod (b ^ (w - prevE E w))), ∑ τ ∈ T t i, ∑ τ' ∈ T t i,
      π t i τ * π t i τ' *
        (if ((⌊(b : ℝ) ^ (w - prevE E w) * ((((P.coeff 1).toNat * k₁ : ℕ) : ℝ)
          * (((τ - τ' : ℤ)) : ℝ) / (b : ℝ) ^ w)⌋ : ℤ) : ZMod (b ^ (w - prevE E w))) = m
          then (1 : ℝ) else 0)
        ≤ Cm * (b : ℝ) ^ (((η / q₂ : ℕ) : ℝ) / ns) * ((b ^ (w - prevE E w) : ℕ) : ℝ)⁻¹ := by
    intro t i m
    refine (hDi t i m).trans ?_
    have h1 : Cr ≤ Cm := le_max_left Cr 10
    have h2 : (0 : ℝ) ≤ (b : ℝ) ^ (((η / q₂ : ℕ) : ℝ) / ns) * ((b ^ (w - prevE E w) : ℕ) : ℝ)⁻¹ := by
      positivity
    nlinarith
  have hDn0 := dens_from_coords b K'' (w - prevE E w) w (P.coeff 1).toNat k₁ J T π h0 Cm
    ((b : ℝ) ^ (((η / q₂ : ℕ) : ℝ) / ns)) hCm0 hρ₁ hDt hDi'
  have hDn : ∀ n : Fin (K'' + 2) → ZMod (b ^ (w - prevE E w)), ∑ t ∈ range J,
      Int.claim_block_deletion_E (T t) (π t)
        (fun h => if Int.claim_block_deletion_nvec b (w - prevE E w) (K'' + 2)
          ((fun t h => alphaR b (P.coeff 1).toNat k₁ w t K'' h) t h) = n then 1 else 0)
      ≤ C * (J : ℝ) * ρf * ((b ^ (w - prevE E w) : ℕ) : ℝ)⁻¹ ^ (K'' + 2) := by
    intro n
    refine (hDn0 n).trans (le_of_eq ?_)
    rw [hρpow, hCdef]
  have hcd := carry_density b hb γ (w - prevE E w) (K'' + 2) (K'' + 1) J T π h0
    (fun t h => alphaR b (P.coeff 1).toNat k₁ w t K'' h) (C * (J : ℝ) * ρf) hDn
  have hJ0 : (0 : ℝ) ≤ (J : ℝ) := by positivity
  have hHc : 0 ≤ Hh ^ (-c₁) := by positivity
  have hfin : C * (J : ℝ) * ρf * Sc + (J : ℝ) * (C₁ * Hh ^ (-c₁))
      ≤ (|C| + C₁) * (J : ℝ) * (ρf * Sc + Hh ^ (-c₁)) := by
    have hC := le_abs_self C
    have a1 : 0 ≤ (J : ℝ) * (ρf * Sc) := by positivity
    have a2 : 0 ≤ (J : ℝ) * Hh ^ (-c₁) := by positivity
    have a3 : 0 ≤ |C| := abs_nonneg C
    nlinarith
  calc _ ≤ _ := hsum1
    _ ≤ C * (J : ℝ) * ρf * Sc + (J : ℝ) * (C₁ * Hh ^ (-c₁)) := by
        have := hcd; linarith
    _ ≤ (|C| + C₁) * (J : ℝ) * (ρf * Sc + Hh ^ (-c₁)) := hfin

/-- SUB-LEMMA (PROVED from `retained_uniform` + carry automaton) `retained_core` (PR "Linear polynomials", pair case, last step; INT §8
¶2–3: the retained block alone). For good pairs with `K ≤ b^{q₁(η+1)}` there are `K'' + 1 > D`
draw coordinates, a guard parameter `ns` (the PR's `ρ = 1/ns`, chosen last: `K' ρ < c₅/2`), a
bounded set `E` of radix endpoints (`v₀ = ⌊η/100⌋+1 ≤ v ≤ e`, `max E = e`, `B = b^e`), a retained
endpoint `w ∈ E` (the PR's `U`, label 1), an assignment `σ` of a draw coordinate to every deleted
block `(label, v)`, and draws such that
* coordinate `0` is the interval draw `[0, Δ)` (used for the high blocks);
* the bottom blocks (`v = v₀`) are deleted by draws in multiples of `b^{v₀}`;
* every other deleted block `[b^{p}, b^v)` (`p = prevE E v`) of label `i` is deleted by draws with
  `a k_i τ ≡ D (mod b^v)`, `|D| < b^{p - s}`, `s = ⌊⌊η/q₂⌋/ns⌋` (the PR's
  `‖a k_i τ/V‖ ≤ L^{-1-ρ}/10`);
and the shift-averaged mean of the absolute `y`-averages of the cubes of the RETAINED block factor
alone (label 1, block ending at `b^w`) saves a fixed power of `H`. This is the PR's projection of
the draws to `a k₁ τ / U mod 1` (density `O(L^{K'ρ})`, tests `T2`–`T5`), replacement of the base by
uniform, and the carry-automaton cube bound `O(L^{-c₅})` (`Int.claim_block_deletion_d`,
`Int.claim_terminal_cube`). -/
theorem retained_core (b : ℕ) (hb : 2 ≤ b) (P : Polynomial ℤ) (hd : P.natDegree = 1)
    (hlead : 0 < P.leadingCoeff) (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ)
    (q₁ : ℕ) (hq₁ : 1 ≤ q₁) :
    ∃ q₂₁ : ℕ, ∀ q₂, q₂₁ ≤ q₂ → ∃ K'' : ℕ, D < K'' + 1 ∧ ∃ ns : ℕ, 1 ≤ ns ∧ ∃ Emax : ℕ,
      ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∃ η₀ : ℕ,
      ∀ η, η₀ ≤ η → ∀ X K : ℕ, Hr b η ^ 2 ≤ K → K ≤ X → K ≤ b ^ (q₁ * (η + 1)) →
        ∀ k₁ ∈ Ico K (2 * K), ∀ k₂ ∈ Ico K (2 * K),
        Good b (P.coeff 1).toNat η (η / q₂) K k₁ k₂ → ∀ x₀ : ℕ, X ≤ x₀ →
        ∃ E : Finset ℕ, ∃ w ∈ E, v0L η ∈ E ∧ (∀ v ∈ E, v0L η ≤ v ∧ v ≤ eH b K η) ∧
          E.sup id = eH b K η ∧ E.card ≤ Emax ∧
        ∃ σ : Bool × ℕ → Fin (K'' + 1),
        ∃ T : ℕ → Fin (K'' + 1) → Finset ℤ, ∃ π : ℕ → Fin (K'' + 1) → ℤ → ℝ,
          (∀ t i τ, 0 ≤ π t i τ) ∧ (∀ t i, ∑ τ ∈ T t i, π t i τ = 1) ∧
          (∀ t i, ∀ τ ∈ T t i, |τ| ≤ ((Jη b η : ℕ) : ℤ)) ∧
          (∀ t, ∀ τ ∈ T t 0, 0 ≤ τ ∧ τ < (ΔH b (P.coeff 1).toNat K η : ℤ)) ∧
          (∀ t, ∀ p ∈ delSet E w, p.2 = v0L η → ∀ τ ∈ T t (σ p), ((b ^ v0L η : ℕ) : ℤ) ∣ τ) ∧
          (∀ t, ∀ p ∈ delSet E w, p.2 ≠ v0L η → ∀ τ ∈ T t (σ p), ∃ D : ℤ,
              |D| < ((b ^ (prevE E p.2 - (η / q₂) / ns) : ℕ) : ℤ) ∧
              ((b ^ p.2 : ℕ) : ℤ) ∣ (((P.coeff 1).toNat * (if p.1 then k₁ else k₂) : ℕ) : ℤ) * τ - D) ∧
          ∑ t ∈ range (Jη b η), Int.claim_block_deletion_E (T t) (π t)
              (fun h => ‖avg (b ^ η - t) (Int.claim_block_deletion_cube (K'' + 1) h
                (phiB b P γ x₀ t E true k₁ w))‖)
            ≤ C * (Jη b η : ℝ) * ((b ^ η : ℕ) : ℝ) ^ (-c) := by
  obtain ⟨q₂₁, hU⟩ := retained_uniform b hb P hd hlead γ hγ D q₁ hq₁
  refine ⟨max q₂₁ 1, fun q₂ hq₂ => ?_⟩
  have hq₂1 : 1 ≤ q₂ := le_trans (le_max_right _ _) hq₂
  obtain ⟨K'', hK'', hUn⟩ := hU q₂ (le_trans (le_max_left _ _) hq₂)
  obtain ⟨c5, hc5, C5, hC5⟩ := Int.claim_terminal_cube b hb γ hγ (K'' + 2) (by omega)
  set ns : ℕ := ⌈4 * ((K'' : ℝ) + 2) / c5⌉₊ + 1 with hns
  have hns1 : 1 ≤ ns := by omega
  have hnsr : (0 : ℝ) < ns := by exact_mod_cast hns1
  have hnsb : ((K'' : ℝ) + 2) / ns ≤ c5 / 4 := by
    have h1 : 4 * ((K'' : ℝ) + 2) / c5 ≤ ns := by
      have := Nat.le_ceil (4 * ((K'' : ℝ) + 2) / c5)
      rw [hns]; push_cast; linarith
    rw [div_le_iff₀ hnsr]
    rw [div_le_iff₀ hc5] at h1
    nlinarith
  obtain ⟨Emax, c, hc, C, η₀, hUη⟩ := hUn ns hns1
  set Nκ : ℝ := (Fintype.card ((Fin (K'' + 2) → Bool) → Fin (K'' + 2 + 1)) : ℝ) with hNκ
  set A : ℝ := Nκ * max C5 0 * (b : ℝ) ^ c5 with hA
  have hA0 : 0 ≤ A := by rw [hA, hNκ]; positivity
  set c₃ : ℝ := 3 / 4 * c5 / q₂ with hc₃
  have hqr : (0 : ℝ) < q₂ := by exact_mod_cast hq₂1
  have hc₃0 : 0 < c₃ := by rw [hc₃]; positivity
  refine ⟨K'', hK'', ns, hns1, Emax, min c c₃, lt_min hc hc₃0, |C| * (A + 1), η₀, ?_⟩
  intro η hη X K hK hKX hKq k₁ hk₁ k₂ hk₂ hgood x₀ hx₀
  obtain ⟨E, w, hw, hv0E, hEv, hEsup, hEcard, hLx, σ, T, π, h0, h1, hT, hT0, hbot, hres, hsum⟩ :=
    hUη η hη X K hK hKX hKq k₁ hk₁ k₂ hk₂ hgood x₀ hx₀
  refine ⟨E, w, hw, hv0E, hEv, hEsup, hEcard, σ, T, π, h0, h1, hT, hT0, hbot, hres, ?_⟩
  have hcs := carry_sum b hb γ (K'' + 2) (w - prevE E w) (η / q₂) c5 C5 hc5 hC5 hLx
  have hden := dens_absorb b hb η q₂ ns K'' c5 hc5 hq₂1 hnsr hnsb
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  set ρf : ℝ := (b : ℝ) ^ (((η / q₂ : ℕ) : ℝ) * ((K'' : ℝ) + 2) / ns) with hρf
  have hρf0 : 0 ≤ ρf := by positivity
  set Sc := ∑ κ : (Fin (K'' + 2) → Bool) → Fin (K'' + 2 + 1),
    Int.cubeCarry b hb γ (w - prevE E w) (K'' + 2) (fun ω => (κ ω : ℕ)) with hSc
  have hSc0 : 0 ≤ Sc := by
    rw [hSc]; refine sum_nonneg (fun κ _ => ?_)
    unfold Int.cubeCarry; positivity
  have hR : ρf * Sc ≤ A * ((b ^ η : ℕ) : ℝ) ^ (-c₃) := by
    have h1' : ρf * Sc ≤ ρf * (Nκ * max C5 0 * (b : ℝ) ^ (-(c5 * ((η / q₂ : ℕ) : ℝ)))) :=
      mul_le_mul_of_nonneg_left hcs hρf0
    have hN0 : 0 ≤ Nκ * max C5 0 := by rw [hNκ]; positivity
    calc ρf * Sc ≤ ρf * (Nκ * max C5 0 * (b : ℝ) ^ (-(c5 * ((η / q₂ : ℕ) : ℝ)))) := h1'
      _ = (Nκ * max C5 0) * (ρf * (b : ℝ) ^ (-(c5 * ((η / q₂ : ℕ) : ℝ)))) := by ring
      _ ≤ (Nκ * max C5 0) * ((b : ℝ) ^ c5 * ((b ^ η : ℕ) : ℝ) ^ (-(3 / 4 * c5 / q₂))) :=
          mul_le_mul_of_nonneg_left hden hN0
      _ = A * ((b ^ η : ℕ) : ℝ) ^ (-c₃) := by rw [hA, hc₃]; ring
  have hH1 : (1 : ℝ) ≤ ((b ^ η : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow _ _ (by omega)
  exact ret_combine _ C (Jη b η : ℝ) ((b ^ η : ℕ) : ℝ) (ρf * Sc) c c₃ A hsum hR
    (mul_nonneg hρf0 hSc0) hA0 (by positivity) hH1

set_option maxHeartbeats 4000000 in
/-- SUB-LEMMA `cube_core_low` (PROVED from `retained_core` + `low_delete`; PR "Linear polynomials", pair case; INT §8 with `Y ← H`,
`J = ⌊H^{.18}⌋`): the cube estimate for the digits BELOW `B = b^e` (`K H^{.01}/b < B ≤ K H^{.01}`),
i.e. for the low blocks `V ≤ K H^{.01}`. For good pairs with `K ≤ b^{q₁(η+1)}` there are
`K'' + 1 > D` steps whose first step is an interval draw in `[0, Δ)` (`Δ = ⌊W/(2aK)⌋ ≍ H^{.009}`,
the PR's interval draw; it projects `a k₁ τ / U` equidistributed by the test `‖m a k₁/U‖ ≥
H^{-.005}`), and the other steps are the PR's draws (restricted draws deleting the low blocks except
label 1, block `U`; `deg R + 2` free draws in `[0, J)`), such that the shift-averaged mean of the
absolute `y`-averages of the `(K''+1)`-cubes of the low-digit difference phase saves a fixed power
of `H` (retained block `U`, carry-automaton cube bound). -/
theorem cube_core_low (b : ℕ) (hb : 2 ≤ b) (P : Polynomial ℤ) (hd : P.natDegree = 1)
    (hlead : 0 < P.leadingCoeff) (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ)
    (q₁ : ℕ) (hq₁ : 1 ≤ q₁) :
    ∃ q₂₁ : ℕ, ∀ q₂, q₂₁ ≤ q₂ → ∃ K'' : ℕ, D < K'' + 1 ∧ ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∃ η₀ : ℕ,
      ∀ η, η₀ ≤ η → ∀ X K : ℕ, Hr b η ^ 2 ≤ K → K ≤ X → K ≤ b ^ (q₁ * (η + 1)) →
        ∀ k₁ ∈ Ico K (2 * K), ∀ k₂ ∈ Ico K (2 * K),
        Good b (P.coeff 1).toNat η (η / q₂) K k₁ k₂ → ∀ x₀ : ℕ, X ≤ x₀ →
        ∃ T : ℕ → Fin (K'' + 1) → Finset ℤ, ∃ π : ℕ → Fin (K'' + 1) → ℤ → ℝ,
          (∀ t i τ, 0 ≤ π t i τ) ∧ (∀ t i, ∑ τ ∈ T t i, π t i τ = 1) ∧
          (∀ t i, ∀ τ ∈ T t i, |τ| ≤ ((Jη b η : ℕ) : ℤ)) ∧
          (∀ t, ∀ τ ∈ T t 0, 0 ≤ τ ∧ τ < (ΔH b (P.coeff 1).toNat K η : ℤ)) ∧
          ∑ t ∈ range (Jη b η), Int.claim_block_deletion_E (T t) (π t)
              (fun h => ‖avg (b ^ η - t) (Int.claim_block_deletion_cube (K'' + 1) h
                (fun u : ℤ => Spec.e (PsiLow b P γ K η k₁ k₂ x₀ t u.toNat)))‖)
            ≤ C * (Jη b η : ℝ) * ((b ^ η : ℕ) : ℝ) ^ (-c) := by
  obtain ⟨q₂₁, hR⟩ := retained_core b hb P hd hlead γ hγ D q₁ hq₁
  refine ⟨max q₂₁ 2000, fun q₂ hq₂ => ?_⟩
  have hq₂2000 : 2000 ≤ q₂ := le_trans (le_max_right _ _) hq₂
  obtain ⟨K'', hK'', ns, hns, Emax, c, hc, C, η₀, hRet⟩ := hR q₂ (le_trans (le_max_left _ _) hq₂)
  set a := (P.coeff 1).toNat with ha_def
  have hlc : P.leadingCoeff = P.coeff 1 := by rw [Polynomial.leadingCoeff, hd]
  have ha : 1 ≤ a := by have := hlead; rw [hlc] at this; rw [ha_def]; omega
  set Cε : ℝ := 4 * (2 * ((K'' : ℝ) + 2) + 2 ^ (K'' + 3) * Emax * (12 * (2 * (K'' : ℝ) + 5) + 1))
    with hCε
  have hCε0 : 0 ≤ Cε := by rw [hCε]; positivity
  set c₂ : ℝ := 1 / ((q₂ : ℝ) * ns) with hc₂
  have hq₂r : (0 : ℝ) < q₂ := by exact_mod_cast (by omega : 0 < q₂)
  have hnsr : (0 : ℝ) < ns := by exact_mod_cast hns
  have hc₂0 : 0 < c₂ := by rw [hc₂]; positivity
  set c' : ℝ := min c c₂ with hc'
  refine ⟨K'', hK'', c', lt_min hc hc₂0, |C| + Cε * b,
    max η₀ (1000 + 2 * (q₂ * ns) + (P.coeff 0).natAbs), ?_⟩
  intro η hη X K hK hKX hKq k₁ hk₁ k₂ hk₂ hgood x₀ hx₀
  obtain ⟨E, w, hw, hv0E, hEv, hEsup, hEcard, σ, T, π, h0, h1, hT, hT0, hbot, hres, hsum⟩ :=
    hRet η (le_trans (le_max_left _ _) hη) X K hK hKX hKq k₁ hk₁ k₂ hk₂ hgood x₀ hx₀
  refine ⟨T, π, h0, h1, hT, hT0, ?_⟩
  have hη2 : 1000 + 2 * (q₂ * ns) + (P.coeff 0).natAbs ≤ η := le_trans (le_max_right _ _) hη
  set H := b ^ η with hH
  set J := Jη b η with hJ
  set lv := η / q₂ with hlv
  set s := lv / ns with hs
  set v₀ := v0L η with hv₀
  have hb1 : 1 < b := by omega
  have hJ1 : 1 ≤ J := Nat.one_le_pow _ _ (by omega)
  have h2JH : 2 * J ≤ H := by
    have hm : 18 * η / 100 + 1 ≤ η := by omega
    calc 2 * J ≤ b * J := Nat.mul_le_mul_right _ hb
      _ = b ^ (18 * η / 100 + 1) := by rw [hJ, Jη, pow_succ, mul_comm]
      _ ≤ H := Nat.pow_le_pow_right (by omega) hm
  have hH1 : 1 ≤ H := Nat.one_le_pow _ _ (by omega)
  have hKH : H ≤ K := by
    have h1 := Hr_one_le b η hb
    have : Hr b η ≤ K := by nlinarith
    have : ((b ^ η : ℕ) : ℝ) ≤ K := by rw [Hr] at this; push_cast; exact this
    exact_mod_cast this
  have hK1 : 1 ≤ K := le_trans hH1 hKH
  have hc0 : (P.coeff 0).natAbs < H := by
    have := Nat.lt_pow_self (n := η) hb1
    omega
  have hpos : ∀ k, 1 ≤ k → ∀ y, 0 ≤ P.eval ((k * (x₀ + y) : ℕ) : ℤ) := by
    intro k hk y
    rw [lin_eval P hd]
    have hc1 : 1 ≤ P.coeff 1 := by have := hlead; rw [hlc] at this; omega
    have hn : x₀ ≤ k * (x₀ + y) := by nlinarith
    have : ((x₀ : ℕ) : ℤ) ≤ ((k * (x₀ + y) : ℕ) : ℤ) := by exact_mod_cast hn
    have hx : (H : ℤ) ≤ x₀ := by exact_mod_cast (le_trans hKH (le_trans hKX hx₀))
    have : -((P.coeff 0).natAbs : ℤ) ≤ P.coeff 0 := by omega
    have : ((P.coeff 0).natAbs : ℤ) < H := by exact_mod_cast hc0
    nlinarith
  rw [mem_Ico] at hk₁ hk₂
  have hk₁1 : 1 ≤ k₁ := by omega
  have hk₂1 : 1 ≤ k₂ := by omega
  -- the guard exponent
  have hs_eq : s = η / (q₂ * ns) := Nat.div_div_eq_div_mul η q₂ ns
  have hs2 : 2 ≤ s := by
    rw [hs_eq, Nat.le_div_iff_mul_le (by positivity)]; linarith [Nat.zero_le (P.coeff 0).natAbs]
  have hslv : s ≤ lv := Nat.div_le_self _ _
  have hlv20 : 2000 * lv ≤ η := by
    rw [hlv]
    calc 2000 * (η / q₂) ≤ q₂ * (η / q₂) := Nat.mul_le_mul_right _ hq₂2000
      _ ≤ η := Nat.mul_div_le η q₂
  have hsv : s ≤ v₀ := by rw [hv₀, v0L]; omega
  have hbs : 4 ≤ b ^ s := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ b ^ 2 := Nat.pow_le_pow_left hb 2
      _ ≤ b ^ s := Nat.pow_le_pow_right (by omega) hs2
  set Hn : ℕ := (b ^ lv) ^ 100 with hHn
  set δ : ℝ := Hr b η ^ (-(15 : ℝ) / 100) with hδ
  have hHr0 : 0 < Hr b η := Hr_pos b η hb
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hb0r : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hb1r : (1 : ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
  have hHr_eq : ∀ x : ℝ, Hr b η ^ x = (b : ℝ) ^ ((η : ℝ) * x) := by
    intro x; rw [Hr, ← Real.rpow_natCast, ← Real.rpow_mul hb0r.le]
  -- the Diophantine test (T1 at the lower edge of every restricted block)
  have htest : ∀ p ∈ delSet E w, p.2 ≠ v₀ → ∀ n : ℕ, 1 ≤ n → n ≤ Hn →
      δ ≤ dist1 ((n : ℝ) * (((P.coeff 1).toNat * (if p.1 then k₁ else k₂) : ℕ) : ℝ)
        / ((b ^ prevE E p.2 : ℕ) : ℝ)) := by
    intro p hp hpv n hn1 hnH
    have hpE : p.2 ∈ E := ((mem_delSet E w p).mp hp).1
    obtain ⟨hprE, hv0pr, _⟩ :=
      prevE_mem E v₀ p.2 hv0E (lt_of_le_of_ne (hEv p.2 hpE).1 (Ne.symm hpv))
    have hpre : prevE E p.2 ≤ eH b K η := (hEv _ hprE).2
    have hVR : VR b η K (prevE E p.2) := by
      constructor
      · rw [hHr_eq, ← Real.rpow_natCast]
        refine Real.rpow_le_rpow_of_exponent_le hb1r ?_
        have : (η : ℝ) / 100 ≤ ((η / 100 + 1 : ℕ) : ℝ) := by
          have h := Nat.div_add_mod η 100
          have hm := Nat.mod_lt η (by norm_num : 0 < 100)
          have : η < 100 * (η / 100 + 1) := by omega
          have : (η : ℝ) < 100 * ((η / 100 + 1 : ℕ) : ℝ) := by exact_mod_cast this
          linarith
        have h2 : ((η / 100 + 1 : ℕ) : ℝ) ≤ (prevE E p.2 : ℝ) := by
          exact_mod_cast (show η / 100 + 1 ≤ prevE E p.2 by rw [hv₀, v0L] at hv0pr; exact hv0pr)
        have : (η : ℝ) * (1 / 100) = (η : ℝ) / 100 := by ring
        linarith
      · have n6 : b ^ prevE E p.2 ≤ K * b ^ (η / 100) := by
          calc b ^ prevE E p.2 ≤ b ^ eH b K η := Nat.pow_le_pow_right (by omega) hpre
            _ ≤ K * b ^ (η / 100) := by
              rw [eH, pow_add]
              exact Nat.mul_le_mul_right _ (Nat.pow_log_le_self b (by omega))
        have h1 : (b : ℝ) ^ prevE E p.2 ≤ K * (b : ℝ) ^ (η / 100) := by exact_mod_cast n6
        refine h1.trans ?_
        have hK0 : (0 : ℝ) ≤ K := by positivity
        refine mul_le_mul_of_nonneg_left ?_ hK0
        rw [hHr_eq, ← Real.rpow_natCast]
        refine Real.rpow_le_rpow_of_exponent_le hb1r ?_
        have : ((η / 100 : ℕ) : ℝ) ≤ (η : ℝ) / 100 := by
          rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 100)]
          exact_mod_cast Nat.div_mul_le_self η 100
        linarith
    have hT1 : T1 b a η lv K (if p.1 then k₁ else k₂) := by
      obtain ⟨t1, t2, _⟩ := hgood
      split_ifs
      · exact t1
      · exact t2
    have := hT1 (prevE E p.2) hVR (n : ℤ) (by exact_mod_cast (show n ≠ 0 by omega))
      (by rw [Nb]; push_cast; rw [abs_of_nonneg (by positivity)]; exact_mod_cast hnH)
    convert this using 2
    push_cast; ring
  -- the per-shift deletion
  set ζ : ℝ := ((b : ℝ) ^ s)⁻¹ with hζ
  have hbsr : (0 : ℝ) < (b : ℝ) ^ s := by positivity
  have hζ0 : 0 ≤ ζ := by positivity
  have hζ1 : ζ ≤ 1 := by
    rw [hζ]; exact inv_le_one_of_one_le₀ (one_le_pow₀ hb1r)
  set Hh : ℝ := ((b ^ η : ℕ) : ℝ) with hHh
  have hHh0 : 0 < Hh := by rw [hHh]; exact_mod_cast (show 0 < b ^ η by positivity)
  have hHhHr : Hh = Hr b η := by rw [hHh, Hr]; push_cast; ring
  have hJζ : (J : ℝ) ≤ Hh * ζ := by
    have n1 : J * b ^ s ≤ b ^ η := by
      rw [hJ, Jη, ← pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega)
    have : (J : ℝ) * (b : ℝ) ^ s ≤ Hh := by rw [hHh]; exact_mod_cast n1
    rw [hζ, ← div_eq_mul_inv, le_div_iff₀ hbsr]; exact this
  have hHn1 : 1 / ((Hn : ℝ) + 1) ≤ ζ := by
    have n2 : b ^ s ≤ Hn := by
      rw [hHn, ← pow_mul]; exact Nat.pow_le_pow_right (by omega) (by omega)
    have : (b : ℝ) ^ s ≤ (Hn : ℝ) + 1 := by
      have : ((b ^ s : ℕ) : ℝ) ≤ (Hn : ℝ) := by exact_mod_cast n2
      push_cast at this; linarith
    rw [hζ, one_div]
    exact inv_anti₀ hbsr this
  have hHn2 : (Hn : ℝ) / δ ≤ Hh * ζ := by
    have n3 : 100 * lv + s ≤ η := by omega
    have e1 : (Hn : ℝ) * (b : ℝ) ^ s = (b : ℝ) ^ (100 * lv + s) := by
      rw [hHn]; push_cast; rw [← pow_mul, ← pow_add]; ring_nf
    have e2 : (b : ℝ) ^ (100 * lv + s) ≤ Hr b η ^ ((85 : ℝ) / 100) := by
      rw [hHr_eq, ← Real.rpow_natCast]
      refine Real.rpow_le_rpow_of_exponent_le hb1r ?_
      have : ((100 * lv + s : ℕ) : ℝ) ≤ (η : ℝ) * (85 / 100) := by
        have : 100 * (100 * lv + s) ≤ 85 * η := by omega
        have : (100 : ℝ) * ((100 * lv + s : ℕ) : ℝ) ≤ 85 * (η : ℝ) := by exact_mod_cast this
        linarith
      exact this
    have e3 : Hr b η ^ ((85 : ℝ) / 100) * Hr b η ^ ((15 : ℝ) / 100) = Hr b η := by
      rw [← Real.rpow_add hHr0]; norm_num
    have e4 : (Hn : ℝ) / δ = (Hn : ℝ) * Hr b η ^ ((15 : ℝ) / 100) := by
      rw [hδ, div_eq_mul_inv, ← Real.rpow_neg hHr0.le]; congr 2; ring
    rw [e4, hζ, hHhHr, ← div_eq_mul_inv, le_div_iff₀ hbsr]
    have h15 : 0 ≤ Hr b η ^ ((15 : ℝ) / 100) := by positivity
    calc (Hn : ℝ) * Hr b η ^ ((15 : ℝ) / 100) * (b : ℝ) ^ s
        = ((Hn : ℝ) * (b : ℝ) ^ s) * Hr b η ^ ((15 : ℝ) / 100) := by ring
      _ ≤ Hr b η ^ ((85 : ℝ) / 100) * Hr b η ^ ((15 : ℝ) / 100) := by
          rw [e1]; exact mul_le_mul_of_nonneg_right e2 h15
      _ = Hr b η := e3
  have hper : ∀ t ∈ range J, Int.claim_block_deletion_E (T t) (π t)
        (fun h => ‖avg (H - t) (Int.claim_block_deletion_cube (K'' + 1) h
          (fun u : ℤ => Spec.e (PsiLow b P γ K η k₁ k₂ x₀ t u.toNat)))‖)
      ≤ Int.claim_block_deletion_E (T t) (π t)
        (fun h => ‖avg (H - t) (Int.claim_block_deletion_cube (K'' + 1) h
          (phiB b P γ x₀ t E true k₁ w))‖) + Cε * ζ := by
    intro t ht
    rw [mem_range] at ht
    obtain ⟨hY, hYH⟩ := shift_len H J t h2JH ht
    have hY1 : Hh ≤ 2 * ((H - t : ℕ) : ℝ) := by
      have : ((H : ℕ) : ℝ) ≤ ((2 * (H - t) : ℕ) : ℝ) := Nat.cast_le.mpr hYH
      push_cast at this ⊢; exact this
    have hY2 : ((H - t : ℕ) : ℝ) ≤ Hh := Nat.cast_le.mpr (Nat.sub_le H t)
    rw [← Int.claim_block_deletion_E_const (T t) (π t) (h1 t)]
    refine Int.claim_block_deletion_E_mono (T t) (π t) (h0 t) _ _ (fun τ hτ τ' hτ' => ?_)
    rw [Fintype.mem_piFinset] at hτ hτ'
    exact low_step b hb P hd hlead γ K η k₁ k₂ x₀ t K'' J (H - t) hY hk₁1 hk₂1 hpos E w hw hEsup
      v₀ hv0E (fun v hv => (hEv v hv).1) s σ τ τ' (fun i => hT t i _ (hτ i))
      (fun i => hT t i _ (hτ' i)) (fun p hp hpv => hbot t p hp hpv _ (hτ _))
      (fun p hp hpv => hbot t p hp hpv _ (hτ' _)) (fun p hp hpv => hres t p hp hpv _ (hτ _))
      (fun p hp hpv => hres t p hp hpv _ (hτ' _)) hsv hbs Hn δ hδ0 htest Emax hEcard Hh ζ hHh0
      hY1 hY2 hJζ hHn1 hHn2 hζ hζ0 hζ1
  -- sum over the shifts
  have hsum2 := sum_le_sum hper
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul] at hsum2
  have hζb : ζ ≤ b * Hh ^ (-c₂) := by
    have := zeta_bound b η q₂ ns hb (le_trans (by norm_num) hq₂2000) hns
    rw [← hs_eq] at this
    exact this
  have hHh1 : (1 : ℝ) ≤ Hh := by rw [hHh]; exact_mod_cast hH1
  exact final_combine C Cε c c₂ b J Hh ζ _ _ hsum2 hsum hζb hHh1 (by positivity) hCε0
    (by positivity) hζ0

/-- SUB-LEMMA `cube_core` (PROVED from `cube_core_low` + `high_delete`; PR "Linear polynomials", pair case, after the guard at `V_top`
and the first shift `t < J`; INT §8 with `Y ← H`, `J = ⌊H^{.18}⌋`). For good pairs, with
`K ≤ b^{q₁(η+1)}` (so the number of blocks is bounded in terms of `q₁, q₂`), there are `K' > D`
differencing steps in `y` and, for each shift `t`, draw sets `T t i ⊆ [-J, J]` with probability
laws `π t i` (the PR's: restricted draws deleting the blocks `V ≤ K H^{.01}`, interval draws
`[0, Δt)` for `K H^{.01} < V ≤ V_top`, `deg R + 2` free draws in `[0, J)`) such that the
shift-averaged mean of the absolute `y`-averages of the twist-free `K'`-cubes of the low-digit
difference phase saves a fixed power of `H` (retained block `U` of label 1; carry-automaton cube
bound). -/
theorem cube_core (b : ℕ) (hb : 2 ≤ b) (P : Polynomial ℤ) (hd : P.natDegree = 1)
    (hlead : 0 < P.leadingCoeff) (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ)
    (q₁ : ℕ) (hq₁ : 1 ≤ q₁) :
    ∃ q₂₁ : ℕ, ∀ q₂, q₂₁ ≤ q₂ → ∃ K' : ℕ, D < K' ∧ ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∃ η₀ : ℕ,
      ∀ η, η₀ ≤ η → ∀ X K : ℕ, Hr b η ^ 2 ≤ K → K ≤ X → K ≤ b ^ (q₁ * (η + 1)) →
        ∀ k₁ ∈ Ico K (2 * K), ∀ k₂ ∈ Ico K (2 * K),
        Good b (P.coeff 1).toNat η (η / q₂) K k₁ k₂ → ∀ x₀ : ℕ, X ≤ x₀ →
        ∃ T : ℕ → Fin K' → Finset ℤ, ∃ π : ℕ → Fin K' → ℤ → ℝ,
          (∀ t i τ, 0 ≤ π t i τ) ∧ (∀ t i, ∑ τ ∈ T t i, π t i τ = 1) ∧
          (∀ t i, ∀ τ ∈ T t i, |τ| ≤ ((Jη b η : ℕ) : ℤ)) ∧
          ∑ t ∈ range (Jη b η), Int.claim_block_deletion_E (T t) (π t)
              (fun h => ‖avg (b ^ η - t) (Int.claim_block_deletion_cube K' h
                (fun u : ℤ => Spec.e (Psi0 b P γ K η k₁ k₂ x₀ t u.toNat)))‖)
            ≤ C * (Jη b η : ℝ) * ((b ^ η : ℕ) : ℝ) ^ (-c) := by
  obtain ⟨q₂₁, hlow⟩ := cube_core_low b hb P hd hlead γ hγ D q₁ hq₁
  refine ⟨q₂₁, fun q₂ hq₂ => ?_⟩
  obtain ⟨K'', hK'', c, hc, C, η₀, hL⟩ := hlow q₂ hq₂
  set a := (P.coeff 1).toNat with ha_def
  have hlc : P.leadingCoeff = P.coeff 1 := by rw [Polynomial.leadingCoeff, hd]
  have ha : 1 ≤ a := by have := hlead; rw [hlc] at this; rw [ha_def]; omega
  set Q₀ : ℝ := 4 * ((K'' : ℝ) + 2) + 4 * ((4 + 2 * a * b) * (2 * (K'' : ℝ) + 5) + 6) with hQ₀
  set Cε : ℝ := 2 ^ (K'' + 3) * Q₀ with hCε
  have hCε0 : 0 ≤ Cε := by rw [hCε, hQ₀]; positivity
  set c' : ℝ := min c (1 / 1000) with hc'
  have hc'0 : 0 < c' := lt_min hc (by norm_num)
  refine ⟨K'' + 1, hK'', c', hc'0, |C| + Cε * b, max η₀ (1000 + (P.coeff 0).natAbs), ?_⟩
  intro η hη X K hK hKX hKq k₁ hk₁ k₂ hk₂ hgood x₀ hx₀
  obtain ⟨T, π, h0, h1, hT, hT0, hsum⟩ := hL η (le_trans (le_max_left _ _) hη) X K hK hKX hKq
    k₁ hk₁ k₂ hk₂ hgood x₀ hx₀
  refine ⟨T, π, h0, h1, hT, ?_⟩
  have hη2 : 1000 + (P.coeff 0).natAbs ≤ η := le_trans (le_max_right _ _) hη
  have hη1000 : 1000 ≤ η := by omega
  set H := b ^ η with hH
  set J := Jη b η with hJ
  have hb1 : 1 < b := by omega
  have hJ1 : 1 ≤ J := Nat.one_le_pow _ _ (by omega)
  have h2JH : 2 * J ≤ H := by
    have hm : 18 * η / 100 + 1 ≤ η := by omega
    calc 2 * J ≤ b * J := Nat.mul_le_mul_right _ hb
      _ = b ^ (18 * η / 100 + 1) := by rw [hJ, Jη, pow_succ, mul_comm]
      _ ≤ H := Nat.pow_le_pow_right (by omega) hm
  have hH1 : 1 ≤ H := Nat.one_le_pow _ _ (by omega)
  have hKH : H ≤ K := by
    have h1 := Hr_one_le b η hb
    have : Hr b η ≤ K := by nlinarith
    have : ((b ^ η : ℕ) : ℝ) ≤ K := by rw [Hr] at this; push_cast; exact this
    exact_mod_cast this
  have hK1 : 1 ≤ K := le_trans hH1 hKH
  have hc0 : (P.coeff 0).natAbs < H := by
    have := Nat.lt_pow_self (n := η) hb1
    omega
  have hpos : ∀ k, 1 ≤ k → ∀ y, 0 ≤ P.eval ((k * (x₀ + y) : ℕ) : ℤ) := by
    intro k hk y
    rw [lin_eval P hd]
    have hc1 : 1 ≤ P.coeff 1 := by have := hlead; rw [hlc] at this; omega
    have hn : x₀ ≤ k * (x₀ + y) := by nlinarith
    have : ((x₀ : ℕ) : ℤ) ≤ ((k * (x₀ + y) : ℕ) : ℤ) := by exact_mod_cast hn
    have hx : (H : ℤ) ≤ x₀ := by exact_mod_cast (le_trans hKH (le_trans hKX hx₀))
    have : -((P.coeff 0).natAbs : ℤ) ≤ P.coeff 0 := by omega
    have : ((P.coeff 0).natAbs : ℤ) < H := by exact_mod_cast hc0
    nlinarith
  have hW2 : 2 * WH b K η ≤ b ^ eH b K η := by
    have n4 : WH b K η * b ^ gH η = b ^ eH b K η := by
      rw [WH, ← pow_add]; congr 1
      rw [eH, gH]; omega
    have hg : 2 ≤ b ^ gH η := by
      have : 1 ≤ gH η := by rw [gH]; omega
      calc 2 ≤ b := hb
        _ = b ^ 1 := (pow_one b).symm
        _ ≤ b ^ gH η := Nat.pow_le_pow_right (by omega) this
    rw [← n4, mul_comm 2]; exact Nat.mul_le_mul_left _ hg
  rw [mem_Ico] at hk₁ hk₂
  -- per shift: delete the high digits
  have hper : ∀ t ∈ range J, Int.claim_block_deletion_E (T t) (π t)
        (fun h => ‖avg (H - t) (Int.claim_block_deletion_cube (K'' + 1) h
          (fun u : ℤ => Spec.e (Psi0 b P γ K η k₁ k₂ x₀ t u.toNat)))‖)
      ≤ Int.claim_block_deletion_E (T t) (π t)
        (fun h => ‖avg (H - t) (Int.claim_block_deletion_cube (K'' + 1) h
          (fun u : ℤ => Spec.e (PsiLow b P γ K η k₁ k₂ x₀ t u.toNat)))‖)
        + Cε * ((b : ℝ) ^ gH η)⁻¹ := by
    intro t ht
    rw [mem_range] at ht
    have hY : 1 ≤ H - t := by omega
    have hY1 : ((b ^ η : ℕ) : ℝ) ≤ 2 * ((H - t : ℕ) : ℝ) := by
      have : H ≤ 2 * (H - t) := by omega
      exact_mod_cast this
    have hY2 : ((H - t : ℕ) : ℝ) ≤ ((b ^ η : ℕ) : ℝ) := by exact_mod_cast Nat.sub_le H t
    rw [← Int.claim_block_deletion_E_const (T t) (π t) (h1 t)]
    refine Int.claim_block_deletion_E_mono (T t) (π t) (h0 t) _ _ (fun τ hτ τ' hτ' => ?_)
    rw [Fintype.mem_piFinset] at hτ hτ'
    have hh : ∀ i, |(τ - τ') i| ≤ 2 * (J : ℤ) := by
      intro i
      rw [Pi.sub_apply]
      have a1 := hT t i (τ i) (hτ i)
      have a2 := hT t i (τ' i) (hτ' i)
      have := abs_sub (τ i) (τ' i)
      linarith
    have hh0 : |(τ - τ') 0| < (ΔH b (P.coeff 1).toNat K η : ℤ) := by
      rw [Pi.sub_apply]
      have a1 := hT0 t (τ 0) (hτ 0)
      have a2 := hT0 t (τ' 0) (hτ' 0)
      rw [abs_lt]; constructor <;> linarith
    have hdel := high_delete b hb P hd hlead γ K η k₁ k₂ x₀ t K'' J (H - t) hY hk₁.1 hk₁.2
      hk₂.1 hk₂.2 hpos hW2 (τ - τ') hh hh0
    refine hdel.trans (add_le_add le_rfl ?_)
    exact eps_bound b a K η K'' (H - t) hb ha hK1 hη1000 hY1 hY2
  have hsum2 := sum_le_sum hper
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul] at hsum2
  set Hh : ℝ := ((b ^ η : ℕ) : ℝ) with hHh
  have hHh1 : (1 : ℝ) ≤ Hh := by rw [hHh]; exact_mod_cast hH1
  have hinv := inv_pow_gH_le b η hb
  have hJ0 : (0 : ℝ) ≤ (J : ℝ) := by positivity
  have e1 : Hh ^ (-c) ≤ Hh ^ (-c') :=
    Real.rpow_le_rpow_of_exponent_le hHh1 (by have := min_le_left c (1 / 1000); linarith)
  have e2 : Hh ^ (-(1 / 1000 : ℝ)) ≤ Hh ^ (-c') :=
    Real.rpow_le_rpow_of_exponent_le hHh1 (by have := min_le_right c (1 / 1000); linarith)
  have e0 : 0 ≤ Hh ^ (-c) := by positivity
  have e0' : 0 ≤ Hh ^ (-c') := by positivity
  have t1 : C * (J : ℝ) * Hh ^ (-c) ≤ |C| * (J : ℝ) * Hh ^ (-c') := by
    have := le_abs_self C
    have h3 : C * (J : ℝ) * Hh ^ (-c) ≤ |C| * (J : ℝ) * Hh ^ (-c) := by
      have : (0 : ℝ) ≤ (J : ℝ) * Hh ^ (-c) := by positivity
      nlinarith
    have h4 : |C| * (J : ℝ) * Hh ^ (-c) ≤ |C| * (J : ℝ) * Hh ^ (-c') := by
      have : (0 : ℝ) ≤ |C| * (J : ℝ) := by positivity
      exact mul_le_mul_of_nonneg_left e1 this
    linarith
  have t2 : (J : ℝ) * (Cε * ((b : ℝ) ^ gH η)⁻¹) ≤ Cε * b * (J : ℝ) * Hh ^ (-c') := by
    have h5 : ((b : ℝ) ^ gH η)⁻¹ ≤ b * Hh ^ (-c') := by
      refine hinv.trans ?_
      have : (0 : ℝ) ≤ b := by positivity
      exact mul_le_mul_of_nonneg_left e2 this
    have h6 : (0 : ℝ) ≤ (J : ℝ) * Cε := by positivity
    calc (J : ℝ) * (Cε * ((b : ℝ) ^ gH η)⁻¹) = ((J : ℝ) * Cε) * ((b : ℝ) ^ gH η)⁻¹ := by ring
      _ ≤ ((J : ℝ) * Cε) * (b * Hh ^ (-c')) := mul_le_mul_of_nonneg_left h5 h6
      _ = Cε * b * (J : ℝ) * Hh ^ (-c') := by ring
  calc _ ≤ _ := hsum2
    _ ≤ C * (J : ℝ) * Hh ^ (-c) + (J : ℝ) * (Cε * ((b : ℝ) ^ gH η)⁻¹) := by linarith [hsum]
    _ ≤ |C| * (J : ℝ) * Hh ^ (-c') + Cε * b * (J : ℝ) * Hh ^ (-c') := add_le_add t1 t2
    _ = (|C| + Cε * b) * (J : ℝ) * Hh ^ (-c') := by ring

/-- SUB-LEMMA B_low (PR "Linear polynomials", pair case, after the guard: block deletion with
`Y ← H`, `J = ⌊H^{.18}⌋`, interval draws for the high blocks, `deg R + 2` free draws, and the
carry-automaton cube bound `O(L^{-c₅})`): for good pairs, the shift-averaged differenced run sums
of the digit phase BELOW `V_top` save a power of `H`, uniformly in the run start and the twist.
PROVED from `cube_core` by the generic glue `runs_of_cubes` (iterated Cauchy–translate, the twist
dies in the cube, power mean over `t`). -/
theorem run_low_digits (b : ℕ) (hb : 2 ≤ b) (P : Polynomial ℤ) (hd : P.natDegree = 1)
    (hlead : 0 < P.leadingCoeff) (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ)
    (q₁ : ℕ) (hq₁ : 1 ≤ q₁) :
    ∃ q₂₁ : ℕ, ∀ q₂, q₂₁ ≤ q₂ → ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∃ η₀ : ℕ, ∀ η, η₀ ≤ η →
      ∀ X K : ℕ, Hr b η ^ 2 ≤ K → K ≤ X → K ≤ b ^ (q₁ * (η + 1)) →
        ∀ k₁ ∈ Ico K (2 * K), ∀ k₂ ∈ Ico K (2 * K),
        Good b (P.coeff 1).toNat η (η / q₂) K k₁ k₂ → ∀ x₀ : ℕ, X ≤ x₀ →
        ∀ Q : Polynomial ℝ, Q.natDegree ≤ D →
        ∑ t ∈ range (Jη b η), ‖∑ y ∈ range (b ^ η - t), Spec.e (
            γ * ((CA.sd b (rlow b P K η k₁ x₀ y + (P.coeff 1).toNat * k₁ * t) : ℝ)
              - CA.sd b (rlow b P K η k₁ x₀ y))
            - γ * ((CA.sd b (rlow b P K η k₂ x₀ y + (P.coeff 1).toNat * k₂ * t) : ℝ)
              - CA.sd b (rlow b P K η k₂ x₀ y))
            + (Q.eval ((y + t : ℕ) : ℝ) - Q.eval (y : ℝ)))‖
          ≤ C * (Jη b η : ℝ) * ((b ^ η : ℕ) : ℝ) ^ (1 - c) := by
  obtain ⟨q₂₁, hcore⟩ := cube_core b hb P hd hlead γ hγ D q₁ hq₁
  refine ⟨q₂₁, fun q₂ hq₂ => ?_⟩
  obtain ⟨K', hK', c, hc, C, η₀, hG⟩ := hcore q₂ hq₂
  set pr : ℝ := ((2 ^ K' : ℕ) : ℝ) with hpr
  have hpr0 : 0 < pr := by rw [hpr]; positivity
  set c₀ : ℝ := min c (1 / 2) with hc₀
  have hc₀0 : 0 < c₀ := lt_min hc (by norm_num)
  have hc₀c : c₀ ≤ c := min_le_left _ _
  have hc₀h : c₀ ≤ 1 / 2 := min_le_right _ _
  set M : ℝ := |C| + 28 * 2 ^ K' with hM
  have hM0 : 0 ≤ M := by positivity
  refine ⟨c₀ * pr⁻¹, by positivity, M ^ (pr⁻¹), max η₀ 1, ?_⟩
  intro η hη X K hK hKX hKq k₁ hk₁ k₂ hk₂ hgood x₀ hx₀ Q hQ
  obtain ⟨T, π, h0, h1, hT, hsum⟩ := hG η (le_trans (le_max_left _ _) hη) X K hK hKX hKq k₁ hk₁
    k₂ hk₂ hgood x₀ hx₀
  have hη1 : 1 ≤ η := le_trans (le_max_right _ _) hη
  set H := b ^ η with hH
  set J := Jη b η with hJ
  have hJ1 : 1 ≤ J := Nat.one_le_pow _ _ (by omega)
  have h2JH : 2 * J ≤ H := by
    have hm : 18 * η / 100 + 1 ≤ η := by omega
    calc 2 * J ≤ b * J := Nat.mul_le_mul_right _ hb
      _ = b ^ (18 * η / 100 + 1) := by rw [hJ, Jη, pow_succ, mul_comm]
      _ ≤ H := Nat.pow_le_pow_right (by omega) hm
  have hJ2 : J ^ 2 ≤ H := by
    rw [hJ, Jη, ← pow_mul]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  set Hh : ℝ := ((H : ℕ) : ℝ) with hHh
  have hH1n : 1 ≤ H := Nat.one_le_pow _ _ (by omega)
  have hH1 : (1 : ℝ) ≤ Hh := by rw [hHh]; exact_mod_cast hH1n
  have hHpos : (0 : ℝ) < Hh := by linarith
  set g : ℕ → ℤ → ℂ := fun t u => Spec.e (Psi0 b P γ K η k₁ k₂ x₀ t u.toNat) with hg
  set Qt : ℕ → Polynomial ℝ := fun t => Q.comp (Polynomial.X + Polynomial.C (t : ℝ)) - Q with hQt
  have hQdeg : ∀ t, (Qt t).degree < K' := by
    intro t
    have h1' : (Q.comp (Polynomial.X + Polynomial.C (t:ℝ))).natDegree ≤ D := by
      rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_add_C, mul_one]; exact hQ
    have h2' := Polynomial.natDegree_sub_le (Q.comp (Polynomial.X + Polynomial.C (t:ℝ))) Q
    have h3 : (Qt t).natDegree < K' := by simp only [hQt]; omega
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree (by exact_mod_cast h3)
  have hgn : ∀ t u, ‖g t u‖ ≤ 1 := fun t u => (PA.e_norm _).le
  have hB : ∑ t ∈ range J, Int.claim_block_deletion_E (T t) (π t)
      (fun h => ‖avg (H - t) (Int.claim_block_deletion_cube K' h (g t))‖) ≤ J * (|C| * Hh ^ (-c)) := by
    refine hsum.trans ?_
    have : C * (J : ℝ) * Hh ^ (-c) ≤ |C| * (J : ℝ) * Hh ^ (-c) := by
      have := le_abs_self C
      have h0' : (0 : ℝ) ≤ (J : ℝ) * Hh ^ (-c) := by positivity
      nlinarith
    linarith
  have hmain := runs_of_cubes J H J K' hJ1 h2JH g hgn Qt hQdeg T π h0 h1 hT _ hB
  -- the summands agree
  have hLHS : ∑ t ∈ range J, ‖∑ y ∈ range (H - t), Spec.e (
            γ * ((CA.sd b (rlow b P K η k₁ x₀ y + (P.coeff 1).toNat * k₁ * t) : ℝ)
              - CA.sd b (rlow b P K η k₁ x₀ y))
            - γ * ((CA.sd b (rlow b P K η k₂ x₀ y + (P.coeff 1).toNat * k₂ * t) : ℝ)
              - CA.sd b (rlow b P K η k₂ x₀ y))
            + (Q.eval ((y + t : ℕ) : ℝ) - Q.eval (y : ℝ)))‖
      = ∑ t ∈ range J, ‖∑ y ∈ range (H - t), Spec.e ((Qt t).eval (y : ℝ)) * g t y‖ := by
    refine sum_congr rfl (fun t _ => ?_)
    congr 1
    refine sum_congr rfl (fun y _ => ?_)
    rw [← CA.e_add]
    congr 1
    simp only [hQt, Psi0, Int.toNat_natCast, Polynomial.eval_sub, Polynomial.eval_comp,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    push_cast; ring
  rw [hLHS]
  refine hmain.trans ?_
  -- bound the error term
  have hJr : ((J : ℕ) : ℝ) ≤ Hh ^ ((1 : ℝ) / 2) := by
    have h1' : ((J : ℝ) ^ 2) ^ ((1 : ℝ) / 2) ≤ Hh ^ ((1 : ℝ) / 2) :=
      Real.rpow_le_rpow (by positivity) (by rw [hHh]; exact_mod_cast hJ2) (by norm_num)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), show ((2 : ℕ) : ℝ) * (1 / 2) = 1 by
      norm_num, Real.rpow_one] at h1'
  have hJH : (J : ℝ) / Hh ≤ Hh ^ (-c₀) := by
    have e1 : (J : ℝ) / Hh ≤ Hh ^ ((1 : ℝ) / 2) / Hh := div_le_div_of_nonneg_right hJr hHpos.le
    have e2 : Hh ^ ((1 : ℝ) / 2) / Hh = Hh ^ (-(1 / 2 : ℝ)) := by
      rw [div_eq_iff hHpos.ne', ← Real.rpow_add_one hHpos.ne']; norm_num
    rw [e2] at e1
    exact e1.trans (Real.rpow_le_rpow_of_exponent_le hH1 (by linarith))
  have hJH0 : 0 ≤ (J : ℝ) / Hh := by positivity
  have hJH1 : (J : ℝ) / Hh ≤ 1 := by
    rw [div_le_one hHpos, hHh]; exact_mod_cast (le_trans (by omega : J ≤ 2 * J) h2JH)
  have hsq : ((J : ℝ) / Hh) ^ 2 ≤ (J : ℝ) / Hh := by nlinarith
  have hHc : Hh ^ (-c) ≤ Hh ^ (-c₀) := Real.rpow_le_rpow_of_exponent_le hH1 (by linarith)
  have hX : |C| * Hh ^ (-c) + 2 ^ K' * (12 * (J : ℝ) / Hh + 16 * ((J : ℝ) / Hh) ^ 2)
      ≤ M * Hh ^ (-c₀) := by
    have e12 : 12 * (J : ℝ) / Hh = 12 * ((J : ℝ) / Hh) := by ring
    rw [e12, hM]
    have hC0 : 0 ≤ |C| := abs_nonneg C
    have h2 : (0 : ℝ) ≤ 2 ^ K' := by positivity
    have hc0' : 0 ≤ Hh ^ (-c₀) := by positivity
    have a1 : |C| * Hh ^ (-c) ≤ |C| * Hh ^ (-c₀) := mul_le_mul_of_nonneg_left hHc hC0
    have a2 : 12 * ((J : ℝ) / Hh) + 16 * ((J : ℝ) / Hh) ^ 2 ≤ 28 * Hh ^ (-c₀) := by nlinarith
    have a3 := mul_le_mul_of_nonneg_left a2 h2
    nlinarith
  have hX0 : 0 ≤ |C| * Hh ^ (-c) + 2 ^ K' * (12 * (J : ℝ) / Hh + 16 * ((J : ℝ) / Hh) ^ 2) := by
    positivity
  have hroot := Real.rpow_le_rpow hX0 hX (by positivity : (0 : ℝ) ≤ pr⁻¹)
  rw [Real.mul_rpow hM0 (by positivity), ← Real.rpow_mul hHpos.le] at hroot
  have hJ0 : (0 : ℝ) ≤ J := by positivity
  have hHJ : (0 : ℝ) ≤ Hh * J := by positivity
  calc Hh * (J : ℝ) * (|C| * Hh ^ (-c) + 2 ^ K' * (12 * (J : ℝ) / Hh
          + 16 * ((J : ℝ) / Hh) ^ 2)) ^ pr⁻¹
      ≤ Hh * (J : ℝ) * (M ^ pr⁻¹ * Hh ^ (-c₀ * pr⁻¹)) := mul_le_mul_of_nonneg_left hroot hHJ
    _ = M ^ pr⁻¹ * (J : ℝ) * (Hh * Hh ^ (-c₀ * pr⁻¹)) := by ring
    _ = M ^ pr⁻¹ * (J : ℝ) * Hh ^ (1 - c₀ * pr⁻¹) := by
        rw [sub_eq_add_neg, Real.rpow_add hHpos, Real.rpow_one, neg_mul]

set_option maxHeartbeats 2000000 in
/-- SUB-LEMMA B (PR: on each complete run of a good pair: guard at `V_top`, block deletion by
Section 8 with `Y ← H`, `J = ⌊H^{.18}⌋`, interval draws for the high blocks, `deg R + 2` free
draws, carry-automaton cube bound `O(L^{-c₅})`). Here `a = P.coeff 1`. -/
theorem run_bound_of_good (b : ℕ) (hb : 2 ≤ b) (P : Polynomial ℤ) (hd : P.natDegree = 1)
    (hlead : 0 < P.leadingCoeff) (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ)
    (q₁ : ℕ) (hq₁ : 1 ≤ q₁) :
    ∃ q₂₁ : ℕ, ∀ q₂, q₂₁ ≤ q₂ → ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∃ η₀ : ℕ, ∀ η, η₀ ≤ η →
      ∀ X K : ℕ, Hr b η ^ 2 ≤ K → K ≤ X → K ≤ b ^ (q₁ * (η + 1)) →
        ∀ k₁ ∈ Ico K (2 * K), ∀ k₂ ∈ Ico K (2 * K),
        Good b (P.coeff 1).toNat η (η / q₂) K k₁ k₂ →
        RunBound b P γ D X (b ^ η) k₁ k₂ (C * ((b ^ η : ℕ) : ℝ) ^ (1 - c)) := by
  obtain ⟨q₂₁, hlow⟩ := run_low_digits b hb P hd hlead γ hγ D q₁ hq₁
  refine ⟨q₂₁, fun q₂ hq₂ => ?_⟩
  obtain ⟨c, hc, C, η₀, hL⟩ := hlow q₂ hq₂
  set c' : ℝ := min c (1 / 25) / 2 with hc'
  have hc'0 : 0 < c' := by have := lt_min hc (by norm_num : (0:ℝ) < 1 / 25); positivity
  have hc'c : 2 * c' ≤ c := by have := min_le_left c (1 / 25); rw [hc']; linarith
  have hc'25 : 2 * c' ≤ 1 / 25 := by have := min_le_right c (1 / 25); rw [hc']; linarith
  refine ⟨c', hc'0, 2 * Real.sqrt (|C| + 24 * b), η₀ + (P.coeff 0).natAbs, ?_⟩
  intro η hη X K hK hKX hKq k₁ hk₁ k₂ hk₂ hgood x₀ hx₀ _hx₀2 Q hQ
  set a := (P.coeff 1).toNat with ha_def
  have hlc : P.leadingCoeff = P.coeff 1 := by rw [Polynomial.leadingCoeff, hd]
  have ha1 : 1 ≤ a := by have := hlead; rw [hlc] at this; rw [ha_def]; omega
  set H := b ^ η with hH
  set J := Jη b η with hJ
  set V := Vtop b a K η with hV
  have hb1 : 1 < b := by omega
  have hJ1 : 1 ≤ J := Nat.one_le_pow _ _ (by omega)
  have hJH : J ≤ H := Nat.pow_le_pow_right (by omega) (by omega)
  have hH1 : 1 ≤ H := Nat.one_le_pow _ _ (by omega)
  -- K ≥ H and positivity of the linear values
  have hKH : H ≤ K := by
    have h1 := Hr_one_le b η hb
    have : Hr b η ≤ K := by nlinarith
    have : ((b ^ η : ℕ) : ℝ) ≤ K := by rw [Hr] at this; push_cast; exact this
    exact_mod_cast this
  have hc0 : (P.coeff 0).natAbs < H := by
    have := Nat.lt_pow_self (n := η) hb1
    omega
  have hpos : ∀ k, 1 ≤ k → ∀ y, 0 ≤ P.eval ((k * (x₀ + y) : ℕ) : ℤ) := by
    intro k hk y
    rw [lin_eval P hd]
    have hc1 : 1 ≤ P.coeff 1 := by have := hlead; rw [hlc] at this; omega
    have hn : x₀ ≤ k * (x₀ + y) := by nlinarith
    have : ((x₀ : ℕ) : ℤ) ≤ ((k * (x₀ + y) : ℕ) : ℤ) := by exact_mod_cast hn
    have hx : (H : ℤ) ≤ x₀ := by exact_mod_cast (le_trans hKH (le_trans hKX hx₀))
    have : -((P.coeff 0).natAbs : ℤ) ≤ P.coeff 0 := by omega
    have : ((P.coeff 0).natAbs : ℤ) < H := by exact_mod_cast hc0
    nlinarith
  have hk₁1 : 1 ≤ k₁ := by rw [mem_Ico] at hk₁; have : 1 ≤ K := le_trans hH1 hKH; omega
  have hk₂1 : 1 ≤ k₂ := by rw [mem_Ico] at hk₂; have : 1 ≤ K := le_trans hH1 hKH; omega
  set Φ : ℕ → ℝ := fun y => γ * (Spec.sb b (P.eval ((k₁ * (x₀ + y) : ℕ) : ℤ)) : ℝ)
      - γ * (Spec.sb b (P.eval ((k₂ * (x₀ + y) : ℕ) : ℤ)) : ℝ) + Q.eval (y : ℝ) with hΦ
  show ‖∑ y ∈ range H, Spec.e (Φ y)‖ ≤ 2 * Real.sqrt (|C| + 24 * b) * ((b ^ η : ℕ) : ℝ) ^ (1 - c')
  set Bad : ℕ → ℕ → Prop := fun k y => V ≤ rlow b P K η k x₀ y + a * k * J with hBad
  set Ψ : ℕ → ℕ → ℝ := fun t y =>
    γ * ((CA.sd b (rlow b P K η k₁ x₀ y + a * k₁ * t) : ℝ) - CA.sd b (rlow b P K η k₁ x₀ y))
      - γ * ((CA.sd b (rlow b P K η k₂ x₀ y + a * k₂ * t) : ℝ) - CA.sd b (rlow b P K η k₂ x₀ y))
      + (Q.eval ((y + t : ℕ) : ℝ) - Q.eval (y : ℝ)) with hΨ
  -- off the guard the high digits cancel
  have hdig : ∀ k, 1 ≤ k → ∀ t, t < J → ∀ y, ¬ Bad k y →
      (Spec.sb b (P.eval ((k * (x₀ + (y + t)) : ℕ) : ℤ)) : ℝ) - Spec.sb b (P.eval ((k * (x₀ + y) : ℕ) : ℤ))
        = (CA.sd b (rlow b P K η k x₀ y + a * k * t) : ℝ) - CA.sd b (rlow b P K η k x₀ y) := by
    intro k hk t ht y hy
    have e1 : Spec.sb b (P.eval ((k * (x₀ + (y + t)) : ℕ) : ℤ))
        = CA.sd b ((P.eval ((k * (x₀ + y) : ℕ) : ℤ)).toNat + a * k * t) := by
      show CA.sd b (P.eval ((k * (x₀ + (y + t)) : ℕ) : ℤ)).toNat = _
      rw [n_shift P hd hlead k x₀ y t (hpos k hk y)]
    have e2 : Spec.sb b (P.eval ((k * (x₀ + y) : ℕ) : ℤ))
        = CA.sd b ((P.eval ((k * (x₀ + y) : ℕ) : ℤ)).toNat) := rfl
    rw [e1, e2]
    have hT : a * k * t ≤ a * k * J := Nat.mul_le_mul_left _ ht.le
    simp only [hBad, not_le] at hy
    have hy' : (P.eval ((k * (x₀ + y) : ℕ) : ℤ)).toNat % b ^ (Nat.clog b (4 * a * K * b ^ (22 * η / 100 + 1)))
        + a * k * J < b ^ (Nat.clog b (4 * a * K * b ^ (22 * η / 100 + 1))) := hy
    exact sd_shift_guard b hb (Nat.clog b (4 * a * K * b ^ (22 * η / 100 + 1))) _ _ (by omega)
  have hoff : ∀ t, t < J → ∀ y, ¬ Bad k₁ y → ¬ Bad k₂ y → Φ (y + t) - Φ y = Ψ t y := by
    intro t ht y h1 h2
    have d1 := hdig k₁ hk₁1 t ht y h1
    have d2 := hdig k₂ hk₂1 t ht y h2
    simp only [hΦ, hΨ]
    linear_combination γ * d1 - γ * d2
  set G : ℕ → ℝ := fun k => (((range H).filter (Bad k)).card : ℝ) with hG
  have hrep : ∀ t ∈ range J, ‖∑ y ∈ range (H - t), Spec.e (Φ (y + t) - Φ y)‖
      ≤ ‖∑ y ∈ range (H - t), Spec.e (Ψ t y)‖ + 2 * (G k₁ + G k₂) := by
    intro t ht
    rw [mem_range] at ht
    have r := replace_off_guard (H - t) (fun y => Φ (y + t) - Φ y) (Ψ t)
      (fun y => Bad k₁ y ∨ Bad k₂ y) ((range H).filter (Bad k₁) ∪ (range H).filter (Bad k₂))
      (fun y _ hb => hoff t ht y (fun h => hb (Or.inl h)) (fun h => hb (Or.inr h)))
      (by
        intro y hy hb
        rw [mem_union, mem_filter, mem_filter, mem_range]
        rcases hb with h | h
        · exact Or.inl ⟨by omega, h⟩
        · exact Or.inr ⟨by omega, h⟩)
    refine r.trans (add_le_add le_rfl ?_)
    have h1 := card_union_le ((range H).filter (Bad k₁)) ((range H).filter (Bad k₂))
    have : ((((range H).filter (Bad k₁) ∪ (range H).filter (Bad k₂)).card : ℕ) : ℝ)
        ≤ G k₁ + G k₂ := by simp only [hG]; exact_mod_cast h1
    linarith
  -- guard sets are small
  have hb0 : (0:ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hb1r : (1:ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
  have hV1 : 1 ≤ V := Nat.one_le_pow _ _ (by omega)
  set e := 22 * η / 100 with he
  set f := 18 * η / 100 with hf
  have hGb : ∀ k, 1 ≤ k → k < 2 * K → G k ≤ 6 * b * ((H:ℕ):ℝ) ^ ((96:ℝ) / 100) := by
    intro k hk hk2
    set m := a * k with hm
    have hm1 : 1 ≤ m := by rw [hm]; nlinarith
    set A := (P.eval ((k * (x₀ + 0) : ℕ) : ℤ)).toNat with hA
    have hr : ∀ y, rlow b P K η k x₀ y = (m * y + A) % V := by
      intro y
      have := n_shift P hd hlead k x₀ 0 y (hpos k hk 0)
      simp only [zero_add] at this
      show (P.eval ((k * (x₀ + y) : ℕ) : ℤ)).toNat % Vtop b (P.coeff 1).toNat K η = _
      rw [this, ← ha_def, ← hV, ← hA, ← hm, add_comm]
    have hfil : (range H).filter (Bad k)
        = (range H).filter (fun y => V ≤ (m * y + A) % V + m * J) := by
      refine filter_congr (fun y _ => ?_)
      simp only [hBad, hr y, hm]
    have hgc := guard_count m A V (m * J) H hm1 hV1
    rw [Nat.mul_div_cancel_left J (by omega : 0 < m)] at hgc
    have hVge : m * b ^ e ≤ V := by
      have h1 : 4 * a * K * b ^ (e + 1) ≤ V := Nat.le_pow_clog hb1 _
      have h2 : m ≤ 4 * a * K := by rw [hm]; nlinarith
      have h3 : b ^ e ≤ b ^ (e + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      calc m * b ^ e ≤ (4 * a * K) * b ^ (e + 1) := Nat.mul_le_mul h2 h3
        _ ≤ V := h1
    have heη : e ≤ η := by omega
    have hdiv : m * H / V ≤ b ^ (η - e) := by
      calc m * H / V ≤ m * H / (m * b ^ e) := Nat.div_le_div_left hVge (by positivity)
        _ = H / b ^ e := Nat.mul_div_mul_left _ _ (by omega)
        _ = b ^ (η - e) := Nat.pow_div heη (by omega)
    have hnat : (m * H / V + 2) * (J + 1) ≤ 6 * b ^ (η - e + f) := by
      have p1 : 1 ≤ b ^ (η - e) := Nat.one_le_pow _ _ (by omega)
      have p2 : 1 ≤ b ^ f := Nat.one_le_pow _ _ (by omega)
      have hJf : J = b ^ f := rfl
      have e3 : b ^ (η - e + f) = b ^ (η - e) * b ^ f := pow_add _ _ _
      rw [hJf, e3]
      calc (m * H / V + 2) * (b ^ f + 1) ≤ (b ^ (η - e) + 2) * (b ^ f + 1) :=
            Nat.mul_le_mul (by omega) le_rfl
        _ ≤ (3 * b ^ (η - e)) * (2 * b ^ f) := Nat.mul_le_mul (by omega) (by omega)
        _ = 6 * (b ^ (η - e) * b ^ f) := by ring
    have hexp : ((η - e + f : ℕ) : ℝ) ≤ (96:ℝ) / 100 * η + 1 := by
      have h1 : 22 * η ≤ 100 * e + 99 := by omega
      have h2 : 100 * f ≤ 18 * η := by omega
      obtain ⟨n, hn⟩ : ∃ n, n = η - e + f := ⟨_, rfl⟩
      rw [← hn]
      have h3 : 100 * n ≤ 96 * η + 99 := by omega
      have h4 : (100:ℝ) * n ≤ 96 * η + 99 := by exact_mod_cast h3
      linarith
    have hreal : ((b ^ (η - e + f) : ℕ) : ℝ) ≤ b * ((H:ℕ):ℝ) ^ ((96:ℝ) / 100) := by
      rw [hH]; push_cast
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hb0.le]
      calc (b:ℝ) ^ ((η - e + f : ℕ) : ℝ) ≤ (b:ℝ) ^ ((96:ℝ) / 100 * η + 1) :=
            Real.rpow_le_rpow_of_exponent_le hb1r hexp
        _ = b * (b:ℝ) ^ ((η:ℝ) * ((96:ℝ) / 100)) := by
            rw [Real.rpow_add hb0, Real.rpow_one]; ring_nf
    have hG' : G k ≤ (((m * H / V + 2) * (J + 1) : ℕ) : ℝ) := by
      simp only [hG]; rw [hfil]; push_cast at hgc ⊢; exact hgc
    calc G k ≤ (((m * H / V + 2) * (J + 1) : ℕ) : ℝ) := hG'
      _ ≤ ((6 * b ^ (η - e + f) : ℕ) : ℝ) := by exact_mod_cast hnat
      _ = 6 * ((b ^ (η - e + f) : ℕ) : ℝ) := by push_cast; ring
      _ ≤ 6 * (b * ((H:ℕ):ℝ) ^ ((96:ℝ) / 100)) := by gcongr
      _ = _ := by ring
  have hG1 := hGb k₁ hk₁1 (by rw [mem_Ico] at hk₁; omega)
  have hG2 := hGb k₂ hk₂1 (by rw [mem_Ico] at hk₂; omega)
  -- assemble
  have hsumL := hL η (by omega) X K hK hKX hKq k₁ hk₁ k₂ hk₂ hgood x₀ hx₀ Q hQ
  have hv := vdc_run H J hJ1 hJH Φ
  set hh : ℝ := ((H:ℕ):ℝ) with hhh
  have hhpos : (0:ℝ) < hh := by rw [hhh]; exact_mod_cast (by omega : 0 < H)
  have hh1 : (1:ℝ) ≤ hh := by rw [hhh]; exact_mod_cast hH1
  have hJr : (0:ℝ) < J := by exact_mod_cast hJ1
  have hinner : ∑ t ∈ range J, ‖∑ y ∈ range (H - t), Spec.e (Φ (y + t) - Φ y)‖
      ≤ C * J * hh ^ (1 - c) + J * (2 * (12 * b * hh ^ ((96:ℝ) / 100))) := by
    calc ∑ t ∈ range J, ‖∑ y ∈ range (H - t), Spec.e (Φ (y + t) - Φ y)‖
        ≤ ∑ t ∈ range J, (‖∑ y ∈ range (H - t), Spec.e (Ψ t y)‖ + 2 * (G k₁ + G k₂)) :=
          sum_le_sum hrep
      _ = ∑ t ∈ range J, ‖∑ y ∈ range (H - t), Spec.e (Ψ t y)‖ + J * (2 * (G k₁ + G k₂)) := by
          rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
      _ ≤ C * J * hh ^ (1 - c) + J * (2 * (12 * b * hh ^ ((96:ℝ) / 100))) := by
          gcongr
          all_goals linarith
  have hfinal : ‖∑ y ∈ range H, Spec.e (Φ y)‖ ^ 2 ≤ 4 * (|C| + 24 * b) * hh ^ (2 - 2 * c') := by
    have e1 : hh * hh ^ (1 - c) = hh ^ (2 - c) := by
      rw [show (2:ℝ) - c = 1 + (1 - c) by ring, Real.rpow_add hhpos, Real.rpow_one]
    have e2 : hh * hh ^ ((96:ℝ) / 100) = hh ^ (1 + (96:ℝ) / 100) := by
      rw [Real.rpow_add hhpos, Real.rpow_one]
    have m1 : hh ^ (2 - c) ≤ hh ^ (2 - 2 * c') := Real.rpow_le_rpow_of_exponent_le hh1 (by linarith)
    have m2 : hh ^ (1 + (96:ℝ) / 100) ≤ hh ^ (2 - 2 * c') :=
      Real.rpow_le_rpow_of_exponent_le hh1 (by linarith)
    have hp0 : 0 ≤ hh ^ (2 - 2 * c') := by positivity
    have hq0 : 0 ≤ hh ^ (2 - c) := by positivity
    have hC : C * hh ^ (2 - c) ≤ |C| * hh ^ (2 - 2 * c') := by
      calc C * hh ^ (2 - c) ≤ |C| * hh ^ (2 - c) := by
            exact mul_le_mul_of_nonneg_right (le_abs_self C) hq0
        _ ≤ |C| * hh ^ (2 - 2 * c') := mul_le_mul_of_nonneg_left m1 (abs_nonneg C)
    have hv' : ‖∑ y ∈ range H, Spec.e (Φ y)‖ ^ 2
        ≤ 4 * hh / J * (C * J * hh ^ (1 - c) + J * (2 * (12 * b * hh ^ ((96:ℝ) / 100)))) := by
      refine hv.trans ?_
      have : (0:ℝ) ≤ 4 * (H:ℝ) / J := by positivity
      exact mul_le_mul_of_nonneg_left hinner this
    have hsimp : 4 * hh / J * (C * J * hh ^ (1 - c) + J * (2 * (12 * b * hh ^ ((96:ℝ) / 100))))
        = 4 * (C * (hh * hh ^ (1 - c)) + 24 * b * (hh * hh ^ ((96:ℝ) / 100))) := by
      field_simp; ring
    rw [hsimp, e1, e2] at hv'
    have hb24 : 24 * (b:ℝ) * hh ^ (1 + (96:ℝ) / 100) ≤ 24 * b * hh ^ (2 - 2 * c') := by gcongr
    nlinarith
  have hR0 : 0 ≤ 2 * Real.sqrt (|C| + 24 * b) * hh ^ (1 - c') := by positivity
  have hsq : (2 * Real.sqrt (|C| + 24 * b) * hh ^ (1 - c')) ^ 2 = 4 * (|C| + 24 * b) * hh ^ (2 - 2 * c') := by
    have hp : (hh ^ (1 - c')) ^ 2 = hh ^ (2 - 2 * c') := by
      rw [← Real.rpow_mul_natCast hhpos.le]; congr 1; push_cast; ring
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), hp]; ring
  have hS0 : 0 ≤ ‖∑ y ∈ range H, Spec.e (Φ y)‖ := norm_nonneg _
  have : ‖∑ y ∈ range H, Spec.e (Φ y)‖ ≤ 2 * Real.sqrt (|C| + 24 * b) * hh ^ (1 - c') := by
    nlinarith [hfinal, hsq]
  exact this

lemma runBound_mono (b : ℕ) (P : Polynomial ℤ) (γ : ℝ) (D X H k₁ k₂ : ℕ) (B B' : ℝ)
    (hBB : B ≤ B') (h : RunBound b P γ D X H k₁ k₂ B) : RunBound b P γ D X H k₁ k₂ B' :=
  fun x₀ h1 h2 Q hQ => (h x₀ h1 h2 Q hQ).trans hBB

lemma rpow_inv_le_of_le_pow (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (m : ℕ) (hm : 1 ≤ m)
    (h : x ≤ y ^ m) : x ^ ((1:ℝ) / m) ≤ y := by
  have h1 : x ^ ((1:ℝ) / m) ≤ (y ^ m) ^ ((1:ℝ) / m) :=
    Real.rpow_le_rpow hx h (by positivity)
  rw [one_div, Real.pow_rpow_inv_natCast hy (by omega)] at h1
  rwa [one_div]

/-- pair_linear_runs, proved from A (dense_good) and B (run_bound_of_good). -/
theorem pair_linear_runs (b : ℕ) (hb : 2 ≤ b) (P : Polynomial ℤ) (hd : P.natDegree = 1)
    (hlead : 0 < P.leadingCoeff) (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z)
    (u : ℝ) (hu : 0 < u) (D : ℕ) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      ∀ K : ℕ, (X : ℝ) ^ u ≤ K → K ≤ X →
      ∃ H : ℕ, (X : ℝ) ^ c ≤ H ∧ (H : ℝ) ≤ (X : ℝ) ^ (1 - c) ∧
        (((Ico K (2 * K) ×ˢ Ico K (2 * K)).filter
            (fun p : ℕ × ℕ => ¬ RunBound b P γ D X H p.1 p.2 (C * (H : ℝ) ^ (1 - c)))).card : ℝ)
          ≤ C * (K : ℝ) ^ 2 * (X : ℝ) ^ (-c) := by
  set a : ℕ := (P.coeff 1).toNat with ha_def
  have hlc : P.leadingCoeff = P.coeff 1 := by rw [Polynomial.leadingCoeff, hd]
  have ha : 1 ≤ a := by
    have := hlead; rw [hlc] at this; rw [ha_def]; omega
  set q₁ : ℕ := ⌈2 / u⌉₊ + 2 with hq₁
  have hq₁2 : 2 ≤ q₁ := by omega
  have hq₁r : (2:ℝ) ≤ q₁ := by exact_mod_cast hq₁2
  have hq₁u : 2 / (q₁:ℝ) ≤ u := by
    have h1 : 2 / u ≤ (⌈2/u⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈2/u⌉₊ : ℝ) ≤ q₁ := by rw [hq₁]; push_cast; linarith
    have hq : (0:ℝ) < q₁ := by positivity
    rw [div_le_iff₀ hq]; rw [div_le_iff₀ hu] at h1; nlinarith
  obtain ⟨q₂₀, hA⟩ := dense_good b hb a ha q₁ (by omega)
  obtain ⟨q₂₁, hB⟩ := run_bound_of_good b hb P hd hlead γ hγ D q₁ (by omega)
  set q₂ := max q₂₀ q₂₁ with hq₂
  obtain ⟨cA, hcA, CA, hCA, hAd⟩ := hA q₂ (le_max_left _ _)
  obtain ⟨cB, hcB, CB, η₀, hBr⟩ := hB q₂ (le_max_right _ _)
  have hq₁pos : (0:ℝ) < q₁ := by linarith
  set c : ℝ := min (1 / (2 * q₁)) (min cB (cA / (2 * q₁))) with hc
  have hc0 : 0 < c := lt_min (by positivity) (lt_min hcB (by positivity))
  have hc1 : c ≤ 1 / (2 * q₁) := min_le_left _ _
  have hcB' : c ≤ cB := le_trans (min_le_right _ _) (min_le_left _ _)
  have hcA' : c ≤ cA / (2 * q₁) := le_trans (min_le_right _ _) (min_le_right _ _)
  have hq₁inv : 1 / (2 * (q₁:ℝ)) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  set C' : ℝ := max CA (max CB 0) with hC'
  have hC'0 : 0 ≤ C' := le_trans (le_max_right _ _) (le_max_right _ _)
  have hC'A : CA ≤ C' := le_max_left _ _
  have hC'B : CB ≤ C' := le_trans (le_max_left _ _) (le_max_right _ _)
  refine ⟨c, hc0, by linarith, C', hC'0, b ^ (q₁ * η₀ + 2 * q₁), ?_⟩
  intro X hX K hKl hKu
  have hb1 : 1 < b := by omega
  have hbpos : 0 < b := by omega
  have hX0 : X ≠ 0 := by
    have : 0 < b ^ (q₁ * η₀ + 2 * q₁) := by positivity
    omega
  set n := Nat.log b X with hn_def
  have hn : q₁ * η₀ + 2 * q₁ ≤ n := Nat.le_log_of_pow_le hb1 hX
  have hbn : b ^ n ≤ X := Nat.pow_log_le_self b hX0
  have hXn : X < b ^ (n + 1) := Nat.lt_pow_succ_log_self hb1 X
  set η := n / q₁ with hη
  obtain ⟨t, ht⟩ : ∃ t, t = q₁ * η := ⟨_, rfl⟩
  have htn : t ≤ n ∧ n < t + q₁ := by
    have e1 := Nat.div_add_mod n q₁
    have e2 := Nat.mod_lt n (by omega : 0 < q₁)
    rw [← hη, ← ht] at e1
    omega
  have hηη₀ : η₀ ≤ η := by
    have : q₁ * η₀ ≤ q₁ * η := by rw [← ht]; omega
    exact Nat.le_of_mul_le_mul_left this (by omega)
  set H : ℕ := b ^ η with hH
  have F1 : X ≤ H ^ (2 * q₁) := by
    rw [hH, ← pow_mul]
    have : n + 1 ≤ η * (2 * q₁) := by
      have : η * (2 * q₁) = 2 * t := by rw [ht]; ring
      omega
    exact le_trans hXn.le (Nat.pow_le_pow_right hbpos this)
  have F2 : H ^ q₁ ≤ X := by
    rw [hH, ← pow_mul]
    have : η * q₁ ≤ n := by rw [mul_comm, ← ht]; exact htn.1
    exact le_trans (Nat.pow_le_pow_right hbpos this) hbn
  have F3 : K ≤ b ^ (q₁ * (η + 1)) := by
    have : n + 1 ≤ q₁ * (η + 1) := by rw [mul_add, ← ht]; omega
    exact le_trans hKu (le_trans hXn.le (Nat.pow_le_pow_right hbpos this))
  have hXr : (1:ℝ) ≤ X := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hX0
  have hX0r : (0:ℝ) < X := by linarith
  have hHr : (H : ℝ) = Hr b η := by rw [hH, Hr]; push_cast; ring
  have hH1 : (1:ℝ) ≤ H := by rw [hHr]; exact Hr_one_le b η hb
  have hH0 : (0:ℝ) ≤ H := by linarith
  have R1 : (X:ℝ) ^ ((1:ℝ) / (2 * q₁ : ℕ)) ≤ H :=
    rpow_inv_le_of_le_pow _ _ hX0r.le hH0 _ (by omega) (by exact_mod_cast F1)
  have R1' : (X:ℝ) ^ (1 / (2 * (q₁:ℝ))) ≤ H := by
    have : ((2 * q₁ : ℕ) : ℝ) = 2 * (q₁:ℝ) := by push_cast; ring
    rw [this] at R1; exact R1
  have R2 : (H:ℝ) ≤ (X:ℝ) ^ ((1:ℝ) / q₁) := by
    have h1 : ((H:ℝ) ^ q₁) ^ ((1:ℝ) / q₁) ≤ (X:ℝ) ^ ((1:ℝ) / q₁) :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast F2) (by positivity)
    rwa [one_div, Real.pow_rpow_inv_natCast hH0 (by omega), ← one_div] at h1
  have hHK : Hr b η ^ 2 ≤ K := by
    rw [← hHr]
    have h1 : (H:ℝ) ^ 2 ≤ ((X:ℝ) ^ ((1:ℝ) / q₁)) ^ 2 := by gcongr
    rw [← Real.rpow_natCast ((X:ℝ) ^ ((1:ℝ) / q₁)), ← Real.rpow_mul hX0r.le] at h1
    refine h1.trans (le_trans ?_ hKl)
    refine Real.rpow_le_rpow_of_exponent_le hXr ?_
    have : (1:ℝ) / q₁ * ((2:ℕ):ℝ) = 2 / q₁ := by push_cast; ring
    rw [this]; exact hq₁u
  refine ⟨H, ?_, ?_, ?_⟩
  · calc (X:ℝ) ^ c ≤ (X:ℝ) ^ (1 / (2 * (q₁:ℝ))) := Real.rpow_le_rpow_of_exponent_le hXr hc1
      _ ≤ H := R1'
  · refine R2.trans (Real.rpow_le_rpow_of_exponent_le hXr ?_)
    have : (1:ℝ) / q₁ ≤ 1 / 2 := by rw [div_le_div_iff₀ hq₁pos (by norm_num)]; linarith
    linarith
  · have hsub : (Ico K (2 * K) ×ˢ Ico K (2 * K)).filter
          (fun p : ℕ × ℕ => ¬ RunBound b P γ D X H p.1 p.2 (C' * (H : ℝ) ^ (1 - c)))
        ⊆ (Ico K (2 * K) ×ˢ Ico K (2 * K)).filter
          (fun p : ℕ × ℕ => ¬ Good b a η (η / q₂) K p.1 p.2) := by
      intro p hp
      rw [mem_filter] at hp ⊢
      refine ⟨hp.1, fun hg => hp.2 ?_⟩
      rw [mem_product] at hp
      have hrb := hBr η hηη₀ X K hHK hKu F3 p.1 hp.1.1 p.2 hp.1.2 hg
      refine runBound_mono b P γ D X H p.1 p.2 _ _ ?_ hrb
      have e1 : (H : ℝ) ^ (1 - cB) ≤ (H : ℝ) ^ (1 - c) :=
        Real.rpow_le_rpow_of_exponent_le hH1 (by linarith)
      have e0 : (0:ℝ) ≤ (H : ℝ) ^ (1 - cB) := by positivity
      have : ((b ^ η : ℕ) : ℝ) = H := by rw [hH]
      rw [this]
      calc CB * (H:ℝ) ^ (1 - cB) ≤ C' * (H:ℝ) ^ (1 - cB) := by gcongr
        _ ≤ C' * (H:ℝ) ^ (1 - c) := by gcongr
    have hcard := hAd η K hHK F3
    have hc2 : (((Ico K (2 * K) ×ˢ Ico K (2 * K)).filter
          (fun p : ℕ × ℕ => ¬ RunBound b P γ D X H p.1 p.2 (C' * (H : ℝ) ^ (1 - c)))).card : ℝ)
        ≤ (((Ico K (2 * K) ×ˢ Ico K (2 * K)).filter
          (fun p : ℕ × ℕ => ¬ Good b a η (η / q₂) K p.1 p.2)).card : ℝ) := by
      exact_mod_cast card_le_card hsub
    have hc3 : (((Ico K (2 * K) ×ˢ Ico K (2 * K)).filter
          (fun p : ℕ × ℕ => ¬ Good b a η (η / q₂) K p.1 p.2)).card : ℝ)
        ≤ CA * (K : ℝ) ^ 2 * Hr b η ^ (-cA) := by convert hcard
    have hpow : Hr b η ^ (-cA) ≤ (X : ℝ) ^ (-c) := by
      rw [← hHr]
      have h1 := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hX0r (1 / (2 * (q₁:ℝ)))) R1'
        (by linarith : -cA ≤ 0)
      rw [← Real.rpow_mul hX0r.le] at h1
      refine h1.trans (Real.rpow_le_rpow_of_exponent_le hXr ?_)
      have : 1 / (2 * (q₁:ℝ)) * -cA = -(cA / (2 * q₁)) := by ring
      rw [this]; linarith
    have hK2 : (0:ℝ) ≤ (K:ℝ) ^ 2 := by positivity
    calc _ ≤ _ := hc2
      _ ≤ CA * (K : ℝ) ^ 2 * Hr b η ^ (-cA) := hc3
      _ ≤ C' * (K : ℝ) ^ 2 * (X : ℝ) ^ (-c) := by
          have hA0 : (0:ℝ) ≤ Hr b η ^ (-cA) := by unfold Hr; positivity
          have s1 : CA * (K : ℝ) ^ 2 * Hr b η ^ (-cA) ≤ C' * (K : ℝ) ^ 2 * Hr b η ^ (-cA) := by
            have := mul_le_mul_of_nonneg_right hC'A (mul_nonneg hK2 hA0)
            linarith [this]
          have s2 : C' * (K : ℝ) ^ 2 * Hr b η ^ (-cA) ≤ C' * (K : ℝ) ^ 2 * (X : ℝ) ^ (-c) :=
            mul_le_mul_of_nonneg_left hpow (mul_nonneg hC'0 hK2)
          linarith

end PL

open PL in
theorem pair_linear (b : ℕ) (hb : 2 ≤ b) (P : Polynomial ℤ) (hd : P.natDegree = 1)
    (hlead : 0 < P.leadingCoeff) (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z)
    (u : ℝ) (hu : 0 < u) : PairEst b P γ u := by
  intro D
  obtain ⟨c, hc, hc1, C, hC, X₀, hmain⟩ := pair_linear_runs b hb P hd hlead γ hγ u hu D
  refine ⟨c * c, by positivity, 2 * C + 1, max X₀ 1, ?_⟩
  intro X hX K hKl hKu a a' haa R hR
  have hX1 : 1 ≤ X := le_trans (le_max_right _ _) hX
  have hXr : (1 : ℝ) ≤ X := by exact_mod_cast hX1
  have hX0 : (0 : ℝ) < X := by linarith
  obtain ⟨H, hHl, hHu, hbad⟩ := hmain X (le_trans (le_max_left _ _) hX) K hKl hKu
  have hH1r : (1 : ℝ) ≤ H := le_trans (Real.one_le_rpow hXr hc.le) hHl
  have hH1 : 1 ≤ H := by exact_mod_cast hH1r
  have hH0 : (0 : ℝ) < H := by linarith
  have hcc : c * c ≤ c := by nlinarith
  set E : ℝ := (X : ℝ) ^ (1 - c * c) with hE
  have hE0 : 0 ≤ E := by positivity
  -- exponent facts
  have hXc : (X : ℝ) ^ (1 - c) ≤ E := Real.rpow_le_rpow_of_exponent_le hXr (by linarith)
  have hHneg : (H : ℝ) ^ (-c) ≤ (X : ℝ) ^ (-(c * c)) := by
    have h := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hX0 c) hHl
      (by linarith : -c ≤ 0)
    rw [← Real.rpow_mul hX0.le] at h
    convert h using 2; ring
  -- bound for a good pair
  have hgoodB : (X : ℝ) / H * (C * (H : ℝ) ^ (1 - c)) + H ≤ (C + 1) * E := by
    have h1 : (X : ℝ) / H * (C * (H : ℝ) ^ (1 - c)) = C * ((X : ℝ) * (H : ℝ) ^ (-c)) := by
      rw [Real.rpow_sub hH0, Real.rpow_one, Real.rpow_neg hH0.le]
      field_simp
    have h2 : (X : ℝ) * (X : ℝ) ^ (-(c * c)) = E := by
      rw [hE, Real.rpow_sub hX0, Real.rpow_one, Real.rpow_neg hX0.le]
      field_simp
    have h3 : C * ((X : ℝ) * (H : ℝ) ^ (-c)) ≤ C * E := by
      rw [← h2]; gcongr
    rw [h1]
    nlinarith [hHu, hXc]
  -- termwise
  set T : ℕ × ℕ → ℝ := fun p => ‖∑ x ∈ Ico (a p.1 p.2) (a' p.1 p.2),
      Spec.e (γ * (Spec.sb b (P.eval ((p.1 * x : ℕ) : ℤ)) : ℝ)
        - γ * (Spec.sb b (P.eval ((p.2 * x : ℕ) : ℤ)) : ℝ) + (R p.1 p.2).eval (x : ℝ))‖ with hT
  have htriv : ∀ p : ℕ × ℕ, T p ≤ X := by
    intro p
    refine (norm_sum_e_le _ _).trans ?_
    rw [Nat.card_Ico]
    have := haa p.1 p.2
    have : a' p.1 p.2 - a p.1 p.2 ≤ X := by omega
    exact_mod_cast this
  set S := Ico K (2 * K) ×ˢ Ico K (2 * K) with hS
  set G := fun p : ℕ × ℕ => RunBound b P γ D X H p.1 p.2 (C * (H : ℝ) ^ (1 - c)) with hG
  have hsum : ∑ k₁ ∈ Ico K (2 * K), ∑ k₂ ∈ Ico K (2 * K),
        ‖∑ x ∈ Ico (a k₁ k₂) (a' k₁ k₂),
          Spec.e (γ * (Spec.sb b (P.eval ((k₁ * x : ℕ) : ℤ)) : ℝ)
            - γ * (Spec.sb b (P.eval ((k₂ * x : ℕ) : ℤ)) : ℝ) + (R k₁ k₂).eval (x : ℝ))‖
      = ∑ p ∈ S, T p := by
    rw [hS, sum_product]
  rw [hsum, ← sum_filter_add_sum_filter_not S G]
  have hcardS : (S.card : ℝ) = (K : ℝ) ^ 2 := by
    rw [hS, card_product, Nat.card_Ico]
    have : 2 * K - K = K := by omega
    rw [this]; push_cast; ring
  have hgoodsum : ∑ p ∈ S.filter G, T p ≤ (K : ℝ) ^ 2 * ((C + 1) * E) := by
    calc ∑ p ∈ S.filter G, T p ≤ ∑ p ∈ S.filter G, (C + 1) * E := by
          refine sum_le_sum (fun p hp => ?_)
          rw [mem_filter] at hp
          have hpB := interval_of_runs b P γ D X H p.1 p.2 _ (by positivity) hH1 hp.2
            (a p.1 p.2) (a' p.1 p.2) (haa p.1 p.2).1 (haa p.1 p.2).2 (R p.1 p.2) (hR p.1 p.2)
          exact hpB.trans hgoodB
      _ = ((S.filter G).card : ℝ) * ((C + 1) * E) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (S.card : ℝ) * ((C + 1) * E) := by
          gcongr
          exact filter_subset _ _
      _ = _ := by rw [hcardS]
  have hbadsum : ∑ p ∈ S.filter (fun p => ¬ G p), T p ≤ C * (K : ℝ) ^ 2 * E := by
    calc ∑ p ∈ S.filter (fun p => ¬ G p), T p ≤ ∑ p ∈ S.filter (fun p => ¬ G p), (X : ℝ) :=
          sum_le_sum (fun p _ => htriv p)
      _ = ((S.filter (fun p => ¬ G p)).card : ℝ) * X := by rw [sum_const, nsmul_eq_mul]
      _ ≤ C * (K : ℝ) ^ 2 * (X : ℝ) ^ (-c) * X := by gcongr
      _ = C * (K : ℝ) ^ 2 * (X : ℝ) ^ (1 - c) := by
          rw [Real.rpow_sub hX0, Real.rpow_one, Real.rpow_neg hX0.le]
          field_simp
      _ ≤ C * (K : ℝ) ^ 2 * E := by gcongr
  have hK2 : (0 : ℝ) ≤ (K : ℝ) ^ 2 := by positivity
  nlinarith [hgoodsum, hbadsum]

end H4
