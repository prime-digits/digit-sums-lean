import Mathlib
import DigitSums.H4.Spec
import DigitSums.H4.Defs
import DigitSums.H4.CauchyTranslate
import DigitSums.H4.IntC_claim_block_deletion
import DigitSums.ErdosTuran
import DigitSums.H4.PLAP

/-!
# PLCube (Q8010b): generic glue for `PairLinear.run_low_digits` (PR "Linear polynomials", pair case)

PLAN (PR line 78, INT §8 with `Y ← H`, `J = ⌊H^{.18}⌋`).
`run_low_digits` bounds `∑_{t<J} ‖∑_{y<H-t} g_t(y) e(Q_t(y))‖` where `g_t` is the twist-free
`t`-differenced low-digit phase and `Q_t(y) = Q(y+t) - Q(y)` (degree `≤ D`). Following the PR
literally, for each `t`:
1. iterate the Cauchy–translate step `K' > D` times in `y` with draws `τ ∈ T i` (`|τ| ≤ J`), law
   `π i` (generic, PROVED in INT: `H4.Int.claim_block_deletion_vdc`), at cost `O(2^{K'} J/H)`;
2. the polynomial twist dies in the `K'`-cube (`H4.Int.claim_block_deletion_poly`, PROVED);
3. average over `t` by the power-mean inequality.
This file proves 1–3 generically (`runs_of_cubes`), and the generic deletion tools used for the
PR's cube estimate in `PairLinear.lean`:
4. `cube_del`, `cube_del_many`: a unimodular factor invariant along its own cube direction (on the
   face where that direction is off) drops out of the cube, off a bad set, at cost `2 #bad / Y`;
5. `high_add`, `high_sub`, `blk_inv`, `bot_inv`: digit-block invariance under small shifts off a
   guard zone (and exactly, for shifts by multiples of `b^{v₀}`);
6. `zone_shift`, `zone_count_ET`: the two-sided guard zone counted by Erdős–Turán
   (`DigitSums.ErdosTuran.erdos_turan_AP`) from a Diophantine test.
Chain in `PairLinear.lean`: `run_low_digits ⇐ cube_core ⇐ (high_delete) cube_core_low ⇐
(low_delete, low_count) retained_core ⇐ (carry automaton) retained_uniform ⇐ (ap_uniform,
shift_density, E_prod, carry_density) retained_split ⇐ (pair_density) schedule_counts`
(the only sorry).
-/

open Finset Polynomial

namespace H4

namespace PL

/-- one shift: Cauchy–translate `K` times and kill the polynomial twist. -/
lemma one_shift_cube (Y S K : ℕ) (hY : 1 ≤ Y) (g : ℤ → ℂ) (hg : ∀ u, ‖g u‖ ≤ 1)
    (Qt : ℝ[X]) (hQ : Qt.degree < K) (T : Fin K → Finset ℤ) (π : Fin K → ℤ → ℝ)
    (h0 : ∀ i τ, 0 ≤ π i τ) (h1 : ∀ i, ∑ τ ∈ T i, π i τ = 1) (hT : ∀ i, ∀ τ ∈ T i, |τ| ≤ S) :
    ‖avg Y (fun u => Spec.e (Qt.eval (u : ℝ)) * g u)‖ ^ (2 ^ K) ≤
      Int.claim_block_deletion_E T π (fun h => ‖avg Y (Int.claim_block_deletion_cube K h g)‖)
        + 2 ^ K * (6 * (S : ℝ) / Y + 4 * ((S : ℝ) / Y) ^ 2) := by
  have hf : ∀ u, ‖(fun u : ℤ => Spec.e (Qt.eval (u : ℝ)) * g u) u‖ ≤ 1 := by
    intro u
    simp only [norm_mul, H4.norm_e, one_mul]
    exact hg u
  have h := Int.claim_block_deletion_vdc Y hY S K T π h0 h1 hT _ hf
  have hc : ∀ h : Fin K → ℤ, Int.claim_block_deletion_cube K h
      (fun u : ℤ => Spec.e (Qt.eval (u : ℝ)) * g u) = Int.claim_block_deletion_cube K h g :=
    fun h => Int.claim_block_deletion_poly K h Qt hQ g
  simp_rw [hc] at h
  exact h

/-- the run sum as `Y` times an average. -/
lemma sum_range_eq_avg (Y : ℕ) (hY : 1 ≤ Y) (f : ℤ → ℂ) :
    ∑ y ∈ range Y, f (y : ℤ) = (Y : ℂ) * avg Y f := by
  unfold avg
  rw [Ico_sum_eq_range, ← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast (by omega : Y ≠ 0)),
    one_mul]

/-- GENERIC GLUE (PROVED): shift-averaged run sums with polynomial twists of degree `< K` are
bounded by the `K`-cube averages of the twist-free functions, uniformly in the twists. -/
theorem runs_of_cubes (J H S K : ℕ) (hJ : 1 ≤ J) (hJH : 2 * J ≤ H) (g : ℕ → ℤ → ℂ)
    (hg : ∀ t u, ‖g t u‖ ≤ 1) (Qt : ℕ → ℝ[X]) (hQ : ∀ t, (Qt t).degree < K)
    (T : ℕ → Fin K → Finset ℤ) (π : ℕ → Fin K → ℤ → ℝ) (h0 : ∀ t i τ, 0 ≤ π t i τ)
    (h1 : ∀ t i, ∑ τ ∈ T t i, π t i τ = 1) (hT : ∀ t i, ∀ τ ∈ T t i, |τ| ≤ S) (B : ℝ)
    (hB : ∑ t ∈ range J, Int.claim_block_deletion_E (T t) (π t)
        (fun h => ‖avg (H - t) (Int.claim_block_deletion_cube K h (g t))‖) ≤ J * B) :
    ∑ t ∈ range J, ‖∑ y ∈ range (H - t), Spec.e ((Qt t).eval (y : ℝ)) * g t y‖ ≤
      H * J * (B + 2 ^ K * (12 * (S : ℝ) / H + 16 * ((S : ℝ) / H) ^ 2)) ^ (((2 ^ K : ℕ) : ℝ)⁻¹) := by
  set err : ℝ := 2 ^ K * (12 * (S : ℝ) / H + 16 * ((S : ℝ) / H) ^ 2) with herr
  have hH : 2 ≤ H := by omega
  have hHr : (0 : ℝ) < H := by exact_mod_cast (by omega : 0 < H)
  have hJr : (0 : ℝ) < J := by exact_mod_cast hJ
  set f : ℕ → ℤ → ℂ := fun t u => Spec.e ((Qt t).eval (u : ℝ)) * g t u with hf
  set a : ℕ → ℝ := fun t => ‖avg (H - t) (f t)‖ with ha
  have ha0 : ∀ t, 0 ≤ a t := fun t => norm_nonneg _
  -- each run sum
  have hrun : ∀ t ∈ range J, ‖∑ y ∈ range (H - t), Spec.e ((Qt t).eval (y : ℝ)) * g t y‖
      ≤ H * a t := by
    intro t ht
    rw [mem_range] at ht
    have hY : 1 ≤ H - t := by omega
    have e := sum_range_eq_avg (H - t) hY (f t)
    have e2 : ∑ y ∈ range (H - t), Spec.e ((Qt t).eval (y : ℝ)) * g t y
        = ∑ y ∈ range (H - t), f t (y : ℤ) := by
      refine sum_congr rfl (fun y _ => ?_)
      simp only [hf, Int.cast_natCast]
    rw [e2, e, norm_mul, Complex.norm_natCast]
    have : ((H - t : ℕ) : ℝ) ≤ H := by exact_mod_cast Nat.sub_le H t
    exact mul_le_mul_of_nonneg_right this (ha0 t)
  -- each power
  have hpow : ∀ t ∈ range J, a t ^ (2 ^ K) ≤ Int.claim_block_deletion_E (T t) (π t)
        (fun h => ‖avg (H - t) (Int.claim_block_deletion_cube K h (g t))‖) + err := by
    intro t ht
    rw [mem_range] at ht
    have hY : 1 ≤ H - t := by omega
    have h := one_shift_cube (H - t) S K hY (g t) (hg t) (Qt t) (hQ t) (T t) (π t) (h0 t) (h1 t)
      (hT t)
    refine h.trans (add_le_add le_rfl ?_)
    rw [herr]
    have hY2 : (H : ℝ) ≤ 2 * ((H - t : ℕ) : ℝ) := by
      have : H ≤ 2 * (H - t) := by omega
      exact_mod_cast this
    have hYr : (0 : ℝ) < ((H - t : ℕ) : ℝ) := by exact_mod_cast hY
    have hS0 : (0 : ℝ) ≤ S := Nat.cast_nonneg _
    have hq : (S : ℝ) / ((H - t : ℕ) : ℝ) ≤ 2 * ((S : ℝ) / H) := by
      rw [div_le_iff₀ hYr]
      rw [show 2 * ((S : ℝ) / H) * ((H - t : ℕ) : ℝ) = (S : ℝ) * (2 * ((H - t : ℕ) : ℝ)) / H by ring]
      rw [le_div_iff₀ hHr]
      exact mul_le_mul_of_nonneg_left hY2 hS0
    have hq0 : 0 ≤ (S : ℝ) / ((H - t : ℕ) : ℝ) := by positivity
    have e6 : 6 * (S : ℝ) / ((H - t : ℕ) : ℝ) = 6 * ((S : ℝ) / ((H - t : ℕ) : ℝ)) := by ring
    have e12 : 12 * (S : ℝ) / H = 6 * (2 * ((S : ℝ) / H)) := by ring
    have hsq : ((S : ℝ) / ((H - t : ℕ) : ℝ)) ^ 2 ≤ (2 * ((S : ℝ) / H)) ^ 2 :=
      pow_le_pow_left₀ hq0 hq 2
    have h2K : (0 : ℝ) ≤ 2 ^ K := by positivity
    refine mul_le_mul_of_nonneg_left ?_ h2K
    rw [e6, e12]
    nlinarith
  -- power mean
  set p : ℕ := 2 ^ K with hp
  have hp1 : 1 ≤ p := Nat.one_le_two_pow
  have hpm := Real.pow_arith_mean_le_arith_mean_pow (range J) (fun _ => (J : ℝ)⁻¹) a
    (fun _ _ => by positivity) (by rw [sum_const, card_range, nsmul_eq_mul]; field_simp)
    (fun t _ => ha0 t) p
  have hmean : ∑ t ∈ range J, (J : ℝ)⁻¹ * a t ^ p ≤ B + err := by
    rw [← mul_sum]
    have hs : ∑ t ∈ range J, a t ^ p ≤ ∑ t ∈ range J, (Int.claim_block_deletion_E (T t) (π t)
        (fun h => ‖avg (H - t) (Int.claim_block_deletion_cube K h (g t))‖) + err) :=
      sum_le_sum hpow
    rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul] at hs
    have : ∑ t ∈ range J, a t ^ p ≤ J * B + J * err := by linarith
    calc (J : ℝ)⁻¹ * ∑ t ∈ range J, a t ^ p ≤ (J : ℝ)⁻¹ * (J * B + J * err) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = B + err := by field_simp
  have hm0 : 0 ≤ ∑ t ∈ range J, (J : ℝ)⁻¹ * a t :=
    sum_nonneg (fun t _ => mul_nonneg (by positivity) (ha0 t))
  have hBe : 0 ≤ B + err := by
    have : 0 ≤ ∑ t ∈ range J, (J : ℝ)⁻¹ * a t ^ p :=
      sum_nonneg (fun t _ => mul_nonneg (by positivity) (pow_nonneg (ha0 t) p))
    linarith
  have hroot : ∑ t ∈ range J, (J : ℝ)⁻¹ * a t ≤ (B + err) ^ ((p : ℝ)⁻¹) := by
    have h1 : ((∑ t ∈ range J, (J : ℝ)⁻¹ * a t) ^ p) ^ ((p : ℝ)⁻¹) ≤ (B + err) ^ ((p : ℝ)⁻¹) :=
      Real.rpow_le_rpow (pow_nonneg hm0 p) (hpm.trans hmean) (by positivity)
    rwa [Real.pow_rpow_inv_natCast hm0 (by omega)] at h1
  have hsa : ∑ t ∈ range J, a t = J * ∑ t ∈ range J, (J : ℝ)⁻¹ * a t := by
    rw [← mul_sum, ← mul_assoc, mul_inv_cancel₀ hJr.ne', one_mul]
  calc ∑ t ∈ range J, ‖∑ y ∈ range (H - t), Spec.e ((Qt t).eval (y : ℝ)) * g t y‖
      ≤ ∑ t ∈ range J, H * a t := sum_le_sum hrun
    _ = H * (J * ∑ t ∈ range J, (J : ℝ)⁻¹ * a t) := by rw [← mul_sum, hsa]
    _ ≤ H * (J * (B + err) ^ ((p : ℝ)⁻¹)) := by gcongr
    _ = _ := by rw [hp]; ring

/-- the cube of a product of two factors is the product of the cubes. -/
lemma cube_mul2 (K : ℕ) (h : Fin K → ℤ) (gl gh : ℤ → ℂ) (u : ℤ) :
    Int.claim_block_deletion_cube K h (fun z => gl z * gh z) u =
      Int.claim_block_deletion_cube K h gl u * Int.claim_block_deletion_cube K h gh u := by
  simp_rw [Int.claim_block_deletion_cube_closed, Int.claim_block_deletion_cq_mul]
  exact Finset.prod_mul_distrib

/-- GENERIC DELETION (PROVED): if the factor `gh` is invariant in the direction `h 0` at every
vertex of the face `S 0 = false` for all `u` off a bad set, it drops out of the cube average at
cost `2 #bad / Y`. -/
theorem cube_del (K : ℕ) (h : Fin (K + 1) → ℤ) (gl gh : ℤ → ℂ) (hgl : ∀ u, ‖gl u‖ = 1)
    (hgh : ∀ u, ‖gh u‖ = 1) (Y : ℕ) (hY : 1 ≤ Y) (Bad : ℤ → Prop) [DecidablePred Bad]
    (hinv : ∀ u, ¬ Bad u → ∀ S : Fin (K + 1) → Bool, S 0 = false →
      gh (u + (∑ i, if S i then h i else 0) + h 0) = gh (u + ∑ i, if S i then h i else 0)) :
    ‖avg Y (Int.claim_block_deletion_cube (K + 1) h (fun u => gl u * gh u))‖ ≤
      ‖avg Y (Int.claim_block_deletion_cube (K + 1) h gl)‖
        + 2 * (((Ico (0 : ℤ) Y).filter Bad).card : ℝ) / Y := by
  set F := Int.claim_block_deletion_cube (K + 1) h (fun u => gl u * gh u) with hF
  set G := Int.claim_block_deletion_cube (K + 1) h gl with hG
  have hYr : (0 : ℝ) < Y := by exact_mod_cast hY
  have hgood : ∀ u, ¬ Bad u → F u = G u := by
    intro u hu
    rw [hF, cube_mul2, Int.claim_block_deletion_cube_cancel (K + 1) h gh hgh 0 u (hinv u hu),
      mul_one]
  have hFn : ∀ u, ‖F u‖ ≤ 1 := fun u =>
    Int.claim_block_deletion_cube_norm (K + 1) h _ (fun z => by
      rw [norm_mul, hgl, hgh, one_mul]) u
  have hGn : ∀ u, ‖G u‖ ≤ 1 := fun u =>
    Int.claim_block_deletion_cube_norm (K + 1) h _ (fun z => (hgl z).le) u
  have hdiff : avg Y F = avg Y G + ((Y : ℂ))⁻¹ * ∑ u ∈ (Ico (0 : ℤ) Y).filter Bad, (F u - G u) := by
    unfold avg
    rw [← mul_add]
    congr 1
    rw [Finset.sum_filter]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    by_cases hb : Bad u
    · simp [hb]
    · simp [hb, hgood u hb]
  rw [hdiff]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  have hs : ‖∑ u ∈ (Ico (0 : ℤ) Y).filter Bad, (F u - G u)‖
      ≤ 2 * (((Ico (0 : ℤ) Y).filter Bad).card : ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ u ∈ (Ico (0 : ℤ) Y).filter Bad, ‖F u - G u‖
        ≤ ∑ u ∈ (Ico (0 : ℤ) Y).filter Bad, (2 : ℝ) := by
          refine sum_le_sum (fun u _ => ?_)
          refine (norm_sub_le _ _).trans ?_
          linarith [hFn u, hGn u]
      _ = _ := by rw [sum_const, nsmul_eq_mul]; ring
  calc (Y : ℝ)⁻¹ * ‖∑ u ∈ (Ico (0 : ℤ) Y).filter Bad, (F u - G u)‖
      ≤ (Y : ℝ)⁻¹ * (2 * (((Ico (0 : ℤ) Y).filter Bad).card : ℝ)) :=
        mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by field_simp

/-- shifting the low digits: off the zone `[0, W) ∪ [B - W, B)` (mod `B = b^e`), adding `δ < W`
changes neither `r / B` nor `(r + m) / B` and stays below `V` (`B ∣ V`). -/
lemma high_add (B V r m δ W : ℕ) (hB : 0 < B) (hBV : B ∣ V) (hr : r < V) (hδ : δ < W)
    (g2 : r % B + W < B) (g4 : (r + m) % B + W < B) :
    r + δ < V ∧ (r + δ) / B = r / B ∧ (r + δ + m) / B = (r + m) / B := by
  obtain ⟨Q, rfl⟩ := hBV
  have e1 := Nat.div_add_mod r B
  have e2 := Nat.div_add_mod (r + m) B
  have hq : r / B < Q := by
    rw [Nat.div_lt_iff_lt_mul hB]; rw [mul_comm] at hr; exact hr
  refine ⟨?_, ?_, ?_⟩
  · have : (r / B + 1) * B ≤ B * Q := by rw [mul_comm B Q]; exact Nat.mul_le_mul_right _ hq
    nlinarith
  · refine Nat.div_eq_of_lt_le ?_ ?_
    · linarith [mul_comm B (r / B), Nat.zero_le (r % B), Nat.zero_le δ]
    · rw [Nat.succ_mul]; linarith [mul_comm B (r / B)]
  · refine Nat.div_eq_of_lt_le ?_ ?_
    · linarith [mul_comm B ((r + m) / B), Nat.zero_le ((r + m) % B), Nat.zero_le δ]
    · rw [Nat.succ_mul]; linarith [mul_comm B ((r + m) / B)]

/-- the subtracting counterpart of `high_add`. -/
lemma high_sub (B r m δ W : ℕ) (hB : 0 < B) (hδ : δ < W)
    (g1 : W ≤ r % B) (g3 : W ≤ (r + m) % B) :
    δ ≤ r ∧ (r - δ) / B = r / B ∧ (r - δ + m) / B = (r + m) / B := by
  have e1 := Nat.div_add_mod r B
  have e2 := Nat.div_add_mod (r + m) B
  have m1 := Nat.mod_lt r hB
  have m2 := Nat.mod_lt (r + m) hB
  have hδr : δ ≤ r := by have := Nat.mod_le r B; omega
  refine ⟨hδr, ?_, ?_⟩
  · refine Nat.div_eq_of_lt_le ?_ ?_
    · have : B * (r / B) ≤ r - δ := by omega
      linarith [mul_comm B (r / B)]
    · rw [Nat.succ_mul]
      have : r - δ < B * (r / B) + B := by omega
      linarith [mul_comm B (r / B)]
  · have h' : r - δ + m = r + m - δ := by omega
    rw [h']
    refine Nat.div_eq_of_lt_le ?_ ?_
    · have : B * ((r + m) / B) ≤ r + m - δ := by omega
      linarith [mul_comm B ((r + m) / B)]
    · rw [Nat.succ_mul]
      have : r + m - δ < B * ((r + m) / B) + B := by omega
      linarith [mul_comm B ((r + m) / B)]

/-- the zone `x mod B ∈ [0, W) ∪ [B - W, B)` as a single upper guard of width `2W`. -/
lemma zone_shift (x B W : ℕ) (hB : 0 < B) (hW : 2 * W ≤ B)
    (hz : x % B < W ∨ B ≤ x % B + W) : B ≤ (x + (B - W)) % B + 2 * W := by
  have e1 := Nat.div_add_mod x B
  have m1 := Nat.mod_lt x hB
  have hx : x + (B - W) = (x % B + (B - W)) + B * (x / B) := by omega
  rw [hx, Nat.add_mul_mod_self_left]
  rcases hz with hz | hz
  · rw [Nat.mod_eq_of_lt (by omega)]; omega
  · have : x % B + (B - W) = (x % B - W) + B := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega

/-- GENERIC MULTI-FACTOR DELETION (PROVED): factors `φ p` (`p ∈ Pset`), each invariant along
its own direction `h (σ p)` on the face `S (σ p) = false` off a bad set, drop out of the cube. -/
theorem cube_del_many {ι : Type*} (K : ℕ) (h : Fin K → ℤ) (ψ : ℤ → ℂ) (Pset : Finset ι)
    (φ : ι → ℤ → ℂ) (σ : ι → Fin K) (hφ : ∀ p z, ‖φ p z‖ = 1) (hψ : ∀ z, ‖ψ z‖ = 1)
    (Y : ℕ) (hY : 1 ≤ Y) (Bad : ℤ → Prop) [DecidablePred Bad]
    (hinv : ∀ u, ¬ Bad u → ∀ p ∈ Pset, ∀ S : Fin K → Bool, S (σ p) = false →
      φ p (u + (∑ i, if S i then h i else 0) + h (σ p)) = φ p (u + ∑ i, if S i then h i else 0)) :
    ‖avg Y (Int.claim_block_deletion_cube K h (fun u => ψ u * ∏ p ∈ Pset, φ p u))‖ ≤
      ‖avg Y (Int.claim_block_deletion_cube K h ψ)‖
        + 2 * (((Ico (0 : ℤ) Y).filter Bad).card : ℝ) / Y := by
  set F := Int.claim_block_deletion_cube K h (fun u => ψ u * ∏ p ∈ Pset, φ p u) with hF
  set G := Int.claim_block_deletion_cube K h ψ with hG
  have hYr : (0 : ℝ) < Y := by exact_mod_cast hY
  have hgood : ∀ u, ¬ Bad u → F u = G u := by
    intro u hu
    rw [hF, cube_mul2, Int.claim_block_deletion_cube_prod]
    rw [Finset.prod_eq_one (fun p hp =>
      Int.claim_block_deletion_cube_cancel K h (φ p) (hφ p) (σ p) u (hinv u hu p hp)), mul_one]
  have hFn : ∀ u, ‖F u‖ ≤ 1 := fun u =>
    Int.claim_block_deletion_cube_norm K h _ (fun z => by
      rw [norm_mul, hψ, one_mul, norm_prod]
      exact le_of_eq (Finset.prod_eq_one (fun p _ => hφ p z))) u
  have hGn : ∀ u, ‖G u‖ ≤ 1 := fun u =>
    Int.claim_block_deletion_cube_norm K h _ (fun z => (hψ z).le) u
  have hdiff : avg Y F = avg Y G + ((Y : ℂ))⁻¹ * ∑ u ∈ (Ico (0 : ℤ) Y).filter Bad, (F u - G u) := by
    unfold avg
    rw [← mul_add]
    congr 1
    rw [Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    by_cases hb : Bad u
    · simp [hb]
    · simp [hb, hgood u hb]
  rw [hdiff]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  have hs : ‖∑ u ∈ (Ico (0 : ℤ) Y).filter Bad, (F u - G u)‖
      ≤ 2 * (((Ico (0 : ℤ) Y).filter Bad).card : ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ u ∈ (Ico (0 : ℤ) Y).filter Bad, ‖F u - G u‖
        ≤ ∑ u ∈ (Ico (0 : ℤ) Y).filter Bad, (2 : ℝ) := by
          refine sum_le_sum (fun u _ => ?_)
          refine (norm_sub_le _ _).trans ?_
          linarith [hFn u, hGn u]
      _ = _ := by rw [sum_const, nsmul_eq_mul]; ring
  calc (Y : ℝ)⁻¹ * ‖∑ u ∈ (Ico (0 : ℤ) Y).filter Bad, (F u - G u)‖
      ≤ (Y : ℝ)⁻¹ * (2 * (((Ico (0 : ℤ) Y).filter Bad).card : ℝ)) :=
        mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by field_simp

/-- block invariance: if `x' ≡ x + D (mod B_v)` with `|D| < W` and `x mod B_p` is off the zone
`[0, W) ∪ [B_p - W, B_p)` (`B_p ∣ B_v`), the block `(x mod B_v) / B_p` is unchanged. -/
lemma blk_inv (Bp Bv x x' : ℕ) (D : ℤ) (W : ℕ) (hBp : 0 < Bp) (hBv : 0 < Bv) (hdvd : Bp ∣ Bv)
    (hcong : (Bv : ℤ) ∣ (x' : ℤ) - x - D) (hD : |D| < W)
    (g1 : W ≤ x % Bp) (g2 : x % Bp + W < Bp) :
    x' % Bv / Bp = x % Bv / Bp := by
  obtain ⟨k, hk⟩ := hcong
  set r := x % Bv with hr
  have hρ : r % Bp = x % Bp := Nat.mod_mod_of_dvd x hdvd
  have e1 := Nat.div_add_mod r Bp
  have e2 := Nat.div_add_mod x Bv
  have hrBv : r < Bv := Nat.mod_lt _ hBv
  obtain ⟨Q, hQ⟩ := hdvd
  have hq : (r / Bp + 1) * Bp ≤ Bv := by
    have : r / Bp < Q := by
      rw [Nat.div_lt_iff_lt_mul hBp]; rw [hQ, mul_comm] at hrBv; exact hrBv
    rw [hQ, mul_comm Bp Q]; exact Nat.mul_le_mul_right _ this
  have hDabs := abs_lt.mp hD
  set qn := r / Bp with hqn
  set ρn := r % Bp with hρn
  have e1z : (Bp : ℤ) * qn + ρn = r := by exact_mod_cast e1
  have hqz : ((qn : ℤ) + 1) * Bp ≤ Bv := by exact_mod_cast hq
  have g1z : (W : ℤ) ≤ ρn := by rw [hρ]; exact_mod_cast g1
  have g2z : (ρn : ℤ) + W < Bp := by rw [hρ]; exact_mod_cast g2
  have hlo : (0 : ℤ) ≤ (r : ℤ) + D := by
    have : (0 : ℤ) ≤ (Bp : ℤ) * qn := by positivity
    linarith
  have hhi : (r : ℤ) + D < Bv := by nlinarith
  have hx'mod : ((x' % Bv : ℕ) : ℤ) = (r : ℤ) + D := by
    rw [Int.natCast_mod]
    have e2' : (x : ℤ) = (Bv : ℤ) * ((x / Bv : ℕ) : ℤ) + (r : ℤ) := by exact_mod_cast e2.symm
    have : (x' : ℤ) = ((r : ℤ) + D) + (Bv : ℤ) * (k + (x / Bv : ℕ)) := by
      linear_combination hk + e2'
    rw [this, Int.add_mul_emod_self_left, Int.emod_eq_of_lt hlo hhi]
  refine Nat.div_eq_of_lt_le ?_ ?_
  · have : ((qn * Bp : ℕ) : ℤ) ≤ ((x' % Bv : ℕ) : ℤ) := by
      rw [hx'mod]; push_cast; nlinarith
    exact_mod_cast this
  · have : ((x' % Bv : ℕ) : ℤ) < (((qn + 1) * Bp : ℕ) : ℤ) := by
      rw [hx'mod]; push_cast; nlinarith
    exact_mod_cast this

/-- bottom block: a shift by a multiple of `B` leaves `x mod B` unchanged. -/
lemma bot_inv (B x x' : ℕ) (hcong : (B : ℤ) ∣ (x' : ℤ) - x) : x' % B = x % B :=
  (Nat.modEq_iff_dvd.mpr hcong).symm

/-- the two-sided zone count by Erdős–Turán for the progression `(αv + A)/B`, given the
Diophantine test `‖h α / B‖ ≥ δ` for `1 ≤ h ≤ Hn`. -/
lemma zone_count_ET (α A B W N Hn : ℕ) (δ : ℝ) (hB : 0 < B) (hW : 2 * W ≤ B) (hδ : 0 < δ)
    (htest : ∀ h : ℕ, 1 ≤ h → h ≤ Hn → δ ≤ dist1 ((h : ℝ) * α / B)) :
    (((range N).filter (fun v => (α * v + A) % B < W ∨ B ≤ (α * v + A) % B + W)).card : ℝ)
      ≤ N * (2 * W / B) + 8 * N / (Hn + 1) + Hn / δ := by
  have hBr : (0 : ℝ) < B := by exact_mod_cast hB
  have hsub : (range N).filter (fun v => (α * v + A) % B < W ∨ B ≤ (α * v + A) % B + W)
      ⊆ (range N).filter (fun v => (α * v + A + W) % B < 2 * W) := by
    intro v hv
    rw [mem_filter] at hv ⊢
    refine ⟨hv.1, ?_⟩
    set x := α * v + A
    have e1 := Nat.div_add_mod x B
    have m1 := Nat.mod_lt x hB
    have hx : x + W = (x % B + W) + B * (x / B) := by omega
    rw [hx, Nat.add_mul_mod_self_left]
    rcases hv.2 with hz | hz
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
    · have : x % B + W = (x % B + W - B) + B := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
  have h1 := card_le_card hsub
  set ξ : ℝ := (α : ℝ) / B with hξ
  set β : ℝ := ((A + W : ℕ) : ℝ) / B with hβ
  set ℓ : ℝ := 2 * W / B with hℓ
  have hℓ0 : 0 ≤ ℓ := by positivity
  have hℓ1 : ℓ ≤ 1 := by
    rw [hℓ, div_le_one hBr]; exact_mod_cast hW
  have hcount : ((range N).filter (fun v => (α * v + A + W) % B < 2 * W)).card
      = DigitSums.ErdosTuran.rcount (fun t : Fin N => (t : ℝ) * ξ + β) 0 ℓ := by
    unfold DigitSums.ErdosTuran.rcount
    rw [Finset.card_filter, Finset.card_filter, Finset.sum_range
      (fun v => if (α * v + A + W) % B < 2 * W then 1 else 0)]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    have hx : (t : ℝ) * ξ + β - 0 = (((α * t + A + W : ℕ) : ℝ)) / B := by
      rw [hξ, hβ]; push_cast; field_simp; ring
    have hiff : ((α * t + A + W) % B < 2 * W) ↔ Int.fract ((t : ℝ) * ξ + β - 0) < ℓ := by
      rw [hx, Int.fract_div_natCast_eq_div_natCast_mod, hℓ, div_lt_div_iff_of_pos_right hBr]
      constructor
      · intro h; exact_mod_cast h
      · intro h
        have : (((α * t + A + W) % B : ℕ) : ℝ) < ((2 * W : ℕ) : ℝ) := by push_cast; exact h
        exact_mod_cast this
    exact if_congr hiff rfl rfl
  have hξt : ∀ h ∈ Icc 1 Hn, (h : ℝ) * ξ - round ((h : ℝ) * ξ) ≠ 0 := by
    intro h hh
    rw [mem_Icc] at hh
    have := htest h hh.1 hh.2
    intro h0
    unfold dist1 at this
    have e : (h : ℝ) * α / B = h * ξ := by rw [hξ, mul_div_assoc]
    rw [e, h0, abs_zero] at this
    linarith
  have hET := DigitSums.ErdosTuran.erdos_turan_AP N ξ β 0 ℓ hℓ0 hℓ1 Hn hξt
  have hsum : ∑ h ∈ Icc 1 Hn, 1 / ((h : ℝ) * |(h : ℝ) * ξ - round ((h : ℝ) * ξ)|) ≤ Hn / δ := by
    calc _ ≤ ∑ _h ∈ Icc 1 Hn, 1 / δ := by
          refine sum_le_sum (fun h hh => ?_)
          rw [mem_Icc] at hh
          have hd := htest h hh.1 hh.2
          unfold dist1 at hd
          have e : (h : ℝ) * α / B = h * ξ := by rw [hξ, mul_div_assoc]
          rw [e] at hd
          have hh1 : (1 : ℝ) ≤ h := by exact_mod_cast hh.1
          have hpos : 0 < (h : ℝ) * |(h : ℝ) * ξ - round ((h : ℝ) * ξ)| := by
            have : 0 < |(h : ℝ) * ξ - round ((h : ℝ) * ξ)| := by linarith
            positivity
          rw [div_le_div_iff₀ hpos hδ, one_mul, one_mul]
          nlinarith
      _ = Hn / δ := by rw [sum_const, Nat.card_Icc, nsmul_eq_mul]; simp [div_eq_mul_inv]
  have h2 : ((((range N).filter (fun v => (α * v + A + W) % B < 2 * W)).card : ℕ) : ℝ)
      ≤ N * ℓ + 8 * N / (Hn + 1) + Hn / δ := by
    rw [hcount]
    have := (abs_le.mp hET).2
    linarith
  calc (((range N).filter (fun v => (α * v + A) % B < W ∨ B ≤ (α * v + A) % B + W)).card : ℝ)
      ≤ (((range N).filter (fun v => (α * v + A + W) % B < 2 * W)).card : ℝ) := by
        exact_mod_cast h1
    _ ≤ _ := h2

/-- CARRY-ARRAY REDUCTION (PROVED, from `Int.claim_block_deletion_carry`): a density bound for the
integer directions `⌊L α⌋` turns the shift-averaged uniform-base cube means into the carry-array
sums of the terminal cubes. -/
theorem carry_density (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (Lx K Kd J : ℕ) [NeZero (b ^ Lx)]
    (T : ℕ → Fin Kd → Finset ℤ) (π : ℕ → Fin Kd → ℤ → ℝ) (h0 : ∀ t i τ, 0 ≤ π t i τ)
    (α : ℕ → (Fin Kd → ℤ) → (Fin K → ℝ)) (Dn : ℝ)
    (hD : ∀ n : Fin K → ZMod (b ^ Lx), ∑ t ∈ range J, Int.claim_block_deletion_E (T t) (π t)
        (fun h => if Int.claim_block_deletion_nvec b Lx K (α t h) = n then 1 else 0)
        ≤ Dn * ((b ^ Lx : ℕ) : ℝ)⁻¹ ^ K) :
    ∑ t ∈ range J, Int.claim_block_deletion_E (T t) (π t)
        (fun h => ‖Int.claim_block_deletion_Phi b γ Lx K (α t h)‖)
      ≤ Dn * ∑ κ : (Fin K → Bool) → Fin (K + 1),
          Int.cubeCarry b hb γ Lx K (fun ω => (κ ω : ℕ)) := by
  set base := fun n (κ : (Fin K → Bool) → Fin (K + 1)) =>
    Int.claim_block_deletion_base b hb γ Lx K n (fun ω => (κ ω : ℕ)) with hbase
  have hb0 : ∀ n κ, 0 ≤ base n κ := fun n κ => by
    simp only [hbase, Int.claim_block_deletion_base]; positivity
  have hstep : ∀ t, Int.claim_block_deletion_E (T t) (π t)
        (fun h => ‖Int.claim_block_deletion_Phi b γ Lx K (α t h)‖)
      ≤ ∑ κ : (Fin K → Bool) → Fin (K + 1), ∑ n : Fin K → ZMod (b ^ Lx),
          Int.claim_block_deletion_E (T t) (π t)
            (fun h => if Int.claim_block_deletion_nvec b Lx K (α t h) = n then 1 else 0)
          * base n κ := by
    intro t
    have h1 := Int.claim_block_deletion_E_mono (T t) (π t) (h0 t)
      (fun h => ‖Int.claim_block_deletion_Phi b γ Lx K (α t h)‖)
      (fun h => ∑ κ : (Fin K → Bool) → Fin (K + 1),
        Int.claim_block_deletion_base b hb γ Lx K (Int.claim_block_deletion_nvec b Lx K (α t h))
          (fun ω => (κ ω : ℕ)))
      (fun τ _ τ' _ => Int.claim_block_deletion_carry b hb γ Lx K (α t (τ - τ')))
    refine h1.trans (le_of_eq ?_)
    have hrw : (fun h => ∑ κ : (Fin K → Bool) → Fin (K + 1),
        Int.claim_block_deletion_base b hb γ Lx K (Int.claim_block_deletion_nvec b Lx K (α t h))
          (fun ω => (κ ω : ℕ))) =
        fun h => ∑ κ : (Fin K → Bool) → Fin (K + 1), ∑ n : Fin K → ZMod (b ^ Lx),
          (if Int.claim_block_deletion_nvec b Lx K (α t h) = n then 1 else 0) * base n κ := by
      funext h
      refine Finset.sum_congr rfl fun κ _ => ?_
      simp [hbase]
    rw [hrw, Int.claim_block_deletion_E_sum]
    refine Finset.sum_congr rfl fun κ _ => ?_
    rw [Int.claim_block_deletion_E_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Int.claim_block_deletion_E_smul]
  refine (sum_le_sum (fun t _ => hstep t)).trans ?_
  rw [Finset.sum_comm]
  rw [Finset.mul_sum]
  refine sum_le_sum (fun κ _ => ?_)
  rw [Finset.sum_comm, Int.claim_block_deletion_cubeCarry_eq, Finset.mul_sum, Finset.mul_sum]
  refine sum_le_sum (fun n _ => ?_)
  rw [← Finset.sum_mul]
  calc (∑ t ∈ range J, Int.claim_block_deletion_E (T t) (π t)
        (fun h => if Int.claim_block_deletion_nvec b Lx K (α t h) = n then 1 else 0)) * base n κ
      ≤ (Dn * ((b ^ Lx : ℕ) : ℝ)⁻¹ ^ K) * base n κ := mul_le_mul_of_nonneg_right (hD n) (hb0 n κ)
    _ = _ := by simp only [hbase]; ring

/-- SUB-LEMMA (PROVED in PLAP.lean, generic) `ap_uniform` (INT §8 ¶3 "Replace the scaled base modulo one by uniform
at cost `O(2^{K'} L L^{-12})` by discrepancy and the number of jumps"): the `K`-cube of the retained
block `gU` (`L = b^{Lx}`) is piecewise constant with at most `2^K L` jumps, so its average along an
arithmetic progression `θ₀ + u ξ` (`u < Y`) differs from the uniform-base grid model `Phi` by
`O_K(L · D)`, where `D ≤ 8/(N+1) + N/(δY) + 1/L²` bounds the arc discrepancies of the progression
(Erdős–Turán, `DigitSums.ErdosTuran.erdos_turan_AP`, from `‖m ξ‖ ≥ δ`, `1 ≤ m ≤ N`) and of the grid. -/
theorem ap_uniform (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (K : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Lx : ℕ) (α : Fin K → ℝ) (θ₀ ξ δ : ℝ) (N Y : ℕ), 1 ≤ Y → 0 < δ →
      (∀ m : ℕ, 1 ≤ m → m ≤ N → δ ≤ dist1 ((m : ℝ) * ξ)) →
      ‖((Y : ℂ))⁻¹ * ∑ u ∈ range Y, Int.claim_block_deletion_cube K α
          (Int.claim_block_deletion_gU b γ Lx) (θ₀ + u * ξ)
        - Int.claim_block_deletion_Phi b γ Lx K α‖
        ≤ C * (b : ℝ) ^ Lx * (1 / ((N : ℝ) + 1) + N / (δ * Y) + 1 / ((b : ℝ) ^ Lx) ^ 2) :=
  ap_uniform_proof b hb γ K

/-- the expectation of a product of one-coordinate functions of the direction vector factors. -/
theorem E_prod {K : ℕ} (T : Fin K → Finset ℤ) (π : Fin K → ℤ → ℝ) (f : Fin K → ℤ → ℝ) :
    Int.claim_block_deletion_E T π (fun h => ∏ i, f i (h i)) =
      ∏ i, ∑ a ∈ T i, ∑ a' ∈ T i, π i a * π i a' * f i (a - a') := by
  unfold Int.claim_block_deletion_E
  have h1 : ∀ t t' : Fin K → ℤ, (∏ i, (π i (t i) * π i (t' i))) * ∏ i, f i ((t - t') i)
      = ∏ i, (π i (t i) * π i (t' i) * f i (t i - t' i)) := by
    intro t t'
    rw [← Finset.prod_mul_distrib]
    rfl
  simp_rw [h1]
  have h2 : ∀ t : Fin K → ℤ, ∑ t' ∈ Fintype.piFinset T, ∏ i, (π i (t i) * π i (t' i) * f i (t i - t' i))
      = ∏ i, ∑ a' ∈ T i, π i (t i) * π i a' * f i (t i - a') := by
    intro t
    rw [Finset.prod_univ_sum]
  simp_rw [h2]
  rw [Finset.prod_univ_sum]

end PL

end H4
