import Mathlib
import DigitSums.H1.Defs
import DigitSums.H1.IntervalFourier
import DigitSums.H1.IntervalConvex
import DigitSums.H1.TernaryDefs

/-!
# `thm:quarter`, steps (a), (b), (e): reduction of `Spec.ternary` to `coreStatement`

For any cutoff `ψ` with `ψ = 1` on `(1, 4]`, `coreStatement ψ → Spec.ternaryStatement`.

Proof. Put `w = xy`, `W = AB`, `M = ⌊8W⌋ + 1`. The `x`-dependent condition `y ∼ B` is the
interval `x(⌊B⌋+1) ≤ w ≤ x⌊2B⌋`, and the `q,z`-dependent condition `zw ∈ I_q` is an interval
in `w`. Both indicators are expanded by `interval_convex_fourier` modulo `M`, with coefficients
bounded by `cstar M k` uniformly in the interval. The `x`-dependent coefficient is absorbed
into `v_x`; both modulations combine to `e(θw)`, `θ = (k₁+k₂)/M`. The cost is
`(Σ_k cstar M k)² ≤ (2 + log M)² ≪ N^{c/4}`, and `|u_z| ≤ Bd(c/4) N^{c/4}`.

This replaces the paper's rounding of the `x`-dependent interval and its second-moment
estimate (step (a)) by a second finite Fourier separation: the `x`-dependent coefficients are
absorbed into the arbitrary coefficients `v_x`.

Rigor: [Formal] (Lean, fully proved).
-/

open Finset
open scoped BigOperators
noncomputable section
namespace DigitSums.H1

namespace TernaryReductionAux

lemma e_add (x y : ℝ) : Spec.e (x + y) = Spec.e x * Spec.e y := IntervalFourier_aux_e_add x y

/-- Reindexing `y ↦ w = xy`. -/
lemma reindex (x : ℕ) (hx : 1 ≤ x) (B : ℝ) (hB : 0 ≤ B) (M' : ℕ) (hM' : x * ⌊2 * B⌋₊ ≤ M')
    (f : ℕ → ℂ) :
    ∑ y ∈ Spec.dy B, f (x * y)
      = ∑ w ∈ Finset.Icc 1 M',
          if x ∣ w ∧ (x * (⌊B⌋₊ + 1) ≤ w ∧ w ≤ x * ⌊2 * B⌋₊) then f w else 0 := by
  rw [← Finset.sum_filter]
  have hx0 : 0 < x := hx
  refine Finset.sum_nbij' (fun y => x * y) (fun w => w / x) ?_ ?_ ?_ ?_ ?_
  · intro y hy
    simp only [Spec.dy, Finset.mem_filter, Finset.mem_range] at hy
    have h1 : ⌊B⌋₊ < y := (Nat.floor_lt hB).2 hy.2
    have h2 : y ≤ ⌊2 * B⌋₊ := by omega
    simp only [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨?_, ?_⟩, dvd_mul_right x y, ?_, ?_⟩
    · exact Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
    · exact le_trans (Nat.mul_le_mul_left x h2) hM'
    · exact Nat.mul_le_mul_left x h1
    · exact Nat.mul_le_mul_left x h2
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_Icc] at hw
    obtain ⟨-, ⟨k, rfl⟩, h1, h2⟩ := hw
    rw [Nat.mul_div_cancel_left k hx0]
    have h1' : ⌊B⌋₊ + 1 ≤ k := Nat.le_of_mul_le_mul_left h1 hx0
    have h2' : k ≤ ⌊2 * B⌋₊ := Nat.le_of_mul_le_mul_left h2 hx0
    simp only [Spec.dy, Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, (Nat.floor_lt hB).1 (by omega)⟩
  · intro y _
    exact Nat.mul_div_cancel_left y hx0
  · intro w hw
    simp only [Finset.mem_filter] at hw
    exact Nat.mul_div_cancel' hw.2.1
  · intro y _
    rfl

lemma coprime_of_modEq (z m q b : ℕ) (hb : Nat.Coprime b q) (h : z * m ≡ b [MOD q]) :
    Nat.Coprime z q := by
  have hg := Nat.ModEq.gcd_eq h
  have hzm : Nat.Coprime (z * m) q := by
    unfold Nat.Coprime; rw [hg]; exact hb
  exact Nat.Coprime.coprime_dvd_left (dvd_mul_right z m) hzm

/-- `(2 + log(9N))² ≪ N^a`. -/
lemma log_sq_le (a : ℝ) (ha : 0 < a) :
    ∃ K2 : ℝ, 0 ≤ K2 ∧ ∀ N : ℝ, 1 ≤ N → (2 + Real.log (9 * N)) ^ 2 ≤ K2 * N ^ (2 * a) := by
  refine ⟨(2 + 9 ^ a / a) ^ 2, by positivity, ?_⟩
  intro N hN
  have hN0 : 0 < N := by linarith
  have hlog0 : 0 ≤ Real.log (9 * N) := Real.log_nonneg (by linarith)
  have hl : Real.log (9 * N) ≤ (9 * N) ^ a / a := Real.log_le_rpow_div (by positivity) ha
  rw [Real.mul_rpow (by norm_num) hN0.le] at hl
  have hNa : 1 ≤ N ^ a := Real.one_le_rpow hN ha.le
  have h1 : 2 + Real.log (9 * N) ≤ (2 + 9 ^ a / a) * N ^ a := by
    have : (9 : ℝ) ^ a * N ^ a / a = 9 ^ a / a * N ^ a := by ring
    rw [this] at hl
    nlinarith
  have h2 : N ^ (2 * a) = (N ^ a) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; ring_nf
  rw [h2, ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) h1 2

lemma sum4_comm {α β ι κ : Type*} (s : Finset α) (t : α → Finset β) (u : Finset ι) (v : Finset κ)
    (f : α → β → ι → κ → ℝ) :
    ∑ a ∈ s, ∑ b ∈ t a, ∑ i ∈ u, ∑ j ∈ v, f a b i j
      = ∑ i ∈ u, ∑ j ∈ v, ∑ a ∈ s, ∑ b ∈ t a, f a b i j := by
  calc ∑ a ∈ s, ∑ b ∈ t a, ∑ i ∈ u, ∑ j ∈ v, f a b i j
      = ∑ a ∈ s, ∑ i ∈ u, ∑ j ∈ v, ∑ b ∈ t a, f a b i j := by
        refine Finset.sum_congr rfl (fun a _ => ?_)
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
    _ = ∑ i ∈ u, ∑ a ∈ s, ∑ j ∈ v, ∑ b ∈ t a, f a b i j := Finset.sum_comm
    _ = ∑ i ∈ u, ∑ j ∈ v, ∑ a ∈ s, ∑ b ∈ t a, f a b i j :=
        Finset.sum_congr rfl (fun i _ => Finset.sum_comm)

end TernaryReductionAux

set_option maxHeartbeats 1600000 in
open TernaryReductionAux IntervalConvexAux in
/-- `thm:quarter`, steps (a), (b), (e): `Spec.ternary` follows from `coreStatement ψ` for any
cutoff `ψ` equal to one on `(1, 4]`. -/
theorem ternary_of_core (ψ : ℝ → ℝ) (hψ : ∀ y : ℝ, 1 < y → y ≤ 4 → ψ y = 1)
    (hcore : coreStatement ψ) : Spec.ternaryStatement := by
  intro ε δ σ hε hδ hσ Bd
  obtain ⟨c, hc, K, hK⟩ := hcore ε δ σ hε hδ hσ Bd
  obtain ⟨K2, hK2, hlog⟩ := log_sq_le (c / 8) (by positivity)
  refine ⟨c / 2, by positivity, max (Bd (c / 4)) 0 * K2 * max K 0, ?_⟩
  intro N A B C Q ξ hN hA hB hC hABC hQ1 hQ2 hC1 hC2 hA2 hH u v hu hv bq hbq L U
  set W := A * B with hW
  set M' := ⌊8 * W⌋₊ with hM'
  set M := M' + 1 with hM
  have hN0 : 0 < N := by linarith
  have hW1 : 1 ≤ W := by rw [hW]; nlinarith
  have hWN : W ≤ N := by rw [← hABC, hW]; nlinarith
  have hM'1 : 1 ≤ M' := Nat.le_floor (by push_cast; linarith)
  have hM2 : 2 ≤ M := by omega
  have hB0 : (0 : ℝ) ≤ B := by linarith
  -- Fourier expansions of the two interval indicators
  have hx := fun x : ℕ => interval_convex_fourier M hM2
    (fun w => x * (⌊B⌋₊ + 1) ≤ w ∧ w ≤ x * ⌊2 * B⌋₊)
    (fun a b c' hab hbc ha hc' => ⟨le_trans ha.1 hab, le_trans hbc hc'.2⟩)
  choose c2 hc2id hc2b using hx
  have hqz := fun q z : ℕ => interval_convex_fourier M hM2
    (fun w => L q ≤ ((z * w : ℕ) : ℝ) ∧ ((z * w : ℕ) : ℝ) ≤ U q) (by
      intro a b c' hab hbc ha hc'
      have h1 : ((z * a : ℕ) : ℝ) ≤ ((z * b : ℕ) : ℝ) := by
        exact_mod_cast Nat.mul_le_mul_left z hab
      have h2 : ((z * b : ℕ) : ℝ) ≤ ((z * c' : ℕ) : ℝ) := by
        exact_mod_cast Nat.mul_le_mul_left z hbc
      exact ⟨le_trans ha.1 h1, le_trans h2 hc'.2⟩)
  choose c1 hc1id hc1b using hqz
  set v'' : ℕ → ℕ → ℂ := fun k2 x => v x * c2 x k2 / (cstar M k2 : ℂ) with hv''
  set θ : ℕ → ℕ → ℝ := fun k1 k2 => ((k1 : ℝ) + k2) / M with hθ
  have hcs0 : ∀ k ∈ Finset.range M, (cstar M k : ℂ) ≠ 0 := by
    intro k hk
    exact_mod_cast (cstar_pos M k (Finset.mem_range.1 hk)).ne'
  -- membership facts for x ∼ A
  have hxA : ∀ x ∈ Spec.dy A, 1 ≤ x ∧ A < x ∧ (x : ℝ) ≤ 2 * A := by
    intro x hx
    simp only [Spec.dy, Finset.mem_filter, Finset.mem_range] at hx
    have h2 : x ≤ ⌊2 * A⌋₊ := by omega
    have h3 : (x : ℝ) ≤ 2 * A := le_trans (Nat.cast_le.2 h2) (Nat.floor_le (by linarith))
    have h1 : 1 ≤ x := by
      have : (1 : ℝ) < x := lt_of_le_of_lt hA hx.2
      exact_mod_cast this.le
    exact ⟨h1, hx.2, h3⟩
  have hfl2B : ((⌊2 * B⌋₊ : ℕ) : ℝ) ≤ 2 * B := Nat.floor_le (by linarith)
  -- step K1–K3: the (x,y) sum as a w-sum with both indicators and ψ inserted
  have K3 : ∀ q z : ℕ,
      (∑ x ∈ Spec.dy A, ∑ y ∈ Spec.dy B,
        if L q ≤ ((z * x * y : ℕ) : ℝ) ∧ ((z * x * y : ℕ) : ℝ) ≤ U q ∧ z * x * y ≡ bq q [MOD q]
        then v x * Spec.e (ξ * ((z * x * y : ℕ) : ℝ)) else 0)
      = ∑ w ∈ Finset.Icc 1 M',
          if z * w ≡ bq q [MOD q] then
            (if L q ≤ ((z * w : ℕ) : ℝ) ∧ ((z * w : ℕ) : ℝ) ≤ U q then (1 : ℂ) else 0)
              * (ψ (w / W) : ℂ) * Spec.e (ξ * ((z * w : ℕ) : ℝ))
              * ∑ x ∈ Spec.dy A, (if x ∣ w then v x *
                  (if x * (⌊B⌋₊ + 1) ≤ w ∧ w ≤ x * ⌊2 * B⌋₊ then (1 : ℂ) else 0) else 0)
          else 0 := by
    intro q z
    set F : ℕ → ℕ → ℂ := fun x w =>
      if L q ≤ ((z * w : ℕ) : ℝ) ∧ ((z * w : ℕ) : ℝ) ≤ U q ∧ z * w ≡ bq q [MOD q]
      then v x * Spec.e (ξ * ((z * w : ℕ) : ℝ)) else 0 with hF
    have step1 : ∀ x ∈ Spec.dy A,
        (∑ y ∈ Spec.dy B,
          if L q ≤ ((z * x * y : ℕ) : ℝ) ∧ ((z * x * y : ℕ) : ℝ) ≤ U q ∧ z * x * y ≡ bq q [MOD q]
          then v x * Spec.e (ξ * ((z * x * y : ℕ) : ℝ)) else 0)
        = ∑ w ∈ Finset.Icc 1 M',
            if x ∣ w ∧ (x * (⌊B⌋₊ + 1) ≤ w ∧ w ≤ x * ⌊2 * B⌋₊) then F x w else 0 := by
      intro x hx
      obtain ⟨hx1, -, hx2⟩ := hxA x hx
      have hle : x * ⌊2 * B⌋₊ ≤ M' := by
        apply Nat.le_floor
        push_cast
        have : (x : ℝ) * ⌊2 * B⌋₊ ≤ (2 * A) * (2 * B) := by
          apply mul_le_mul hx2 hfl2B (by positivity) (by linarith)
        rw [hW]; nlinarith
      rw [← reindex x hx1 B hB0 M' hle (F x)]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      simp only [hF, Nat.mul_assoc]
    rw [Finset.sum_congr rfl step1, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun w hw => ?_)
    by_cases hb : z * w ≡ bq q [MOD q]
    · rw [if_pos hb]
      by_cases hP : L q ≤ ((z * w : ℕ) : ℝ) ∧ ((z * w : ℕ) : ℝ) ≤ U q
      · rw [if_pos hP, one_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun x hx => ?_)
        obtain ⟨hx1, hxA', hx2⟩ := hxA x hx
        by_cases hd : x ∣ w
        · by_cases hPx : x * (⌊B⌋₊ + 1) ≤ w ∧ w ≤ x * ⌊2 * B⌋₊
          · have hψ1 : ψ (w / W) = 1 := by
              have hW0 : 0 < W := by linarith
              apply hψ
              · rw [lt_div_iff₀ hW0, one_mul]
                have h1 : ((x * (⌊B⌋₊ + 1) : ℕ) : ℝ) ≤ w := by exact_mod_cast hPx.1
                push_cast at h1
                have h2 : B < (⌊B⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one B
                have h3 : (x : ℝ) * B < x * ((⌊B⌋₊ : ℝ) + 1) :=
                  mul_lt_mul_of_pos_left h2 (by positivity)
                have h4 : A * B < x * B := mul_lt_mul_of_pos_right hxA' (by linarith)
                rw [hW]; linarith
              · rw [div_le_iff₀ hW0]
                have h1 : (w : ℝ) ≤ ((x * ⌊2 * B⌋₊ : ℕ) : ℝ) := by exact_mod_cast hPx.2
                push_cast at h1
                have : (x : ℝ) * ⌊2 * B⌋₊ ≤ (2 * A) * (2 * B) :=
                  mul_le_mul hx2 hfl2B (by positivity) (by linarith)
                rw [hW]; nlinarith
            rw [if_pos ⟨hd, hPx⟩, if_pos hd, if_pos hPx, hψ1]
            simp only [hF, if_pos (And.intro hP.1 (And.intro hP.2 hb))]
            push_cast; ring
          · rw [if_neg (fun h => hPx h.2), if_pos hd, if_neg hPx]; ring
        · rw [if_neg (fun h => hd h.1), if_neg hd]; ring
      · rw [if_neg hP]
        simp only [zero_mul]
        refine Finset.sum_eq_zero (fun x _ => ?_)
        simp only [hF]
        split_ifs <;> first | rfl | (exfalso; tauto)
    · rw [if_neg hb]
      refine Finset.sum_eq_zero (fun x _ => ?_)
      simp only [hF]
      split_ifs <;> first | rfl | (exfalso; tauto)
  -- step K4: Fourier substitution
  have K4 : ∀ q z : ℕ,
      (∑ w ∈ Finset.Icc 1 M',
          if z * w ≡ bq q [MOD q] then
            (if L q ≤ ((z * w : ℕ) : ℝ) ∧ ((z * w : ℕ) : ℝ) ≤ U q then (1 : ℂ) else 0)
              * (ψ (w / W) : ℂ) * Spec.e (ξ * ((z * w : ℕ) : ℝ))
              * ∑ x ∈ Spec.dy A, (if x ∣ w then v x *
                  (if x * (⌊B⌋₊ + 1) ≤ w ∧ w ≤ x * ⌊2 * B⌋₊ then (1 : ℂ) else 0) else 0)
          else 0)
      = ∑ k1 ∈ Finset.range M, ∑ k2 ∈ Finset.range M,
          c1 q z k1 * (cstar M k2 : ℂ) * coreInner ψ W ξ (θ k1 k2) A (v'' k2) q z (bq q) := by
    intro q z
    have hpt : ∀ w ∈ Finset.Icc 1 M',
        (if z * w ≡ bq q [MOD q] then
            (if L q ≤ ((z * w : ℕ) : ℝ) ∧ ((z * w : ℕ) : ℝ) ≤ U q then (1 : ℂ) else 0)
              * (ψ (w / W) : ℂ) * Spec.e (ξ * ((z * w : ℕ) : ℝ))
              * ∑ x ∈ Spec.dy A, (if x ∣ w then v x *
                  (if x * (⌊B⌋₊ + 1) ≤ w ∧ w ≤ x * ⌊2 * B⌋₊ then (1 : ℂ) else 0) else 0)
          else 0)
        = ∑ k1 ∈ Finset.range M, ∑ k2 ∈ Finset.range M,
            c1 q z k1 * (cstar M k2 : ℂ) *
              (if z * w ≡ bq q [MOD q] then
                (ψ (w / W) : ℂ) * Spec.e (ξ * ((z * w : ℕ) : ℝ) + θ k1 k2 * w)
                  * divW A (v'' k2) w
              else 0) := by
      intro w hw
      have hwM : w < M := by rw [Finset.mem_Icc] at hw; omega
      by_cases hb : z * w ≡ bq q [MOD q]
      · simp only [if_pos hb]
        rw [hc1id q z w hwM]
        have hS : (∑ x ∈ Spec.dy A, (if x ∣ w then v x *
                  (if x * (⌊B⌋₊ + 1) ≤ w ∧ w ≤ x * ⌊2 * B⌋₊ then (1 : ℂ) else 0) else 0))
            = ∑ k2 ∈ Finset.range M, Spec.e ((k2 : ℝ) * w / M) *
                ∑ x ∈ Spec.dy A, (if x ∣ w then v x * c2 x k2 else 0) := by
          have h1 : ∀ x ∈ Spec.dy A, (if x ∣ w then v x *
                  (if x * (⌊B⌋₊ + 1) ≤ w ∧ w ≤ x * ⌊2 * B⌋₊ then (1 : ℂ) else 0) else 0)
              = ∑ k2 ∈ Finset.range M,
                  Spec.e ((k2 : ℝ) * w / M) * (if x ∣ w then v x * c2 x k2 else 0) := by
            intro x _
            rw [hc2id x w hwM]
            by_cases hd : x ∣ w
            · simp only [if_pos hd, Finset.mul_sum]
              refine Finset.sum_congr rfl (fun k2 _ => ?_); ring
            · simp only [if_neg hd, mul_zero, Finset.sum_const_zero]
          rw [Finset.sum_congr rfl h1, Finset.sum_comm]
          refine Finset.sum_congr rfl (fun k2 _ => ?_)
          rw [Finset.mul_sum]
        rw [hS, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun k1 _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun k2 hk2 => ?_)
        have hcs := hcs0 k2 hk2
        have hdiv : (cstar M k2 : ℂ) * divW A (v'' k2) w
            = ∑ x ∈ Spec.dy A, (if x ∣ w then v x * c2 x k2 else 0) := by
          unfold divW
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun x _ => ?_)
          by_cases hd : x ∣ w
          · simp only [if_pos hd, hv'']; field_simp
          · simp only [if_neg hd, mul_zero]
        have he : Spec.e (ξ * ((z * w : ℕ) : ℝ) + θ k1 k2 * w)
            = Spec.e (ξ * ((z * w : ℕ) : ℝ)) * Spec.e ((k1 : ℝ) * w / M)
                * Spec.e ((k2 : ℝ) * w / M) := by
          rw [← e_add, ← e_add]
          congr 1
          simp only [hθ]
          have hM0 : (M : ℝ) ≠ 0 := by positivity
          field_simp
          ring
        rw [he]
        calc c1 q z k1 * Spec.e (↑k1 * ↑w / ↑M) * ↑(ψ (↑w / W)) * Spec.e (ξ * ↑(z * w))
              * (Spec.e (↑k2 * ↑w / ↑M) * ∑ x ∈ Spec.dy A, if x ∣ w then v x * c2 x k2 else 0)
            = c1 q z k1 * (↑(ψ (↑w / W)) * (Spec.e (ξ * ↑(z * w)) * Spec.e (↑k1 * ↑w / ↑M)
                * Spec.e (↑k2 * ↑w / ↑M)) * ((cstar M k2 : ℂ) * divW A (v'' k2) w)) := by
              rw [hdiv]; ring
          _ = _ := by ring
      · simp only [if_neg hb, mul_zero, Finset.sum_const_zero]
    rw [Finset.sum_congr rfl hpt]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun k1 _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun k2 _ => ?_)
    unfold coreInner
    rw [Finset.mul_sum]
  -- the coefficients v'' are subpower bounded
  have hv''sub : ∀ k2 ∈ Finset.range M, Spec.SubpowerBy Bd N (v'' k2) := by
    intro k2 hk2 η hη n
    have hpos := cstar_pos M k2 (Finset.mem_range.1 hk2)
    simp only [hv'']
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
    have h1 := hc2b n k2 (Finset.mem_range.1 hk2)
    have h2 := hv η hη n
    calc ‖v n‖ * ‖c2 n k2‖ / cstar M k2 ≤ ‖v n‖ * cstar M k2 / cstar M k2 := by
          gcongr
      _ = ‖v n‖ := by field_simp
      _ ≤ _ := h2
  -- per-q bound
  set η := c / 4 with hη
  have hηpos : 0 < η := by positivity
  set Bd' := max (Bd η) 0 with hBd'
  have hu' : ∀ z, ‖u z‖ ≤ Bd' * N ^ η := by
    intro z
    exact le_trans (hu η hηpos z)
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hq : ∀ q ∈ Spec.dyadic Q,
      ‖∑ z ∈ Spec.dy C, ∑ x ∈ Spec.dy A, ∑ y ∈ Spec.dy B,
          if L q ≤ (z * x * y : ℕ) ∧ ((z * x * y : ℕ) : ℝ) ≤ U q ∧ z * x * y ≡ bq q [MOD q]
          then u z * v x * Spec.e (ξ * (z * x * y : ℕ)) else 0‖
        ≤ ∑ z ∈ (Spec.dy C).filter (fun z => Nat.Coprime z q),
            Bd' * N ^ η * ∑ k1 ∈ Finset.range M, ∑ k2 ∈ Finset.range M,
              cstar M k1 * cstar M k2 *
                ‖coreInner ψ W ξ (θ k1 k2) A (v'' k2) q z (bq q)‖ := by
    intro q _
    set G : ℕ → ℂ := fun z => ∑ x ∈ Spec.dy A, ∑ y ∈ Spec.dy B,
        if L q ≤ ((z * x * y : ℕ) : ℝ) ∧ ((z * x * y : ℕ) : ℝ) ≤ U q ∧ z * x * y ≡ bq q [MOD q]
        then v x * Spec.e (ξ * ((z * x * y : ℕ) : ℝ)) else 0 with hG
    have hsplit : (∑ z ∈ Spec.dy C, ∑ x ∈ Spec.dy A, ∑ y ∈ Spec.dy B,
          if L q ≤ (z * x * y : ℕ) ∧ ((z * x * y : ℕ) : ℝ) ≤ U q ∧ z * x * y ≡ bq q [MOD q]
          then u z * v x * Spec.e (ξ * (z * x * y : ℕ)) else 0)
        = ∑ z ∈ (Spec.dy C).filter (fun z => Nat.Coprime z q), u z * G z := by
      rw [Finset.sum_filter_of_ne]
      · refine Finset.sum_congr rfl (fun z _ => ?_)
        simp only [hG, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
        split_ifs <;> ring
      · intro z _ hne
        by_contra hcop
        apply hne
        have : G z = 0 := by
          simp only [hG]
          refine Finset.sum_eq_zero (fun x _ => Finset.sum_eq_zero (fun y _ => ?_))
          rw [if_neg]
          rintro ⟨-, -, hmod⟩
          rw [Nat.mul_assoc] at hmod
          exact hcop (coprime_of_modEq z (x * y) q (bq q) (hbq q) hmod)
        rw [this, mul_zero]
    rw [hsplit]
    refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun z _ => ?_))
    rw [norm_mul]
    apply mul_le_mul (hu' z) _ (norm_nonneg _) (by positivity)
    have hGz : G z = ∑ k1 ∈ Finset.range M, ∑ k2 ∈ Finset.range M,
        c1 q z k1 * (cstar M k2 : ℂ) * coreInner ψ W ξ (θ k1 k2) A (v'' k2) q z (bq q) := by
      simp only [hG]; rw [K3 q z, K4 q z]
    rw [hGz]
    refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun k1 hk1 => ?_))
    refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun k2 hk2 => ?_))
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (cstar_nonneg M k2)]
    have := hc1b q z k1 (Finset.mem_range.1 hk1)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this (cstar_nonneg M k2))
      (norm_nonneg _)
  -- assemble
  have hsum_cs : (∑ k ∈ Finset.range M, cstar M k) ^ 2 ≤ K2 * N ^ (c / 4) := by
    have h1 := cstar_sum M hM2
    have h0 : 0 ≤ ∑ k ∈ Finset.range M, cstar M k :=
      Finset.sum_nonneg (fun k _ => cstar_nonneg M k)
    have hMle : (M : ℝ) ≤ 9 * N := by
      have : (M' : ℝ) ≤ 8 * W := Nat.floor_le (by linarith)
      simp only [hM]; push_cast; linarith
    have hlogM : Real.log M ≤ Real.log (9 * N) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < M)) hMle
    have h2 : ∑ k ∈ Finset.range M, cstar M k ≤ 2 + Real.log (9 * N) := by linarith
    have h3 := hlog N (by linarith)
    rw [show 2 * (c / 8) = c / 4 by ring] at h3
    exact le_trans (pow_le_pow_left₀ h0 h2 2) h3
  have hcore' : ∀ k1 ∈ Finset.range M, ∀ k2 ∈ Finset.range M,
      coreSum ψ A B C Q ξ (θ k1 k2) (v'' k2) bq ≤ max K 0 * N ^ (1 - c) := by
    intro k1 _ k2 hk2
    refine le_trans (hK N A B C Q ξ hN hA hB hC hABC hQ1 hQ2 hC1 hC2 hA2 hH (θ k1 k2) (v'' k2)
      (hv''sub k2 hk2) bq hbq) ?_
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  calc _ ≤ ∑ q ∈ Spec.dyadic Q, ∑ z ∈ (Spec.dy C).filter (fun z => Nat.Coprime z q),
            Bd' * N ^ η * ∑ k1 ∈ Finset.range M, ∑ k2 ∈ Finset.range M,
              cstar M k1 * cstar M k2 *
                ‖coreInner ψ W ξ (θ k1 k2) A (v'' k2) q z (bq q)‖ := Finset.sum_le_sum hq
    _ = Bd' * N ^ η * ∑ k1 ∈ Finset.range M, ∑ k2 ∈ Finset.range M,
          cstar M k1 * cstar M k2 * coreSum ψ A B C Q ξ (θ k1 k2) (v'' k2) bq := by
        simp only [coreSum, Finset.mul_sum]
        rw [sum4_comm]
    _ ≤ Bd' * N ^ η * ∑ k1 ∈ Finset.range M, ∑ k2 ∈ Finset.range M,
          cstar M k1 * cstar M k2 * (max K 0 * N ^ (1 - c)) := by
        gcongr with k1 hk1 k2 hk2
        · exact mul_nonneg (cstar_nonneg M k1) (cstar_nonneg M k2)
        · exact hcore' k1 hk1 k2 hk2
    _ = Bd' * N ^ η * (∑ k ∈ Finset.range M, cstar M k) ^ 2 * (max K 0 * N ^ (1 - c)) := by
        simp only [sq, Finset.sum_mul_sum, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun k1 _ => Finset.sum_congr rfl (fun k2 _ => ?_))
        ring
    _ ≤ Bd' * N ^ η * (K2 * N ^ (c / 4)) * (max K 0 * N ^ (1 - c)) := by
        gcongr
    _ = max (Bd (c / 4)) 0 * K2 * max K 0 * N ^ (1 - c / 2) := by
        have : N ^ η * N ^ (c / 4) * N ^ (1 - c) = N ^ (1 - c / 2) := by
          rw [← Real.rpow_add hN0, ← Real.rpow_add hN0, hη]; ring_nf
        rw [← this, hBd', hη]; ring

end DigitSums.H1
