import DigitSums.H4P.SpecD5.SublatMain
import DigitSums.H4P.SpecD5.SublatWrapW

/-!
# Q12909: `lem:sublattice-l1` (2), CONDITIONAL on `cor:shifted-sublattice-contraction`.
The hypothesis `ShiftedSublatAt b γ` is the paper's Corollary (App. M, l.1173),
which rests on `thm:carry-contraction` (not formalized here).
-/

open Finset
open scoped BigOperators

namespace H4P.SpecD5
open H4P.SpecHL

/-- `cor:shifted-sublattice-contraction` (Paper 4 App. M), at a fixed `(b,γ)`. -/
def ShiftedSublatAt (b : ℕ) (γ : ℝ) : Prop :=
  ∀ (W r1 K S : ℕ), r1 < W → 1 ≤ K → 1 ≤ S → b ^ r1 ≤ K → K * S ≤ b ^ W → ∀ φ : ℝ,
    ∑ u ∈ range (b ^ (W - r1)), ‖ghat b γ (W - r1) (u : ℤ)‖ ^ 2 *
        DS S ((K : ℝ) * (u : ℝ) / (b : ℝ) ^ W - φ)
      ≤ Cauto b γ * (4 + ((W - r1 : ℕ) : ℝ) * Real.log b) * (S : ℝ) ^ (-kappaAuto b γ)

theorem DS_nonneg (S : ℕ) (θ : ℝ) : 0 ≤ DS S θ := by
  unfold DS
  split_ifs with h
  · exact zero_le_one
  · refine le_min zero_le_one ?_
    have : 0 ≤ distZ θ := abs_nonneg _
    positivity

theorem yDiff_eq (b W N1 q t1 t2 : ℕ) (hN : b ^ W = q * N1) (hN1 : 0 < N1)
    (h1 : t1 < b ^ W) (h2 : t2 < b ^ W) (hm : t1 ≡ t2 [MOD N1]) :
    yDiff b W t1 t2 = ((t1 / N1 + q - t2 / N1) * N1) % b ^ W := by
  unfold yDiff
  have hmod : t1 % N1 = t2 % N1 := hm
  have e1 := Nat.div_add_mod t1 N1
  have e2 := Nat.div_add_mod t2 N1
  have hlt : t2 / N1 < q := by
    rw [Nat.div_lt_iff_lt_mul hN1]; rw [hN] at h2; linarith [mul_comm q N1]
  obtain ⟨k, hk⟩ : ∃ k, q = t2 / N1 + k := ⟨q - t2 / N1, by omega⟩
  have h3 : t1 + t2 / N1 * N1 = t1 / N1 * N1 + t2 := by
    rw [hmod] at e1
    linarith [e1, e2, mul_comm N1 (t1 / N1), mul_comm N1 (t2 / N1)]
  have h4 : t1 + b ^ W - t2 = (t1 / N1 + k) * N1 := by
    apply Nat.sub_eq_of_eq_add
    rw [hN, hk]
    linarith [h3]
  have h5 : t1 / N1 + k = t1 / N1 + q - t2 / N1 := by
    have hk' := hk
    generalize t1 / N1 = a1
    generalize t2 / N1 = a2 at hk' ⊢
    omega
  rw [h4, h5]


theorem major_ge (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (q : ℕ) :
    4 * (∑ v ∈ range (b ^ W1of b q), Gb b γ (W1of b q) v) ^ 2 ≤ sublatMajor b γ q := by
  have hbR : (1 : ℝ) < b := by exact_mod_cast hb
  have hsum := sum_Gb_le b hb γ (W1of b q)
  have hG0 : 0 ≤ ∑ v ∈ range (b ^ W1of b q), Gb b γ (W1of b q) v :=
    Finset.sum_nonneg (fun v _ => Gb_nonneg b γ _ v)
  unfold sublatMajor
  calc 4 * (∑ v ∈ range (b ^ W1of b q), Gb b γ (W1of b q) v) ^ 2
      ≤ 4 * ((4 + (W1of b q : ℝ) * Real.log b) * ghatL1 b γ (W1of b q)) ^ 2 := by gcongr
    _ = _ := by ring

theorem sublattice_l1_part2 (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (Hcor : ShiftedSublatAt b γ)
    (W q : ℕ) (hq : q ∣ b ^ W) (hW0 : 1 ≤ W - W1of b q)
    (Ω : Type) [Fintype Ω] (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (K : Ω → ℕ) (S : ℕ) (hS : 1 ≤ S) (hK : ∀ ω, b ^ W1of b q ≤ K ω ∧ K ω * S ≤ b ^ W)
    (φ : Ω → ℕ → ℝ) :
    sublatSum b γ W q (fun t₁ y => Real.sqrt (∑ ω, p ω *
        DS S ((K ω : ℝ) * (t₁ : ℝ) / (b : ℝ) ^ W - φ ω y)))
      ≤ sublatMajor b γ q * Real.sqrt (Cauto b γ *
          (4 + ((W - W1of b q : ℕ) : ℝ) * Real.log b) * (S : ℝ) ^ (-kappaAuto b γ)) := by
  have hbR : (1 : ℝ) < b := by exact_mod_cast hb
  have hWpos : 0 < b ^ W := by positivity
  have hqpos : 0 < q := Nat.pos_of_dvd_of_pos hq hWpos
  have hqR : (0 : ℝ) < q := by exact_mod_cast hqpos
  obtain ⟨f1, f2, f3⟩ := W1of_facts b hb q hqpos
  have hqle : q ≤ b ^ W := Nat.le_of_dvd hWpos hq
  have hW1le : W1of b q ≤ W := by
    unfold W1of
    apply Nat.ceil_le.mpr
    rw [Real.logb_le_iff_le_rpow hbR hqR, Real.rpow_natCast]
    exact_mod_cast hqle
  have hmaj := major_ge b hb γ q
  have hHcor := Hcor
  set W1 := W1of b q with hW1
  obtain ⟨W0, rfl⟩ : ∃ W0, W = W0 + W1 := ⟨W - W1, by omega⟩
  have hW0' : W0 + W1 - W1 = W0 := Nat.add_sub_cancel _ _
  rw [hW0'] at hW0 ⊢
  set B := b ^ W0 with hBdef
  set M := b ^ W1 with hMdef
  have hB : 0 < B := by positivity
  have hM : 0 < M := by positivity
  have hpow : b ^ (W0 + W1) = B * M := pow_add _ _ _
  set N1 := b ^ (W0 + W1) / q with hN1def
  have hqN1 : q * N1 = b ^ (W0 + W1) := Nat.mul_div_cancel' hq
  have hqM : q ≤ M := by exact_mod_cast f1
  have hN1pos : 0 < N1 := by
    rcases Nat.eq_zero_or_pos N1 with h | h
    · rw [h] at hqN1; omega
    · exact h
  have hBN1 : B ≤ N1 := by
    have : q * B ≤ q * N1 := by
      calc q * B ≤ M * B := Nat.mul_le_mul_right _ hqM
        _ = q * N1 := by rw [hqN1, hpow]; ring
    exact Nat.le_of_mul_le_mul_left this hqpos
  have hMB : q * N1 = M * B := by rw [hqN1, hpow]; ring
  set E : ℝ := Cauto b γ * (4 + (W0 : ℝ) * Real.log b) * (S : ℝ) ^ (-kappaAuto b γ) with hEdef
  -- the weight
  set wt : ℕ → ℕ → ℕ → ℝ := fun u1 u2 t => ∑ ω, p ω *
    DS S ((K ω : ℝ) * (t : ℝ) / (b : ℝ) ^ (W0 + W1) - φ ω (((u1 + q - u2) * N1) % b ^ (W0 + W1))) with hwt
  have hw : ∀ u1 u2 t, 0 ≤ wt u1 u2 t := fun u1 u2 t =>
    Finset.sum_nonneg (fun ω _ => mul_nonneg (hp ω) (DS_nonneg _ _))
  have hfibW : ∀ u1 u2, u1 < q → u2 < q → ∀ v < M,
      ∑ t ∈ (range (q * N1)).filter (fun t => t / B = v),
        ‖ghat b γ (W0 + W1) (t : ℤ)‖ ^ 2 * wt u1 u2 t ≤ Gb b γ W1 v ^ 2 * E := by
    intro u1 u2 _ _ v hv
    have hsub : (range (q * N1)).filter (fun t => t / B = v) ⊆
        (range B).image (fun u => u + v * B) := by
      intro t ht
      obtain ⟨_, htv⟩ := Finset.mem_filter.mp ht
      refine Finset.mem_image.mpr ⟨t % B, mem_range.mpr (Nat.mod_lt _ hB), ?_⟩
      have := Nat.mod_add_div t B
      rw [htv] at this
      linarith [mul_comm B v]
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun t _ _ => mul_nonneg (sq_nonneg _) (hw _ _ _))).trans ?_
    rw [Finset.sum_image (fun x _ y _ h => by simpa using h)]
    calc ∑ u ∈ range B, ‖ghat b γ (W0 + W1) ((u + v * B : ℕ) : ℤ)‖ ^ 2 * wt u1 u2 (u + v * B)
        ≤ ∑ u ∈ range B, (‖dft B (gfun b γ) (u : ℤ)‖ * Gb b γ W1 v) ^ 2 * wt u1 u2 (u + v * B) :=
          Finset.sum_le_sum (fun u hu => mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (norm_nonneg _) (block_bound b hb γ W0 W1 u v (mem_range.mp hu) hv) 2)
            (hw _ _ _))
      _ = ∑ ω, Gb b γ W1 v ^ 2 * (p ω * ∑ u ∈ range B, ‖ghat b γ W0 (u : ℤ)‖ ^ 2 *
            DS S ((K ω : ℝ) * (u : ℝ) / (b : ℝ) ^ (W0 + W1) -
              (φ ω (((u1 + q - u2) * N1) % b ^ (W0 + W1)) - (K ω : ℝ) * (v : ℝ) / (M : ℝ)))) := by
          have hbm : (b : ℝ) ^ (W0 + W1) = (B : ℝ) * (M : ℝ) := by
            rw [pow_add]; simp [hBdef, hMdef]
          have hBr : (0 : ℝ) < B := by exact_mod_cast hB
          have hMr : (0 : ℝ) < M := by exact_mod_cast hM
          simp only [hwt]
          have eq1 : ∀ u ∈ range B, (‖dft B (gfun b γ) (u : ℤ)‖ * Gb b γ W1 v) ^ 2 *
              ∑ ω, p ω * DS S ((K ω : ℝ) * ((u + v * B : ℕ) : ℝ) / (b : ℝ) ^ (W0 + W1) -
                φ ω (((u1 + q - u2) * N1) % b ^ (W0 + W1))) =
              ∑ ω, Gb b γ W1 v ^ 2 * (p ω * (‖ghat b γ W0 (u : ℤ)‖ ^ 2 *
                DS S ((K ω : ℝ) * (u : ℝ) / (b : ℝ) ^ (W0 + W1) -
                  (φ ω (((u1 + q - u2) * N1) % b ^ (W0 + W1)) - (K ω : ℝ) * (v : ℝ) / (M : ℝ))))) := by
            intro u _
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun ω _ => ?_)
            have hg : ‖ghat b γ W0 (u : ℤ)‖ = ‖dft B (gfun b γ) (u : ℤ)‖ := by
              rw [ghat_eq_dft]
            have harg : (K ω : ℝ) * ((u + v * B : ℕ) : ℝ) / (b : ℝ) ^ (W0 + W1) -
                φ ω (((u1 + q - u2) * N1) % b ^ (W0 + W1)) =
                (K ω : ℝ) * (u : ℝ) / (b : ℝ) ^ (W0 + W1) -
                  (φ ω (((u1 + q - u2) * N1) % b ^ (W0 + W1)) - (K ω : ℝ) * (v : ℝ) / (M : ℝ)) := by
              rw [hbm]; push_cast; field_simp; ring
            rw [harg, hg]; ring
          rw [Finset.sum_congr rfl eq1, Finset.sum_comm]
          refine Finset.sum_congr rfl (fun ω _ => ?_)
          rw [← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ Gb b γ W1 v ^ 2 * E := by
          have hc : ∀ ω (φ' : ℝ), ∑ u ∈ range B, ‖ghat b γ W0 (u : ℤ)‖ ^ 2 *
              DS S ((K ω : ℝ) * (u : ℝ) / (b : ℝ) ^ (W0 + W1) - φ') ≤ E := by
            intro ω φ'
            have h := Hcor (W0 + W1) W1 (K ω) S (by omega) (le_trans hM (hK ω).1) hS (hK ω).1 (hK ω).2 φ'
            simp only [hW0'] at h
            exact h
          calc ∑ ω, Gb b γ W1 v ^ 2 * (p ω * ∑ u ∈ range B, ‖ghat b γ W0 (u : ℤ)‖ ^ 2 *
                DS S ((K ω : ℝ) * (u : ℝ) / (b : ℝ) ^ (W0 + W1) -
                  (φ ω (((u1 + q - u2) * N1) % b ^ (W0 + W1)) - (K ω : ℝ) * (v : ℝ) / (M : ℝ))))
              ≤ ∑ ω, Gb b γ W1 v ^ 2 * (p ω * E) :=
                Finset.sum_le_sum (fun ω _ => mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left (hc ω _) (hp ω)) (sq_nonneg _))
            _ = Gb b γ W1 v ^ 2 * E := by
                rw [← Finset.mul_sum, ← Finset.sum_mul, hp1, one_mul]
  have hfib1 : ∀ v < M, ∑ t ∈ (range (q * N1)).filter (fun t => t / B = v),
      ‖ghat b γ (W0 + W1) (t : ℤ)‖ ^ 2 ≤ Gb b γ W1 v ^ 2 := by
    intro v hv
    rw [hqN1, hpow]
    exact fibre_bound b hb γ W0 W1 v hv
  have key := sublat_wrapW q N1 B M hN1pos hB hBN1 hMB (fun t => ‖ghat b γ (W0 + W1) (t : ℤ)‖)
    (fun t => norm_nonneg _) (Gb b γ W1) (fun v => Gb_nonneg b γ W1 v) wt hw E hfibW hfib1
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hmaj (Real.sqrt_nonneg _))
  refine le_trans (le_of_eq ?_) key
  unfold sublatSum
  have hrange : range (b ^ (W0 + W1)) = range (q * N1) := by rw [hqN1]
  rw [hrange]
  refine Finset.sum_congr rfl (fun t1 h1 => Finset.sum_congr rfl (fun t2 h2 => ?_))
  by_cases hm : t1 ≡ t2 [MOD N1]
  · rw [if_pos hm, if_pos hm]
    have h1' : t1 < b ^ (W0 + W1) := by rw [← hqN1]; exact mem_range.mp h1
    have h2' : t2 < b ^ (W0 + W1) := by rw [← hqN1]; exact mem_range.mp h2
    rw [yDiff_eq b (W0 + W1) N1 q t1 t2 hqN1.symm hN1pos h1' h2' hm]
  · rw [if_neg hm, if_neg hm]

end H4P.SpecD5

#print axioms H4P.SpecD5.sublattice_l1_part2
