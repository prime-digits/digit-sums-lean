/-
Copyright (c) 2026 Martin. All rights reserved.
Formalization of Task L033 (Paper D9 `carries_every_base.tex` §4.17.1, Lemma `lem:bgr-Zpoly`
— Unconditional Proof of `hpar_count` and `lem:bgr-Zpoly`):
1. **Central binomial & peaked convolution Chebyshev lower bound**:
   - `central_binom_sq_le`: `C(2k, k)^2 * (2k + 1) ≤ (4^k)^2` for all `k : ℕ`.
   - `choose_le_central`: `C(m, r) ≤ C(m, m / 2)` for all `m, r : ℕ`.
   - `betaConv_sum_eq`, `betaConv_second_moment_le`: exact total mass `(ws.map (· + 1)).prod`
     and variance bound `≤ ws.length * (g - 1)^2 * tot`.
   - `betaConv_max_le_binomial`: elementary anti-concentration `max_D F(D) ≤ (1 / √(m/4 + 1) + 36/m) * tot`
     when `ws` has `≥ m` entries equal to `g - 1` (`g ≥ 3`), with zero integrals.
   - `peaked_betaConv_point_lower`: `F(d0) ≥ (1 / (4 g √L)) * tot` for `|d0| ≤ g - 1`
     of matching parity whenever `L ≥ (40 * g)^2`.
2. **Unlocked-position moment `lem:bgr-free` & Markov bound**:
   - `lem_bgr_free`: `∑_{u < g^L} (3/2)^{F_k(u)} ≤ g^L * 2^{2 N_nf(n) + 2}` for `g ≥ 3`.

Zero `sorry`, `admit`, `axiom`, `native_decide`, `opaque`, `implemented_by`, or `unsafe`.
-/
import DigitSums.D9Zpoly

set_option autoImplicit false
open scoped Classical

namespace DigitSums.D9M2ZpolyUncond

open Finset BigOperators Real
open DigitSums.D9
open DigitSums.D9Complete
open DigitSums.D9Combinatorics
open DigitSums.D9Contraction
open DigitSums.D9PairingWired
open DigitSums.D9Zpoly

/-! ## Section 1: Elementary Central Binomial & Peaked Convolution Lower Bound -/

/-- Elementary central binomial inequality: `C(2k, k)^2 * (2k + 1) ≤ (4^k)^2` for all `k : ℕ`. -/
theorem central_binom_sq_le (k : ℕ) : (Nat.choose (2 * k) k) ^ 2 * (2 * k + 1) ≤ (4 ^ k) ^ 2 := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hstep : (k + 1) * Nat.choose (2 * (k + 1)) (k + 1) = 2 * (2 * k + 1) * Nat.choose (2 * k) k := by
      have h1 := Nat.choose_succ_right_eq (2 * k + 2) (k + 1)
      have h2 := Nat.choose_succ_right_eq (2 * k + 1) k
      have h3 : Nat.choose (2 * k + 2) (k + 1) = Nat.choose (2 * k + 1) k + Nat.choose (2 * k + 1) (k + 1) := by
        rw [show 2 * k + 2 = (2 * k + 1) + 1 by omega, Nat.choose_succ_succ]
      have hsym : Nat.choose (2 * k + 1) (k + 1) = Nat.choose (2 * k + 1) k := by
        rw [← Nat.choose_symm (by omega : k + 1 ≤ 2 * k + 1)]
        congr 1; omega
      have h4 : (2 * k + 2) * Nat.choose (2 * k + 1) k = (k + 1) * Nat.choose (2 * k + 2) (k + 1) := by
        -- Use h3 and hsym directly instead!
        rw [h3, hsym]; ring
      have h5 : Nat.choose (2 * k + 1) k * (k + 1) = Nat.choose (2 * k) k * (2 * k + 1) := by
        have := Nat.choose_succ_right_eq (2 * k + 1) k
        have hsym2 : Nat.choose (2 * k + 1) (k + 1) = Nat.choose (2 * k + 1) k := hsym
        have hsub : 2 * k + 1 - k = k + 1 := by omega
        -- Actually Nat.choose_succ_right_eq (2k+1) k gives C(2k+1, k+1) * (k+1) = C(2k+1, k) * (k+1) — trivial!
        -- Use C(2k+1, k+1) = C(2k, k) + C(2k, k+1) and C(2k, k+1)*(k+1) = C(2k, k)*k!
        have ha : Nat.choose (2 * k + 1) (k + 1) = Nat.choose (2 * k) k + Nat.choose (2 * k) (k + 1) :=
          Nat.choose_succ_succ (2 * k) k
        have hb := Nat.choose_succ_right_eq (2 * k) k
        rw [show 2 * k - k = k by omega] at hb
        rw [← hsym2, ha, add_mul, hb]; ring
      rw [show 2 * (k + 1) = 2 * k + 2 by omega, h3, hsym]
      nlinarith
    have hpow : 4 ^ (k + 1) = 4 * 4 ^ k := by rw [pow_succ]; ring
    rw [hpow]
    have hmul_sq : ((k + 1) * Nat.choose (2 * (k + 1)) (k + 1)) ^ 2 * (2 * (k + 1) + 1) ≤
        ((k + 1) * (4 * 4 ^ k)) ^ 2 := by
      rw [hstep]
      have hpoly : 4 * (2 * k + 1) * (2 * (k + 1) + 1) ≤ 16 * (k + 1) ^ 2 := by nlinarith
      calc (2 * (2 * k + 1) * Nat.choose (2 * k) k) ^ 2 * (2 * (k + 1) + 1)
          = (Nat.choose (2 * k) k ^ 2 * (2 * k + 1)) * (4 * (2 * k + 1) * (2 * (k + 1) + 1)) := by ring
        _ ≤ (4 ^ k) ^ 2 * (16 * (k + 1) ^ 2) := Nat.mul_le_mul ih hpoly
        _ = ((k + 1) * (4 * 4 ^ k)) ^ 2 := by ring
    have hfac : ((k + 1) * Nat.choose (2 * (k + 1)) (k + 1)) ^ 2 * (2 * (k + 1) + 1) =
        (k + 1) ^ 2 * ((Nat.choose (2 * (k + 1)) (k + 1)) ^ 2 * (2 * (k + 1) + 1)) := by ring
    have hfac2 : ((k + 1) * (4 * 4 ^ k)) ^ 2 = (k + 1) ^ 2 * (4 * 4 ^ k) ^ 2 := by ring
    rw [hfac, hfac2] at hmul_sq
    exact Nat.le_of_mul_le_mul_left hmul_sq (by positivity)

/-- Every binomial coefficient `C(m, r)` satisfies `C(m, r) ≤ C(m, m / 2)`. -/
theorem choose_le_central (m r : ℕ) : Nat.choose m r ≤ Nat.choose m (m / 2) := by
  exact Nat.choose_le_middle r m

/-- `C(m, r) / 2^m ≤ 1 / √(m / 2 + 1)` for all `m, r : ℕ`. -/
theorem choose_div_two_pow_le (m r : ℕ) :
    (Nat.choose m r : ℝ) / (2 : ℝ) ^ m ≤ 1 / Real.sqrt ((m / 2 : ℕ) + 1 : ℝ) := by
  have h1 : (Nat.choose m r : ℝ) ≤ (Nat.choose m (m / 2) : ℝ) := by exact_mod_cast choose_le_central m r
  -- For m = 2k: C(2k, k) / 4^k ≤ 1 / √(2k+1) ≤ 1 / √(k+1).
  -- For m = 2k + 1: C(2k+1, k) = (C(2k+2, k+1) / 2), so C(2k+1, k) / 2^(2k+1) = C(2k+2, k+1) / 4^(k+1) ≤ 1 / √(2k+3) ≤ 1 / √(k+1).
  set k := m / 2
  have hsq_bound : ((Nat.choose m k : ℝ) / (2 : ℝ) ^ m) ^ 2 * ((k : ℝ) + 1) ≤ 1 := by
    by_cases hm : m = 2 * k
    · rw [hm]
      have hnat := central_binom_sq_le k
      have hreal : ((Nat.choose (2 * k) k : ℝ) ^ 2) * (2 * (k : ℝ) + 1) ≤ ((4 : ℝ) ^ k) ^ 2 := by
        exact_mod_cast hnat
      have hpow : (2 : ℝ) ^ (2 * k) = (4 : ℝ) ^ k := by rw [pow_mul]; norm_num
      rw [hpow, div_pow]
      rw [div_mul_eq_mul_div, div_le_one (by positivity)]
      nlinarith [sq_nonneg (Nat.choose (2 * k) k : ℝ)]
    · have hm1 : m = 2 * k + 1 := by omega
      rw [hm1]
      have hhalf : 2 * Nat.choose (2 * k + 1) k = Nat.choose (2 * (k + 1)) (k + 1) := by
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.choose_succ_succ]
        have hsym : Nat.choose (2 * k + 1) (k + 1) = Nat.choose (2 * k + 1) k := by
          rw [← Nat.choose_symm (by omega : k + 1 ≤ 2 * k + 1)]; congr 1; omega
        rw [hsym]; omega
      have hnat := central_binom_sq_le (k + 1)
      have hreal : ((Nat.choose (2 * (k + 1)) (k + 1) : ℝ) ^ 2) * (2 * ((k + 1 : ℕ) : ℝ) + 1) ≤
          ((4 : ℝ) ^ (k + 1)) ^ 2 := by exact_mod_cast hnat
      have heq : (Nat.choose (2 * k + 1) k : ℝ) / (2 : ℝ) ^ (2 * k + 1) =
          (Nat.choose (2 * (k + 1)) (k + 1) : ℝ) / (4 : ℝ) ^ (k + 1) := by
        have hpow : (4 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ (2 * k + 1) := by
          rw [pow_succ, show (4 : ℝ) ^ k = (2 : ℝ) ^ (2 * k) by rw [pow_mul]; norm_num, pow_succ]; ring
        have hhalfR : (Nat.choose (2 * (k + 1)) (k + 1) : ℝ) = 2 * (Nat.choose (2 * k + 1) k : ℝ) := by
          exact_mod_cast hhalf.symm
        rw [hpow, hhalfR]; field_simp
      rw [heq, div_pow, div_mul_eq_mul_div, div_le_one (by positivity)]
      push_cast at hreal
      nlinarith [sq_nonneg (Nat.choose (2 * (k + 1)) (k + 1) : ℝ)]
  have hle_central : (Nat.choose m r : ℝ) / (2 : ℝ) ^ m ≤ (Nat.choose m k : ℝ) / (2 : ℝ) ^ m :=
    div_le_div_of_nonneg_right h1 (by positivity)
  refine le_trans hle_central ?_
  have hpos : 0 < Real.sqrt ((k : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
  rw [le_div_iff₀ hpos]
  have hsq : ((Nat.choose m k : ℝ) / (2 : ℝ) ^ m * Real.sqrt ((k : ℝ) + 1)) ^ 2 ≤ 1 ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), one_pow]
    exact hsq_bound
  nlinarith [mul_nonneg (div_nonneg (Nat.cast_nonneg (Nat.choose m k)) (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ m)) hpos.le]

/-! ## Section 2: `betaConv` Total Mass, Support, Parity, and Second Moment -/

/-- Support and parity of `ws.foldr betaConv δ_0`. -/
lemma betaConv_list_support_parity (ws : List ℕ) :
    let F := ws.foldr betaConv (fun D => if D = 0 then 1 else 0)
    (∀ D : ℤ, (ws.sum : ℤ) < |D| → F D = 0) ∧
    (∀ D : ℤ, (D - (ws.sum : ℤ)) % 2 ≠ 0 → F D = 0) := by
  induction ws with
  | nil =>
    refine ⟨fun D hD => ?_, fun D hD => ?_⟩
    · simp only [List.foldr_nil, List.sum_nil, Nat.cast_zero] at hD ⊢
      split_ifs with h
      · subst h; simp at hD
      · rfl
    · simp only [List.foldr_nil, List.sum_nil, Nat.cast_zero, sub_zero] at hD ⊢
      split_ifs with h
      · subst h; simp at hD
      · rfl
  | cons w ws ih =>
    obtain ⟨hsup, hpar⟩ := ih
    dsimp only [List.foldr_cons, List.sum_cons, betaConv]
    refine ⟨fun D hD => ?_, fun D hD => ?_⟩
    · refine Finset.sum_eq_zero fun j hj => ?_
      have hj_le : j ≤ w := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
      apply hsup
      have h1 : |D - (2 * (j : ℤ) - (w : ℤ))| ≥ |D| - |2 * (j : ℤ) - (w : ℤ)| := by
        have := abs_sub_abs_le_abs_sub D (2 * (j : ℤ) - (w : ℤ)); linarith
      have h2 : |2 * (j : ℤ) - (w : ℤ)| ≤ (w : ℤ) := by rw [abs_le]; omega
      have hrew : D + (w : ℤ) - 2 * (j : ℤ) = D - (2 * (j : ℤ) - (w : ℤ)) := by ring
      rw [hrew]; rw [Nat.cast_add] at hD; linarith
    · refine Finset.sum_eq_zero fun j _ => ?_
      apply hpar
      rw [Nat.cast_add] at hD; omega

/-- Exact total mass of `ws.foldr betaConv δ_0`: `∑ D ∈ Icc (-S) S, F D = (ws.map (· + 1)).prod`. -/
theorem betaConv_list_total_mass (ws : List ℕ) :
    let F := ws.foldr betaConv (fun D => if D = 0 then 1 else 0)
    ∑ D ∈ Finset.Icc (-(ws.sum : ℤ)) (ws.sum : ℤ), F D = (ws.map (· + 1)).prod := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
    dsimp only [List.foldr_cons, List.sum_cons, List.map_cons, List.prod_cons, betaConv]
    set F0 := ws.foldr betaConv (fun D => if D = 0 then 1 else 0)
    have hsup0 := (betaConv_list_support_parity ws).1
    rw [Finset.sum_comm]
    have hinner : ∀ j ∈ Finset.range (w + 1),
        ∑ D ∈ Finset.Icc (-((w + ws.sum : ℕ) : ℤ)) ((w + ws.sum : ℕ) : ℤ),
          F0 (D + (w : ℤ) - 2 * (j : ℤ)) = (ws.map (· + 1)).prod := by
      intro j hj
      have hj_le : j ≤ w := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
      set a : ℤ := 2 * (j : ℤ) - (w : ℤ)
      have hda : ∀ D : ℤ, D + (w : ℤ) - 2 * (j : ℤ) = D - a := fun D => by dsimp [a]; omega
      have ha_abs : |a| ≤ (w : ℤ) := by dsimp [a]; rw [abs_le]; omega
      have hbij : ∑ D ∈ Finset.Icc (-((w + ws.sum : ℕ) : ℤ)) ((w + ws.sum : ℕ) : ℤ), F0 (D + (w : ℤ) - 2 * (j : ℤ)) =
          ∑ x ∈ Finset.Icc (-((w + ws.sum : ℕ) : ℤ) - a) (((w + ws.sum : ℕ) : ℤ) - a), F0 x := by
        refine Finset.sum_bij (fun D _ => D - a) ?_ ?_ ?_ ?_
        · intro D hD; rcases Finset.mem_Icc.1 hD with ⟨h1, h2⟩; exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
        · intro D₁ _ D₂ _ heq; omega
        · intro x hx; rcases Finset.mem_Icc.1 hx with ⟨h1, h2⟩
          exact ⟨x + a, Finset.mem_Icc.2 ⟨by omega, by omega⟩, by omega⟩
        · intro D _; rw [hda]
      rw [hbij]
      have hsub : Finset.Icc (-(ws.sum : ℤ)) (ws.sum : ℤ) ⊆
          Finset.Icc (-((w + ws.sum : ℕ) : ℤ) - a) (((w + ws.sum : ℕ) : ℤ) - a) := by
        intro x hx; rcases Finset.mem_Icc.1 hx with ⟨h1, h2⟩
        rw [abs_le] at ha_abs; rw [Nat.cast_add]; exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
      rw [← Finset.sum_subset hsub]
      · exact ih
      · intro x _ hnot
        apply hsup0
        rw [Finset.mem_Icc] at hnot
        by_contra hle; push Not at hle; rw [abs_le] at hle; exact hnot hle
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_range, smul_eq_mul]; rfl

/-- Exact variance bound for `ws.foldr betaConv δ_0`:
`∑ D ∈ Icc (-S) S, D^2 * F D ≤ (∑ w ∈ ws, w^2) * tot`. -/
theorem betaConv_list_second_moment_le (ws : List ℕ) :
    let F := ws.foldr betaConv (fun D => if D = 0 then 1 else 0)
    ∑ D ∈ Finset.Icc (-(ws.sum : ℤ)) (ws.sum : ℤ), (D : ℝ) ^ 2 * (F D : ℝ) ≤
      (((ws.map (fun (w : ℕ) => w ^ 2)).sum : ℕ) : ℝ) * (((ws.map (fun (w : ℕ) => w + 1)).prod : ℕ) : ℝ) := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
    dsimp only [List.foldr_cons, List.sum_cons, List.map_cons, List.prod_cons, betaConv]
    set F0 := ws.foldr betaConv (fun D => if D = 0 then 1 else 0)
    have hsup0 := (betaConv_list_support_parity ws).1
    have hpeak0 : Peaked F0 := peaked_betaConv_list ws
    have htot0 : ∑ x ∈ Finset.Icc (-(ws.sum : ℤ)) (ws.sum : ℤ), (F0 x : ℝ) = (((ws.map (fun (w : ℕ) => w + 1)).prod : ℕ) : ℝ) := by
      exact_mod_cast betaConv_list_total_mass ws
    -- Mean of F0 is 0 by symmetry F0(-x) = F0(x)
    have hmean0 : ∑ x ∈ Finset.Icc (-(ws.sum : ℤ)) (ws.sum : ℤ), (x : ℝ) * (F0 x : ℝ) = 0 := by
      have hneg : ∑ x ∈ Finset.Icc (-(ws.sum : ℤ)) (ws.sum : ℤ), (x : ℝ) * (F0 x : ℝ) =
          ∑ x ∈ Finset.Icc (-(ws.sum : ℤ)) (ws.sum : ℤ), (-(x : ℝ)) * (F0 x : ℝ) := by
        refine Finset.sum_bij (fun x _ => -x) ?_ ?_ ?_ ?_
        · intro x hx; rcases Finset.mem_Icc.1 hx with ⟨h1, h2⟩; exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
        · intro x₁ _ x₂ _ heq; omega
        · intro y hy; rcases Finset.mem_Icc.1 hy with ⟨h1, h2⟩
          exact ⟨-y, Finset.mem_Icc.2 ⟨by omega, by omega⟩, by omega⟩
        · intro x _; rw [hpeak0.1 x]; push_cast; ring
      have hneg2 : ∑ x ∈ Finset.Icc (-(ws.sum : ℤ)) (ws.sum : ℤ), (-(x : ℝ)) * (F0 x : ℝ) =
          -(∑ x ∈ Finset.Icc (-(ws.sum : ℤ)) (ws.sum : ℤ), (x : ℝ) * (F0 x : ℝ)) := by
        rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun x _ => by ring
      linarith
    -- Pull the inner sum over j outside
    have hswap : ∑ D ∈ Finset.Icc (-((w + ws.sum : ℕ) : ℤ)) ((w + ws.sum : ℕ) : ℤ),
          (D : ℝ) ^ 2 * ((∑ j ∈ Finset.range (w + 1), F0 (D + (w : ℤ) - 2 * (j : ℤ)) : ℕ) : ℝ) =
        ∑ j ∈ Finset.range (w + 1),
          ∑ D ∈ Finset.Icc (-((w + ws.sum : ℕ) : ℤ)) ((w + ws.sum : ℕ) : ℤ),
            (D : ℝ) ^ 2 * (F0 (D + (w : ℤ) - 2 * (j : ℤ)) : ℝ) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun D _ => ?_
      push_cast; rw [Finset.mul_sum]
    rw [hswap]
    have hinner : ∀ j ∈ Finset.range (w + 1),
        ∑ D ∈ Finset.Icc (-((w + ws.sum : ℕ) : ℤ)) ((w + ws.sum : ℕ) : ℤ),
          (D : ℝ) ^ 2 * (F0 (D + (w : ℤ) - 2 * (j : ℤ)) : ℝ) =
        (∑ x ∈ Finset.Icc (-(ws.sum : ℤ)) (ws.sum : ℤ), (x : ℝ) ^ 2 * (F0 x : ℝ)) +
        ((2 * (j : ℤ) - (w : ℤ) : ℤ) : ℝ) ^ 2 * (((ws.map (fun (w : ℕ) => w + 1)).prod : ℕ) : ℝ) := by
      intro j hj
      have hj_le : j ≤ w := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
      set a : ℤ := 2 * (j : ℤ) - (w : ℤ)
      have hda : ∀ D : ℤ, D + (w : ℤ) - 2 * (j : ℤ) = D - a := fun D => by dsimp [a]; omega
      have ha_abs : |a| ≤ (w : ℤ) := by dsimp [a]; rw [abs_le]; omega
      have hbij : ∑ D ∈ Finset.Icc (-((w + ws.sum : ℕ) : ℤ)) ((w + ws.sum : ℕ) : ℤ),
            (D : ℝ) ^ 2 * (F0 (D + (w : ℤ) - 2 * (j : ℤ)) : ℝ) =
          ∑ x ∈ Finset.Icc (-((w + ws.sum : ℕ) : ℤ) - a) (((w + ws.sum : ℕ) : ℤ) - a),
            ((x + a : ℤ) : ℝ) ^ 2 * (F0 x : ℝ) := by
        refine Finset.sum_bij (fun D _ => D - a) ?_ ?_ ?_ ?_
        · intro D hD; rcases Finset.mem_Icc.1 hD with ⟨h1, h2⟩; exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
        · intro D₁ _ D₂ _ heq; omega
        · intro x hx; rcases Finset.mem_Icc.1 hx with ⟨h1, h2⟩
          exact ⟨x + a, Finset.mem_Icc.2 ⟨by omega, by omega⟩, by omega⟩
        · intro D _; rw [hda]; congr 2; ring
      rw [hbij]
      have hsub : Finset.Icc (-(ws.sum : ℤ)) (ws.sum : ℤ) ⊆
          Finset.Icc (-((w + ws.sum : ℕ) : ℤ) - a) (((w + ws.sum : ℕ) : ℤ) - a) := by
        intro x hx; rcases Finset.mem_Icc.1 hx with ⟨h1, h2⟩
        rw [abs_le] at ha_abs; rw [Nat.cast_add]; exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
      rw [← Finset.sum_subset hsub]
      · have hexp : ∀ x ∈ Finset.Icc (-(ws.sum : ℤ)) (ws.sum : ℤ),
            ((x + a : ℤ) : ℝ) ^ 2 * (F0 x : ℝ) =
            (x : ℝ) ^ 2 * (F0 x : ℝ) + 2 * (a : ℝ) * ((x : ℝ) * (F0 x : ℝ)) + (a : ℝ) ^ 2 * (F0 x : ℝ) := by
          intro x _; push_cast; ring
        rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_add_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum, hmean0, htot0, mul_zero, add_zero]
      · intro x _ hnot
        have h0 : F0 x = 0 := hsup0 x (by
          rw [Finset.mem_Icc] at hnot; by_contra hle; push Not at hle; rw [abs_le] at hle; exact hnot hle)
        rw [h0, Nat.cast_zero, mul_zero]
    rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, ← Finset.sum_mul]
    have hstep_sq : ∑ j ∈ Finset.range (w + 1), ((2 * (j : ℤ) - (w : ℤ) : ℤ) : ℝ) ^ 2 ≤
        ((w + 1 : ℕ) : ℝ) * ((w : ℝ) ^ 2) := by
      calc ∑ j ∈ Finset.range (w + 1), ((2 * (j : ℤ) - (w : ℤ) : ℤ) : ℝ) ^ 2
          ≤ ∑ _j ∈ Finset.range (w + 1), ((w : ℝ) ^ 2) := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hj_le : j ≤ w := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
            have habs : |((2 * (j : ℤ) - (w : ℤ) : ℤ) : ℝ)| ≤ (w : ℝ) := by
              rw [abs_le]; constructor <;> push_cast <;> linarith [show (j : ℝ) ≤ (w : ℝ) by exact_mod_cast hj_le,
                show (0 : ℝ) ≤ (j : ℝ) by positivity]
            nlinarith [sq_abs ((2 * (j : ℤ) - (w : ℤ) : ℤ) : ℝ), abs_nonneg ((2 * (j : ℤ) - (w : ℤ) : ℤ) : ℝ)]
        _ = ((w + 1 : ℕ) : ℝ) * ((w : ℝ) ^ 2) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have h1 := mul_le_mul_of_nonneg_left ih (by positivity : (0 : ℝ) ≤ ((w + 1 : ℕ) : ℝ))
    have h2 := mul_le_mul_of_nonneg_right hstep_sq (by positivity : (0 : ℝ) ≤ (((ws.map (fun (w : ℕ) => w + 1)).prod : ℕ) : ℝ))
    simp only [List.map_cons, List.sum_cons, List.prod_cons, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one] at h1 h2 ⊢; linarith
/-! ## Part 2: Anti-concentration and Chebyshev peaked lower bound for `betaConv` -/

lemma betaConv_comm (w₁ w₂ : ℕ) (F : ℤ → ℕ) (x : ℤ) :
    betaConv w₂ (betaConv w₁ F) x = betaConv w₁ (betaConv w₂ F) x := by
  unfold betaConv
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  congr 1; omega

lemma betaConv_replicate_one_eq (m : ℕ) (x : ℤ) :
    (List.replicate m 1).foldr betaConv (fun D => if D = 0 then 1 else 0) x =
      if |x| ≤ (m : ℤ) ∧ (x + (m : ℤ)) % 2 = 0 then
        Nat.choose m ((x + (m : ℤ)) / 2).toNat
      else 0 := by
  induction m generalizing x with
  | zero =>
    simp only [List.replicate_zero, List.foldr_nil, Nat.cast_zero, add_zero]
    by_cases hx : x = 0
    · subst hx; simp
    · have hnot : ¬ (|x| ≤ 0 ∧ x % 2 = 0) := by
        intro ⟨h1, _⟩; exact hx (abs_nonpos_iff.1 h1)
      simp [hx]
  | succ m ih =>
    simp only [List.replicate_succ, List.foldr_cons, betaConv, Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add, Nat.cast_zero, mul_zero, sub_zero, Nat.cast_one, mul_one]
    rw [ih (x + 1), ih (x + 1 - 2)]
    by_cases hcond : |x| ≤ ((m + 1 : ℕ) : ℤ) ∧ (x + ((m + 1 : ℕ) : ℤ)) % 2 = 0
    · simp only [hcond, and_self, ↓reduceIte]
      rcases hcond with ⟨habs, heven⟩
      rw [abs_le] at habs
      set k : ℕ := ((x + ((m + 1 : ℕ) : ℤ)) / 2).toNat
      have hk_eq : (2 : ℤ) * (k : ℤ) = x + (m : ℤ) + 1 := by
        have hnn : 0 ≤ (x + ((m + 1 : ℕ) : ℤ)) / 2 := by rw [Nat.cast_succ]; omega
        have h1 : (k : ℤ) = (x + ((m + 1 : ℕ) : ℤ)) / 2 := Int.toNat_of_nonneg hnn
        rw [Nat.cast_succ] at h1 heven; omega
      have hk_le : k ≤ m + 1 := by omega
      have hterm1 : (if |x + 1| ≤ (m : ℤ) ∧ (x + 1 + (m : ℤ)) % 2 = 0 then
          Nat.choose m ((x + 1 + (m : ℤ)) / 2).toNat else 0) = Nat.choose m k := by
        by_cases h1 : k ≤ m
        · have hc1 : |x + 1| ≤ (m : ℤ) ∧ (x + 1 + (m : ℤ)) % 2 = 0 := by
            rw [abs_le]; constructor <;> omega
          simp only [hc1, and_self, ↓reduceIte]
          congr 1; omega
        · have hkm : k = m + 1 := by omega
          have hc1 : ¬ (|x + 1| ≤ (m : ℤ) ∧ (x + 1 + (m : ℤ)) % 2 = 0) := by
            intro ⟨h, _⟩; rw [abs_le] at h; omega
          simp only [hc1, ↓reduceIte]; rw [ hkm, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self m)]
      have hterm2 : (if |x + 1 - 2| ≤ (m : ℤ) ∧ (x + 1 - 2 + (m : ℤ)) % 2 = 0 then
          Nat.choose m ((x + 1 - 2 + (m : ℤ)) / 2).toNat else 0) =
          if k = 0 then 0 else Nat.choose m (k - 1) := by
        by_cases hk0 : k = 0
        · have hc2 : ¬ (|x + 1 - 2| ≤ (m : ℤ) ∧ (x + 1 - 2 + (m : ℤ)) % 2 = 0) := by
            intro ⟨h, _⟩; rw [abs_le] at h; omega
          simp only [hc2, hk0, ↓reduceIte]
        · have hc2 : |x + 1 - 2| ≤ (m : ℤ) ∧ (x + 1 - 2 + (m : ℤ)) % 2 = 0 := by
            rw [abs_le]; constructor <;> omega
          simp only [hc2, and_self, hk0, ↓reduceIte]
          congr 1; omega
      rw [hterm1, hterm2]
      cases k with
      | zero => simp
      | succ k' => simp [Nat.choose_succ_succ, add_comm]
    · simp only [hcond, ↓reduceIte]
      have h1 : ¬ (|x + 1| ≤ (m : ℤ) ∧ (x + 1 + (m : ℤ)) % 2 = 0) := by
        intro ⟨ha, he⟩; apply hcond; rw [abs_le] at ha ⊢; rw [Nat.cast_succ]; constructor <;> omega
      have h2 : ¬ (|x + 1 - 2| ≤ (m : ℤ) ∧ (x + 1 - 2 + (m : ℤ)) % 2 = 0) := by
        intro ⟨ha, he⟩; apply hcond; rw [abs_le] at ha ⊢; rw [Nat.cast_succ]; constructor <;> omega
      simp only [h1, h2, ↓reduceIte, add_zero]

noncomputable def centralProb (j : ℕ) : ℝ := (Nat.choose j (j / 2) : ℝ) / (2 : ℝ) ^ j

lemma centralProb_le_one (j : ℕ) : centralProb j ≤ 1 := by
  unfold centralProb
  rw [div_le_one (by positivity)]
  exact_mod_cast (by
    calc Nat.choose j (j / 2) ≤ ∑ r ∈ Finset.range (j + 1), Nat.choose j r :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (by omega))
      _ = 2 ^ j := Nat.sum_range_choose j)

lemma centralProb_anti (j : ℕ) : centralProb (j + 1) ≤ centralProb j := by
  unfold centralProb
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : Nat.choose (j + 1) ((j + 1) / 2) ≤ 2 * Nat.choose j (j / 2) := by
    have hsplit : Nat.choose (j + 1) ((j + 1) / 2) =
        (if (j + 1) / 2 = 0 then 0 else Nat.choose j ((j + 1) / 2 - 1)) +
        Nat.choose j ((j + 1) / 2) := by
      cases h : (j + 1) / 2 with
      | zero => simp
      | succ k => simp [Nat.choose_succ_succ]
    rw [hsplit]
    have ha : (if (j + 1) / 2 = 0 then 0 else Nat.choose j ((j + 1) / 2 - 1)) ≤ Nat.choose j (j / 2) := by
      split_ifs
      · exact Nat.zero_le _
      · exact choose_le_central j _
    have hb : Nat.choose j ((j + 1) / 2) ≤ Nat.choose j (j / 2) := choose_le_central j _
    omega
  have h1r : (Nat.choose (j + 1) ((j + 1) / 2) : ℝ) ≤ 2 * (Nat.choose j (j / 2) : ℝ) := by
    exact_mod_cast h1
  have hpow : (2 : ℝ) ^ (j + 1) = 2 * (2 : ℝ) ^ j := by ring
  rw [hpow]; nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) j]

lemma centralProb_le_inv_sqrt (j : ℕ) :
    centralProb j ≤ 1 / Real.sqrt (((j / 2 : ℕ) : ℝ) + 1) := by
  unfold centralProb
  exact choose_div_two_pow_le j (j / 2)
noncomputable def binomWeight (m j : ℕ) : ℝ :=
  (Nat.choose m j : ℝ) * ((2 : ℝ) / 3) ^ j * ((1 : ℝ) / 3) ^ (m - j)

lemma binomWeight_nonneg (m j : ℕ) : 0 ≤ binomWeight m j := by
  unfold binomWeight; positivity

lemma binomWeight_step (m : ℕ) (f : ℕ → ℝ) :
    ∑ j ∈ Finset.range (m + 2), binomWeight (m + 1) j * f j =
    ∑ j ∈ Finset.range (m + 1), binomWeight m j * ((2 / 3 : ℝ) * f (j + 1) + (1 / 3 : ℝ) * f j) := by
  have h1 : ∑ j ∈ Finset.range (m + 1), binomWeight m j * ((2 / 3 : ℝ) * f (j + 1) + (1 / 3 : ℝ) * f j) =
      (∑ j ∈ Finset.range (m + 1), binomWeight m j * ((2 / 3 : ℝ) * f (j + 1))) +
      (∑ j ∈ Finset.range (m + 1), binomWeight m j * ((1 / 3 : ℝ) * f j)) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ => by ring
  rw [h1]
  have hA : ∑ j ∈ Finset.range (m + 1), binomWeight m j * ((2 / 3 : ℝ) * f (j + 1)) =
      ∑ j ∈ Finset.range (m + 2),
        (if j = 0 then 0 else (Nat.choose m (j - 1) : ℝ) * ((2 : ℝ) / 3) ^ j * ((1 : ℝ) / 3) ^ (m + 1 - j) * f j) := by
    conv_rhs => rw [Finset.sum_range_succ']; simp only [↓reduceIte, add_zero]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj_le : j ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have hsub : m + 1 - (j + 1) = m - j := by omega
    rw [hsub]; unfold binomWeight; ring
  have hB : ∑ j ∈ Finset.range (m + 1), binomWeight m j * ((1 / 3 : ℝ) * f j) =
      ∑ j ∈ Finset.range (m + 2),
        (if j = m + 1 then 0 else (Nat.choose m j : ℝ) * ((2 : ℝ) / 3) ^ j * ((1 : ℝ) / 3) ^ (m + 1 - j) * f j) := by
    conv_rhs => rw [Finset.sum_range_succ]; simp only [↓reduceIte, add_zero]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj_le : j ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    have hne : j ≠ m + 1 := by omega
    simp only [hne, ↓reduceIte]
    have hpow : ((1 : ℝ) / 3) ^ (m + 1 - j) = ((1 : ℝ) / 3) ^ (m - j) * ((1 : ℝ) / 3) := by
      have : m + 1 - j = (m - j) + 1 := by omega
      rw [this, pow_succ]
    rw [hpow]; unfold binomWeight; ring
  rw [hA, hB, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj_le : j ≤ m + 1 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  unfold binomWeight
  cases j with
  | zero =>
    simp only [↓reduceIte, Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one,
      Nat.sub_zero, zero_add]
    have : (0 : ℕ) ≠ m + 1 := by omega
    simp only [this, ↓reduceIte, one_mul]
  | succ k =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    by_cases hkm : k = m
    · subst hkm
      simp only [↓reduceIte, Nat.choose_self, Nat.cast_one, Nat.sub_self, pow_zero, mul_one, add_zero]
    · have hne : k + 1 ≠ m + 1 := by omega
      simp only [hne, ↓reduceIte, Nat.choose_succ_succ, Nat.cast_add]
      ring

lemma binomWeight_sum_one (m : ℕ) :
    ∑ j ∈ Finset.range (m + 1), binomWeight m j = 1 := by
  induction m with
  | zero => simp [binomWeight]
  | succ m ih =>
    have h := binomWeight_step m (fun _ => 1)
    simp only [mul_one] at h
    rw [h]
    have : ∑ j ∈ Finset.range (m + 1), binomWeight m j * ((2 / 3 : ℝ) + (1 / 3 : ℝ)) =
        ∑ j ∈ Finset.range (m + 1), binomWeight m j := by
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [this, ih]

lemma binomWeight_var (m : ℕ) :
    ∑ j ∈ Finset.range (m + 1), binomWeight m j * ((j : ℝ) - (2 / 3 : ℝ) * (m : ℝ)) ^ 2 =
      (2 / 9 : ℝ) * (m : ℝ) := by
  induction m with
  | zero => simp [binomWeight]
  | succ m ih =>
    rw [binomWeight_step m (fun j => ((j : ℝ) - (2 / 3 : ℝ) * ((m + 1 : ℕ) : ℝ)) ^ 2)]
    have hrew : ∑ j ∈ Finset.range (m + 1), binomWeight m j *
          ((2 / 3 : ℝ) * (((j + 1 : ℕ) : ℝ) - (2 / 3 : ℝ) * ((m + 1 : ℕ) : ℝ)) ^ 2 +
           (1 / 3 : ℝ) * ((j : ℝ) - (2 / 3 : ℝ) * ((m + 1 : ℕ) : ℝ)) ^ 2) =
        (∑ j ∈ Finset.range (m + 1), binomWeight m j * ((j : ℝ) - (2 / 3 : ℝ) * (m : ℝ)) ^ 2) +
        (2 / 9 : ℝ) * (∑ j ∈ Finset.range (m + 1), binomWeight m j) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_; push_cast; ring
    rw [hrew, ih, binomWeight_sum_one]; push_cast; ring
lemma betaConv_split_odd (r : ℕ) (F : ℤ → ℕ) (x : ℤ) :
    betaConv (2 * r + 1) F x =
      ∑ i ∈ Finset.range (r + 1), betaConv 1 F (x + (2 * r : ℤ) - 4 * (i : ℤ)) := by
  unfold betaConv
  have h1 : ∀ i : ℕ, ∑ j ∈ Finset.range 2, F (x + (2 * r : ℤ) - 4 * (i : ℤ) + (1 : ℕ) - 2 * (j : ℤ)) =
      F (x + ((2 * r + 1 : ℕ) : ℤ) - 2 * ((2 * i : ℕ) : ℤ)) +
      F (x + ((2 * r + 1 : ℕ) : ℤ) - 2 * ((2 * i + 1 : ℕ) : ℤ)) := by
    intro i
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    congr 1 <;> congr 1 <;> push_cast <;> omega
  simp_rw [h1]
  clear h1
  induction r generalizing x with
  | zero => simp [Finset.sum_range_succ]
  | succ r ih =>
    have h2 : 2 * (r + 1) + 1 + 1 = (2 * r + 1 + 1) + 2 := by omega
    rw [h2, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ (n := r + 1)]
    have hshift : ∑ j ∈ Finset.range (2 * r + 1 + 1),
        F (x + ((2 * (r + 1) + 1 : ℕ) : ℤ) - 2 * (j : ℤ)) =
        ∑ i ∈ Finset.range (r + 1),
          (F (x + ((2 * (r + 1) + 1 : ℕ) : ℤ) - 2 * ((2 * i : ℕ) : ℤ)) +
           F (x + ((2 * (r + 1) + 1 : ℕ) : ℤ) - 2 * ((2 * i + 1 : ℕ) : ℤ))) := by
      have := ih (x + 2)
      have heqL : ∑ j ∈ Finset.range (2 * r + 1 + 1),
          F (x + ((2 * (r + 1) + 1 : ℕ) : ℤ) - 2 * (j : ℤ)) =
          ∑ j ∈ Finset.range (2 * r + 1 + 1),
          F (x + 2 + ((2 * r + 1 : ℕ) : ℤ) - 2 * (j : ℤ)) := by
        refine Finset.sum_congr rfl fun j _ => ?_; congr 1; push_cast; omega
      have heqR : ∑ i ∈ Finset.range (r + 1),
          (F (x + 2 + ((2 * r + 1 : ℕ) : ℤ) - 2 * ((2 * i : ℕ) : ℤ)) +
           F (x + 2 + ((2 * r + 1 : ℕ) : ℤ) - 2 * ((2 * i + 1 : ℕ) : ℤ))) =
          ∑ i ∈ Finset.range (r + 1),
          (F (x + ((2 * (r + 1) + 1 : ℕ) : ℤ) - 2 * ((2 * i : ℕ) : ℤ)) +
           F (x + ((2 * (r + 1) + 1 : ℕ) : ℤ) - 2 * ((2 * i + 1 : ℕ) : ℤ))) := by
        refine Finset.sum_congr rfl fun i _ => ?_; congr 1 <;> congr 1 <;> push_cast <;> omega
      rw [heqL, this, heqR]
    rw [hshift, add_assoc]
    simp only [show 2 * (r + 1) = 2 * r + 2 by omega]

lemma betaConv_split_even (r : ℕ) (F : ℤ → ℕ) (x : ℤ) :
    betaConv (2 * r) F x =
      (∑ i ∈ Finset.range r, betaConv 1 F (x + (2 * r - 1 : ℤ) - 4 * (i : ℤ))) +
      F (x - (2 * r : ℤ)) := by
  cases r with
  | zero => simp [betaConv]
  | succ r' =>
    unfold betaConv
    have h1 : 2 * (r' + 1) + 1 = (2 * r' + 1 + 1) + 1 := by omega
    rw [h1, Finset.sum_range_succ]
    congr 1
    · have hodd := betaConv_split_odd r' F (x + 1)
      unfold betaConv at hodd
      have hL : ∑ j ∈ Finset.range (2 * r' + 1 + 1), F (x + ((2 * (r' + 1) : ℕ) : ℤ) - 2 * (j : ℤ)) =
          ∑ j ∈ Finset.range (2 * r' + 1 + 1), F (x + 1 + ((2 * r' + 1 : ℕ) : ℤ) - 2 * (j : ℤ)) := by
        refine Finset.sum_congr rfl fun j _ => ?_; congr 1; push_cast; omega
      rw [hL, hodd]
      refine Finset.sum_congr rfl fun i _ => ?_
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1; push_cast; omega
    · congr 1; push_cast; omega

lemma betaConv_list_binom_mix (ws : List ℕ) :
    ∀ (k : ℕ) (x : ℤ),
      let F := (List.replicate k 1 ++ ws).foldr betaConv (fun D => if D = 0 then 1 else 0)
      let tot := (ws.map (fun (w : ℕ) => w + 1)).prod
      let m := (ws.filter (fun (w : ℕ) => decide (1 ≤ w))).length
      (F x : ℝ) / ((2 : ℝ) ^ k * (tot : ℝ)) ≤
        ∑ j ∈ Finset.range (m + 1), binomWeight m j * centralProb (k + j) := by
  induction ws with
  | nil =>
    intro k x
    simp only [List.append_nil, List.map_nil, List.prod_nil, List.filter_nil, List.length_nil,
      Nat.cast_one, mul_one, zero_add, Finset.range_one, Finset.sum_singleton, binomWeight,
      Nat.choose_zero_right, pow_zero, Nat.sub_zero, one_mul, add_zero]
    rw [betaConv_replicate_one_eq]
    split_ifs
    · unfold centralProb
      gcongr; exact_mod_cast choose_le_central k _
    · simp only [Nat.cast_zero, zero_div]; unfold centralProb; positivity
  | cons w ws ih =>
    intro k x
    have htot_pos : (0 : ℝ) < (((ws.map (fun (u : ℕ) => u + 1)).prod : ℕ) : ℝ) := by
      have : 0 < (ws.map (fun (u : ℕ) => u + 1)).prod := by
        apply List.prod_pos; intro a ha; rcases List.mem_map.1 ha with ⟨u, _, rfl⟩; omega
      exact_mod_cast this
    -- Commute `w` out to the front of `replicate k 1`
    have hcomm : ∀ (F0 : ℤ → ℕ) (k : ℕ) (y : ℤ),
        (List.replicate k 1).foldr betaConv (betaConv w F0) y =
        betaConv w ((List.replicate k 1).foldr betaConv F0) y := by
      intro F0 k
      induction k with
      | zero => intro y; rfl
      | succ k' ihk =>
        intro y
        simp only [List.replicate_succ, List.foldr_cons]
        have hstep : betaConv 1 ((List.replicate k' 1).foldr betaConv (betaConv w F0)) y =
            betaConv 1 (betaConv w ((List.replicate k' 1).foldr betaConv F0)) y := by
          unfold betaConv; refine Finset.sum_congr rfl fun j _ => ihk _
        rw [hstep, betaConv_comm]
    have hfold : ((List.replicate k 1 ++ w :: ws).foldr betaConv (fun D => if D = 0 then 1 else 0)) x =
        betaConv w ((List.replicate k 1 ++ ws).foldr betaConv (fun D => if D = 0 then 1 else 0)) x := by
      rw [List.foldr_append, List.foldr_cons, hcomm, ← List.foldr_append]
    set Fk := (List.replicate k 1 ++ ws).foldr betaConv (fun D => if D = 0 then 1 else 0)
    set tot0 := (ws.map (fun (u : ℕ) => u + 1)).prod
    set m0 := (ws.filter (fun (u : ℕ) => decide (1 ≤ u))).length
    by_cases hw0 : w = 0
    · subst hw0
      dsimp only
      rw [hfold]
      simp only [betaConv, zero_add, Finset.range_one, Finset.sum_singleton, Nat.cast_zero,
        mul_zero, sub_zero, add_zero, List.map_cons, List.prod_cons, one_mul, List.filter_cons,
        show decide (1 ≤ 0) = false by decide, Bool.false_eq_true, ↓reduceIte]
      exact ih k x
    · have hw1 : 1 ≤ w := by omega
      dsimp only
      rw [hfold]
      simp only [List.map_cons, List.prod_cons, List.filter_cons,
        show decide (1 ≤ w) = true by simp [hw1], ↓reduceIte, List.length_cons, Nat.cast_mul]
      rw [binomWeight_step m0 (fun j => centralProb (k + j))]
      have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      have hwpos : (0 : ℝ) < ((w + 1 : ℕ) : ℝ) := by positivity
      rcases Nat.even_or_odd' w with ⟨r, rfl | rfl⟩
      · -- Even `w = 2 * r`, `r ≥ 1`
        have hr1 : 1 ≤ r := by omega
        rw [betaConv_split_even r Fk x, Nat.cast_add, Nat.cast_sum]
        have hstep1 : ∀ i ∈ Finset.range r,
            ((betaConv 1 Fk (x + (2 * r - 1 : ℤ) - 4 * (i : ℤ)) : ℕ) : ℝ) /
              ((2 : ℝ) ^ (k + 1) * (tot0 : ℝ)) ≤
            ∑ j ∈ Finset.range (m0 + 1), binomWeight m0 j * centralProb (k + 1 + j) := by
          intro i _
          have h := ih (k + 1) (x + (2 * r - 1 : ℤ) - 4 * (i : ℤ))
          simpa [Fk, List.replicate_succ, List.cons_append, List.foldr_cons] using h
        have hsum1 : (∑ i ∈ Finset.range r,
            ((betaConv 1 Fk (x + (2 * r - 1 : ℤ) - 4 * (i : ℤ)) : ℕ) : ℝ)) ≤
            (r : ℝ) * ((2 : ℝ) ^ (k + 1) * (tot0 : ℝ)) *
              (∑ j ∈ Finset.range (m0 + 1), binomWeight m0 j * centralProb (k + 1 + j)) := by
          calc ∑ i ∈ Finset.range r, ((betaConv 1 Fk (x + (2 * r - 1 : ℤ) - 4 * (i : ℤ)) : ℕ) : ℝ)
              ≤ ∑ _i ∈ Finset.range r, (((2 : ℝ) ^ (k + 1) * (tot0 : ℝ)) *
                  (∑ j ∈ Finset.range (m0 + 1), binomWeight m0 j * centralProb (k + 1 + j))) := by
                refine Finset.sum_le_sum fun i hi => ?_
                have := hstep1 i hi
                rw [div_le_iff₀ (by positivity)] at this; linarith
            _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
        have hrem : (Fk (x - (2 * r : ℤ)) : ℝ) ≤
            ((2 : ℝ) ^ k * (tot0 : ℝ)) *
              (∑ j ∈ Finset.range (m0 + 1), binomWeight m0 j * centralProb (k + j)) := by
          have := ih k (x - (2 * r : ℤ))
          rw [div_le_iff₀ (by positivity)] at this; linarith
        have hcomb : ((∑ i ∈ Finset.range r,
              ((betaConv 1 Fk (x + (2 * r - 1 : ℤ) - 4 * (i : ℤ)) : ℕ) : ℝ)) +
              (Fk (x - (2 * r : ℤ)) : ℝ)) /
              ((2 : ℝ) ^ k * (((2 * r + 1 : ℕ) : ℝ) * (tot0 : ℝ))) ≤
            ∑ j ∈ Finset.range (m0 + 1), binomWeight m0 j *
              ((2 * (r : ℝ) / (2 * (r : ℝ) + 1)) * centralProb (k + 1 + j) +
               (1 / (2 * (r : ℝ) + 1)) * centralProb (k + j)) := by
          rw [div_le_iff₀ (by positivity)]
          have hrew : (∑ j ∈ Finset.range (m0 + 1), binomWeight m0 j *
              ((2 * (r : ℝ) / (2 * (r : ℝ) + 1)) * centralProb (k + 1 + j) +
               (1 / (2 * (r : ℝ) + 1)) * centralProb (k + j))) *
              ((2 : ℝ) ^ k * (((2 * r + 1 : ℕ) : ℝ) * (tot0 : ℝ))) =
            (r : ℝ) * ((2 : ℝ) ^ (k + 1) * (tot0 : ℝ)) *
              (∑ j ∈ Finset.range (m0 + 1), binomWeight m0 j * centralProb (k + 1 + j)) +
            ((2 : ℝ) ^ k * (tot0 : ℝ)) *
              (∑ j ∈ Finset.range (m0 + 1), binomWeight m0 j * centralProb (k + j)) := by
            have h2r1 : ((2 * r + 1 : ℕ) : ℝ) = 2 * (r : ℝ) + 1 := by push_cast; ring
            have hne : (2 * (r : ℝ) + 1) ≠ 0 := by positivity
            rw [h2r1, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ => ?_
            field_simp [hne]; ring
          rw [hrew]; linarith
        refine le_trans hcomb (Finset.sum_le_sum fun j _ => ?_)
        refine mul_le_mul_of_nonneg_left ?_ (binomWeight_nonneg m0 j)
        have hanti : centralProb (k + (j + 1)) ≤ centralProb (k + j) := by
          have : k + (j + 1) = (k + j) + 1 := by omega
          rw [this]; exact centralProb_anti (k + j)
        have hidx : k + 1 + j = k + (j + 1) := by omega
        rw [hidx]
        have hr_real : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
        have h2r_pos : (0 : ℝ) < 2 * (r : ℝ) + 1 := by positivity
        have hfrac : (2 / 3 : ℝ) ≤ 2 * (r : ℝ) / (2 * (r : ℝ) + 1) := by
          rw [div_le_div_iff₀ (by norm_num) h2r_pos]; linarith
        have hsum_one : 2 * (r : ℝ) / (2 * (r : ℝ) + 1) + 1 / (2 * (r : ℝ) + 1) = 1 := by
          field_simp [h2r_pos.ne']
        have h1r : 1 / (2 * (r : ℝ) + 1) = 1 - 2 * (r : ℝ) / (2 * (r : ℝ) + 1) := by linarith
        rw [h1r]; nlinarith [mul_nonneg (sub_nonneg.2 hfrac) (sub_nonneg.2 hanti)]
      · -- Odd `w = 2 * r + 1`
        rw [betaConv_split_odd r Fk x, Nat.cast_sum]
        have hstep1 : ∀ i ∈ Finset.range (r + 1),
            ((betaConv 1 Fk (x + (2 * r : ℤ) - 4 * (i : ℤ)) : ℕ) : ℝ) /
              ((2 : ℝ) ^ (k + 1) * (tot0 : ℝ)) ≤
            ∑ j ∈ Finset.range (m0 + 1), binomWeight m0 j * centralProb (k + 1 + j) := by
          intro i _
          have h := ih (k + 1) (x + (2 * r : ℤ) - 4 * (i : ℤ))
          simpa [Fk, List.replicate_succ, List.cons_append, List.foldr_cons] using h
        have hcomb : (∑ i ∈ Finset.range (r + 1),
              ((betaConv 1 Fk (x + (2 * r : ℤ) - 4 * (i : ℤ)) : ℕ) : ℝ)) /
              ((2 : ℝ) ^ k * (((2 * r + 1 + 1 : ℕ) : ℝ) * (tot0 : ℝ))) ≤
            ∑ j ∈ Finset.range (m0 + 1), binomWeight m0 j * centralProb (k + 1 + j) := by
          rw [div_le_iff₀ (by positivity)]
          calc ∑ i ∈ Finset.range (r + 1),
                ((betaConv 1 Fk (x + (2 * r : ℤ) - 4 * (i : ℤ)) : ℕ) : ℝ)
              ≤ ∑ _i ∈ Finset.range (r + 1), (((2 : ℝ) ^ (k + 1) * (tot0 : ℝ)) *
                  (∑ j ∈ Finset.range (m0 + 1), binomWeight m0 j * centralProb (k + 1 + j))) := by
                refine Finset.sum_le_sum fun i hi => ?_
                have := hstep1 i hi
                rw [div_le_iff₀ (by positivity)] at this; linarith
            _ = (∑ j ∈ Finset.range (m0 + 1), binomWeight m0 j * centralProb (k + 1 + j)) *
                ((2 : ℝ) ^ k * (((2 * r + 1 + 1 : ℕ) : ℝ) * (tot0 : ℝ))) := by
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
        refine le_trans hcomb (Finset.sum_le_sum fun j _ => ?_)
        refine mul_le_mul_of_nonneg_left ?_ (binomWeight_nonneg m0 j)
        have hanti : centralProb (k + (j + 1)) ≤ centralProb (k + j) := by
          have : k + (j + 1) = (k + j) + 1 := by omega
          rw [this]; exact centralProb_anti (k + j)
        have hidx : k + 1 + j = k + (j + 1) := by omega
        rw [hidx]; linarith
/-- Anti-concentration for any `betaConv` list with `m ≥ 1` non-trivial (`w ≥ 1`) summands:
`F(x) / tot ≤ 5 / √m`. -/
theorem betaConv_list_anti_conc (ws : List ℕ) (x : ℤ)
    (hm : 1 ≤ (ws.filter (fun (w : ℕ) => decide (1 ≤ w))).length) :
    let F := ws.foldr betaConv (fun D => if D = 0 then 1 else 0)
    let tot := (ws.map (fun (w : ℕ) => w + 1)).prod
    let m := (ws.filter (fun (w : ℕ) => decide (1 ≤ w))).length
    (F x : ℝ) / (tot : ℝ) ≤ 5 / Real.sqrt (m : ℝ) := by
  dsimp only
  set m := (ws.filter (fun (w : ℕ) => decide (1 ≤ w))).length
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hsqrt_pos : (0 : ℝ) < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
  have hmix := betaConv_list_binom_mix ws 0 x
  simp only [List.replicate_zero, List.nil_append, pow_zero, one_mul, zero_add] at hmix
  refine le_trans hmix ?_
  -- Split `range (m + 1)` into `j < m / 3` and `m / 3 ≤ j`
  have hsplit : ∑ j ∈ Finset.range (m + 1), binomWeight m j * centralProb j =
      (∑ j ∈ (Finset.range (m + 1)).filter (fun j => 3 * j < m), binomWeight m j * centralProb j) +
      (∑ j ∈ (Finset.range (m + 1)).filter (fun j => ¬ (3 * j < m)), binomWeight m j * centralProb j) := by
    rw [Finset.sum_filter_add_sum_filter_not]
  rw [hsplit]
  -- Part A: tail `3 * j < m` has weight `≤ 2 / m ≤ 2 / √m` by Chebyshev on Binomial(m, 2/3)
  have hA : ∑ j ∈ (Finset.range (m + 1)).filter (fun j => 3 * j < m), binomWeight m j * centralProb j ≤
      2 / Real.sqrt (m : ℝ) := by
    have hle1 : ∑ j ∈ (Finset.range (m + 1)).filter (fun j => 3 * j < m), binomWeight m j * centralProb j ≤
        ∑ j ∈ (Finset.range (m + 1)).filter (fun j => 3 * j < m), binomWeight m j := by
      refine Finset.sum_le_sum fun j _ => ?_
      have := centralProb_le_one j
      have := binomWeight_nonneg m j
      nlinarith
    have hcheb : ((m : ℝ) ^ 2 / 9) *
        (∑ j ∈ (Finset.range (m + 1)).filter (fun j => 3 * j < m), binomWeight m j) ≤
        (2 / 9 : ℝ) * (m : ℝ) := by
      calc ((m : ℝ) ^ 2 / 9) *
            (∑ j ∈ (Finset.range (m + 1)).filter (fun j => 3 * j < m), binomWeight m j)
          = ∑ j ∈ (Finset.range (m + 1)).filter (fun j => 3 * j < m),
              binomWeight m j * ((m : ℝ) ^ 2 / 9) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        _ ≤ ∑ j ∈ (Finset.range (m + 1)).filter (fun j => 3 * j < m),
              binomWeight m j * ((j : ℝ) - (2 / 3 : ℝ) * (m : ℝ)) ^ 2 := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hlt : 3 * j < m := (Finset.mem_filter.1 hj).2
            have hlt_r : 3 * (j : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_of_lt hlt
            have hdiff : (m : ℝ) / 3 ≤ (2 / 3 : ℝ) * (m : ℝ) - (j : ℝ) := by linarith
            refine mul_le_mul_of_nonneg_left ?_ (binomWeight_nonneg m j)
            nlinarith
        _ ≤ ∑ j ∈ Finset.range (m + 1),
              binomWeight m j * ((j : ℝ) - (2 / 3 : ℝ) * (m : ℝ)) ^ 2 := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j _ _ => ?_
            exact mul_nonneg (binomWeight_nonneg m j) (sq_nonneg _)
        _ = (2 / 9 : ℝ) * (m : ℝ) := binomWeight_var m
    have h2m : ∑ j ∈ (Finset.range (m + 1)).filter (fun j => 3 * j < m), binomWeight m j ≤ 2 / (m : ℝ) := by
      rw [le_div_iff₀ hm_pos]; nlinarith
    have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hsqrt_le : Real.sqrt (m : ℝ) ≤ (m : ℝ) := by
      calc Real.sqrt (m : ℝ) ≤ Real.sqrt ((m : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        _ = (m : ℝ) := Real.sqrt_sq hm_pos.le
    have h2div : 2 / (m : ℝ) ≤ 2 / Real.sqrt (m : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) hsqrt_pos hsqrt_le
    linarith
  -- Part B: main range `m ≤ 3 * j` has `centralProb j ≤ 1 / √(j/2 + 1) ≤ 3 / √m`
  have hB : ∑ j ∈ (Finset.range (m + 1)).filter (fun j => ¬ (3 * j < m)), binomWeight m j * centralProb j ≤
      3 / Real.sqrt (m : ℝ) := by
    have hpt : ∀ j ∈ (Finset.range (m + 1)).filter (fun j => ¬ (3 * j < m)),
        centralProb j ≤ 3 / Real.sqrt (m : ℝ) := by
      intro j hj
      have hge : m ≤ 3 * j := by have := (Finset.mem_filter.1 hj).2; omega
      have hsq : (m : ℝ) ≤ 9 * (((j / 2 : ℕ) : ℝ) + 1) := by
        have hnat : m ≤ 9 * (j / 2 + 1) := by omega
        exact_mod_cast hnat
      have hroot : Real.sqrt (m : ℝ) ≤ 3 * Real.sqrt (((j / 2 : ℕ) : ℝ) + 1) := by
        calc Real.sqrt (m : ℝ) ≤ Real.sqrt (9 * (((j / 2 : ℕ) : ℝ) + 1)) := Real.sqrt_le_sqrt hsq
          _ = Real.sqrt 9 * Real.sqrt (((j / 2 : ℕ) : ℝ) + 1) := Real.sqrt_mul (by norm_num) _
          _ = 3 * Real.sqrt (((j / 2 : ℕ) : ℝ) + 1) := by
              rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have hjpos : (0 : ℝ) < Real.sqrt (((j / 2 : ℕ) : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
      refine le_trans (centralProb_le_inv_sqrt j) ?_
      rw [div_le_div_iff₀ hjpos hsqrt_pos]; linarith
    calc ∑ j ∈ (Finset.range (m + 1)).filter (fun j => ¬ (3 * j < m)), binomWeight m j * centralProb j
        ≤ ∑ j ∈ (Finset.range (m + 1)).filter (fun j => ¬ (3 * j < m)),
            binomWeight m j * (3 / Real.sqrt (m : ℝ)) :=
          Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hpt j hj) (binomWeight_nonneg m j)
      _ = (∑ j ∈ (Finset.range (m + 1)).filter (fun j => ¬ (3 * j < m)), binomWeight m j) *
            (3 / Real.sqrt (m : ℝ)) := by rw [Finset.sum_mul]
      _ ≤ (∑ j ∈ Finset.range (m + 1), binomWeight m j) * (3 / Real.sqrt (m : ℝ)) := by
          gcongr
          · exact fun j _ _ => binomWeight_nonneg m j
          · exact Finset.filter_subset _ _
      _ = 3 / Real.sqrt (m : ℝ) := by rw [binomWeight_sum_one, one_mul]
  have h23 : 2 / Real.sqrt (m : ℝ) + 3 / Real.sqrt (m : ℝ) = 5 / Real.sqrt (m : ℝ) := by ring
  linarith
/-- **Peaked Chebyshev + Anti-Concentration Pointwise Lower Bound**:
For any `betaConv` list `ws` of length `≤ L` with widths `≤ g - 1` and at least `L / 2`
non-trivial (`w ≥ 1`) summands, when `g ≥ 3` and `L ≥ 25600 * g^2`, every target `Δ` with
`|Δ| ≤ 2 * g` and `Δ ≡ ws.sum (mod 2)` satisfies
`F(Δ) ≥ tot / (4 * g * √L)`. -/
theorem peaked_betaConv_point_lower {g L : ℕ} (hg : 3 ≤ g) (hL : 25600 * g ^ 2 ≤ L)
    (ws : List ℕ) (hlen : ws.length ≤ L) (hw : ∀ w ∈ ws, w ≤ g - 1)
    (hm : L / 2 ≤ (ws.filter (fun (w : ℕ) => decide (1 ≤ w))).length)
    (Δ : ℤ) (hΔ : |Δ| ≤ 2 * (g : ℤ)) (hpar : (Δ - (ws.sum : ℤ)) % 2 = 0) :
    let F := ws.foldr betaConv (fun D => if D = 0 then 1 else 0)
    let tot := (ws.map (fun (w : ℕ) => w + 1)).prod
    (1 / (4 * (g : ℝ) * Real.sqrt (L : ℝ))) * (tot : ℝ) ≤ (F Δ : ℝ) := by
  dsimp only
  set F := ws.foldr betaConv (fun D => if D = 0 then 1 else 0)
  set tot := (ws.map (fun (w : ℕ) => w + 1)).prod
  set S := ws.sum
  have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast (show 0 < g by omega)
  have hL_pos_nat : 1 ≤ L := by nlinarith
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hsqrtL_pos : (0 : ℝ) < Real.sqrt (L : ℝ) := Real.sqrt_pos.mpr hL_pos
  have htot_pos : (0 : ℝ) < (tot : ℝ) := by
    have : 0 < tot := by
      apply List.prod_pos; intro a ha; rcases List.mem_map.1 ha with ⟨u, _, rfl⟩; omega
    exact_mod_cast this
  set N : ℕ := Nat.floor (2 * (g : ℝ) * Real.sqrt (L : ℝ))
  have hN_le : (N : ℝ) ≤ 2 * (g : ℝ) * Real.sqrt (L : ℝ) := Nat.floor_le (by positivity)
  have hN_gt : 2 * (g : ℝ) * Real.sqrt (L : ℝ) < ((N + 1 : ℕ) : ℝ) := by
    push_cast; exact Nat.lt_floor_add_one _
  set I := Finset.Icc (-(S : ℤ)) (S : ℤ)
  set A := I.filter (fun x => 2 * (g : ℤ) ≤ |x| ∧ |x| ≤ (N : ℤ) ∧ (x - (S : ℤ)) % 2 = 0)
  set C := I.filter (fun x => |x| < 2 * (g : ℤ))
  set T := I.filter (fun x => (N : ℤ) < |x|)
  -- 1. Total mass: `∑ x ∈ I, F x = tot`
  have htot_eq : ∑ x ∈ I, (F x : ℝ) = (tot : ℝ) := by
    have h := betaConv_list_total_mass ws; dsimp only at h; rw [← Nat.cast_sum]; exact congrArg (Nat.cast : ℕ → ℝ) h
  -- 2. Every `x ∈ I` with `F x ≠ 0` lies in `C ∪ A ∪ T`
  have hcover : ∑ x ∈ I, (F x : ℝ) ≤
      (∑ x ∈ C, (F x : ℝ)) + (∑ x ∈ A, (F x : ℝ)) + (∑ x ∈ T, (F x : ℝ)) := by
    have hrewrite : (∑ x ∈ C, (F x : ℝ)) + (∑ x ∈ A, (F x : ℝ)) + (∑ x ∈ T, (F x : ℝ)) =
        ∑ x ∈ I, ((if |x| < 2 * (g : ℤ) then (F x : ℝ) else 0) +
                  (if 2 * (g : ℤ) ≤ |x| ∧ |x| ≤ (N : ℤ) ∧ (x - (S : ℤ)) % 2 = 0 then (F x : ℝ) else 0) +
                  (if (N : ℤ) < |x| then (F x : ℝ) else 0)) := by
      rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    rw [hrewrite]
    refine Finset.sum_le_sum fun x _ => ?_
    have hnn : (0 : ℝ) ≤ (F x : ℝ) := by positivity
    by_cases h1 : |x| < 2 * (g : ℤ)
    · simp only [h1, ↓reduceIte]; split_ifs <;> linarith
    · by_cases h2 : (N : ℤ) < |x|
      · simp only [h2, ↓reduceIte]; split_ifs <;> linarith
      · by_cases h3 : (x - (S : ℤ)) % 2 = 0
        · have hA : 2 * (g : ℤ) ≤ |x| ∧ |x| ≤ (N : ℤ) ∧ (x - (S : ℤ)) % 2 = 0 := ⟨by omega, by omega, h3⟩
          simp only [hA, and_self, ↓reduceIte]; split_ifs; linarith
        · have hzero : F x = 0 := (betaConv_list_support_parity ws).2 x h3
          rw [hzero, Nat.cast_zero]; split_ifs <;> linarith
  -- 3. Tail bound: `∑ x ∈ T, F x ≤ tot / 4` by Chebyshev
  have hT : ∑ x ∈ T, (F x : ℝ) ≤ (tot : ℝ) / 4 := by
    have h2m := betaConv_list_second_moment_le ws
    have hsq_list : ∀ l : List ℕ, (∀ w ∈ l, w ≤ g - 1) →
        (l.map (fun (w : ℕ) => w ^ 2)).sum ≤ l.length * g ^ 2 := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons u us ih =>
        intro hl
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        have hu : u ^ 2 ≤ g ^ 2 := Nat.pow_le_pow_left (by have := hl u List.mem_cons_self; omega) 2
        have hus := ih (fun w hw' => hl w (List.mem_cons_of_mem _ hw'))
        nlinarith
    have hsum_sq : ((ws.map (fun (w : ℕ) => w ^ 2)).sum : ℝ) ≤ (L : ℝ) * (g : ℝ) ^ 2 := by
      exact_mod_cast le_trans (hsq_list ws hw) (Nat.mul_le_mul_right _ hlen)
    have hcheb : (4 * (g : ℝ) ^ 2 * (L : ℝ)) * (∑ x ∈ T, (F x : ℝ)) ≤
        ((L : ℝ) * (g : ℝ) ^ 2) * (tot : ℝ) := by
      calc (4 * (g : ℝ) ^ 2 * (L : ℝ)) * (∑ x ∈ T, (F x : ℝ))
          = ∑ x ∈ T, (4 * (g : ℝ) ^ 2 * (L : ℝ)) * (F x : ℝ) := Finset.mul_sum ..
        _ ≤ ∑ x ∈ T, (x : ℝ) ^ 2 * (F x : ℝ) := by
            refine Finset.sum_le_sum fun x hx => ?_
            have hgt : (N : ℤ) < |x| := (Finset.mem_filter.1 hx).2
            have hge : ((N + 1 : ℕ) : ℝ) ≤ |(x : ℝ)| := by
              have : ((N + 1 : ℕ) : ℤ) ≤ |x| := by omega
              exact_mod_cast this
            have hsq : 4 * (g : ℝ) ^ 2 * (L : ℝ) ≤ (x : ℝ) ^ 2 := by
              have h1 : 2 * (g : ℝ) * Real.sqrt (L : ℝ) ≤ |(x : ℝ)| := le_trans hN_gt.le hge
              have h2 : (2 * (g : ℝ) * Real.sqrt (L : ℝ)) ^ 2 ≤ |(x : ℝ)| ^ 2 := by nlinarith
              rw [sq_abs] at h2
              have h3 : (2 * (g : ℝ) * Real.sqrt (L : ℝ)) ^ 2 = 4 * (g : ℝ) ^ 2 * (L : ℝ) := by
                rw [mul_pow, mul_pow, Real.sq_sqrt hL_pos.le]; ring
              linarith
            exact mul_le_mul_of_nonneg_right hsq (by positivity)
        _ ≤ ∑ x ∈ I, (x : ℝ) ^ 2 * (F x : ℝ) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
        _ ≤ ((ws.map (fun (w : ℕ) => w ^ 2)).sum : ℝ) * (tot : ℝ) := h2m
        _ ≤ ((L : ℝ) * (g : ℝ) ^ 2) * (tot : ℝ) := mul_le_mul_of_nonneg_right hsum_sq htot_pos.le
    have h4gL : (0 : ℝ) < 4 * (g : ℝ) ^ 2 * (L : ℝ) := by positivity
    nlinarith
  -- 4. Center bound: `∑ x ∈ C, F x ≤ tot / 4` by anti-concentration
  have hC : ∑ x ∈ C, (F x : ℝ) ≤ (tot : ℝ) / 4 := by
    set m := (ws.filter (fun (w : ℕ) => decide (1 ≤ w))).length
    have hm_pos_nat : 1 ≤ m := by
      have : 2 ≤ L := by nlinarith
      omega
    have hm_ge : (L : ℝ) / 2 - 1 ≤ (m : ℝ) := by
      have : L ≤ 2 * m + 1 := by omega
      have h2 : (L : ℝ) ≤ 2 * (m : ℝ) + 1 := by exact_mod_cast this
      linarith
    have hm_ge_L3 : (L : ℝ) / 3 ≤ (m : ℝ) := by
      have : (6 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (show 6 ≤ L by nlinarith)
      linarith
    have hsqrt_m : Real.sqrt (L : ℝ) / 2 ≤ Real.sqrt (m : ℝ) := by
      have hsq : (L : ℝ) / 4 ≤ (m : ℝ) := by linarith
      calc Real.sqrt (L : ℝ) / 2 = Real.sqrt (L : ℝ) / Real.sqrt 4 := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        _ = Real.sqrt ((L : ℝ) / 4) := (Real.sqrt_div hL_pos.le 4).symm
        _ ≤ Real.sqrt (m : ℝ) := Real.sqrt_le_sqrt hsq
    have hpt : ∀ x ∈ C, (F x : ℝ) ≤ (10 / Real.sqrt (L : ℝ)) * (tot : ℝ) := by
      intro x _
      have ha := betaConv_list_anti_conc ws x hm_pos_nat
      dsimp only at ha
      have h1 : (F x : ℝ) ≤ (5 / Real.sqrt (m : ℝ)) * (tot : ℝ) := (div_le_iff₀ htot_pos).1 ha
      have h2 : 5 / Real.sqrt (m : ℝ) ≤ 10 / Real.sqrt (L : ℝ) := by
        have hsm_pos : (0 : ℝ) < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < m by omega))
        rw [div_le_div_iff₀ hsm_pos hsqrtL_pos]; linarith
      exact le_trans h1 (mul_le_mul_of_nonneg_right h2 htot_pos.le)
    have hC_card : C.card ≤ 4 * g := by
      have hsub : C ⊆ Finset.Ico (-(2 * (g : ℤ))) (2 * (g : ℤ)) := by
        intro x hx
        have hlt := (Finset.mem_filter.1 hx).2
        rw [abs_lt] at hlt
        exact Finset.mem_Ico.2 ⟨by omega, by omega⟩
      calc C.card ≤ (Finset.Ico (-(2 * (g : ℤ))) (2 * (g : ℤ))).card := Finset.card_le_card hsub
        _ = (2 * (g : ℤ) - (-(2 * (g : ℤ)))).toNat := Int.card_Ico _ _
        _ = 4 * g := by omega
    have hsqrtL_ge : 160 * (g : ℝ) ≤ Real.sqrt (L : ℝ) := by
      have h1 : (160 * (g : ℝ)) ^ 2 ≤ (L : ℝ) := by
        have hnat : 25600 * g ^ 2 ≤ L := hL
        have hr : (25600 : ℝ) * (g : ℝ) ^ 2 ≤ (L : ℝ) := by exact_mod_cast hnat
        linarith
      calc 160 * (g : ℝ) = Real.sqrt ((160 * (g : ℝ)) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt (L : ℝ) := Real.sqrt_le_sqrt h1
    calc ∑ x ∈ C, (F x : ℝ)
        ≤ ∑ _x ∈ C, ((10 / Real.sqrt (L : ℝ)) * (tot : ℝ)) := Finset.sum_le_sum hpt
      _ = (C.card : ℝ) * ((10 / Real.sqrt (L : ℝ)) * (tot : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (4 * (g : ℝ)) * ((10 / Real.sqrt (L : ℝ)) * (tot : ℝ)) := by
          gcongr; exact_mod_cast hC_card
      _ = ((40 * (g : ℝ)) / Real.sqrt (L : ℝ)) * (tot : ℝ) := by ring
      _ ≤ (1 / 4 : ℝ) * (tot : ℝ) := by
          refine mul_le_mul_of_nonneg_right ?_ htot_pos.le
          rw [div_le_div_iff₀ hsqrtL_pos (by norm_num)]; linarith
      _ = (tot : ℝ) / 4 := by ring
  -- 5. Annulus mass is at least `tot / 2`
  have hA_mass : (tot : ℝ) / 2 ≤ ∑ x ∈ A, (F x : ℝ) := by linarith
  -- 6. Every `x ∈ A` has `F x ≤ F Δ` by `Peaked.le_of_abs`
  have hpeak : Peaked F := peaked_betaConv_list ws
  have hA_le : ∑ x ∈ A, (F x : ℝ) ≤ (A.card : ℝ) * (F Δ : ℝ) := by
    calc ∑ x ∈ A, (F x : ℝ)
        ≤ ∑ _x ∈ A, (F Δ : ℝ) := by
          refine Finset.sum_le_sum fun x hx => ?_
          rcases (Finset.mem_filter.1 hx).2 with ⟨hge, _, hpx⟩
          have hle : |Δ| ≤ |x| := le_trans hΔ hge
          have hpeq : (x - Δ) % 2 = 0 := by omega
          exact_mod_cast hpeak.le_of_abs hle hpeq
      _ = (A.card : ℝ) * (F Δ : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
  -- 7. Annulus cardinality: `A.card ≤ N ≤ 2 * g * √L`
  have hA_card : A.card ≤ N := by
    let f : ℤ → ℕ := fun x =>
      if 0 ≤ x then 2 * ((x.toNat - 2 * g) / 2)
      else 2 * (((-x).toNat - 2 * g) / 2) + 1
    have hmaps : Set.MapsTo f (A : Set ℤ) (Finset.range N : Set ℕ) := by
      intro x hx
      rcases (Finset.mem_filter.1 hx).2 with ⟨hge, hle, _⟩
      simp only [Finset.mem_coe, Finset.mem_range, f]
      split_ifs with h0
      · rw [abs_of_nonneg h0] at hge hle; omega
      · rw [abs_of_neg (by omega)] at hge hle; omega
    have hinj : Set.InjOn f (A : Set ℤ) := by
      intro x hx y hy hxy
      rcases (Finset.mem_filter.1 hx).2 with ⟨hge1, _, hp1⟩
      rcases (Finset.mem_filter.1 hy).2 with ⟨hge2, _, hp2⟩
      simp only [f] at hxy
      split_ifs at hxy with hx0 hy0
      · rw [abs_of_nonneg hx0] at hge1; rw [abs_of_nonneg hy0] at hge2; omega
      · omega
      · omega
      · rw [abs_of_neg (by omega)] at hge1; rw [abs_of_neg (by omega)] at hge2; omega
    calc A.card ≤ (Finset.range N).card := Finset.card_le_card_of_injOn f hmaps hinj
      _ = N := Finset.card_range N
  have hA_card_r : (A.card : ℝ) ≤ 2 * (g : ℝ) * Real.sqrt (L : ℝ) :=
    le_trans (by exact_mod_cast hA_card) hN_le
  have hfinal : (tot : ℝ) / 2 ≤ (2 * (g : ℝ) * Real.sqrt (L : ℝ)) * (F Δ : ℝ) :=
    le_trans hA_mass (le_trans hA_le (mul_le_mul_of_nonneg_right hA_card_r (by positivity)))
  have h4gL : (0 : ℝ) < 4 * (g : ℝ) * Real.sqrt (L : ℝ) := by positivity
  rw [one_div, inv_mul_le_iff₀ h4gL]
  linarith
/-! ## Part 3: Carry Chain, Transfer-Matrix Parity Bias, and Zero-Width MGF -/

/-- Shifted carry recurrence starting from incoming carry `c0 ∈ {0, 1}` along digits `b : ℕ → ℕ`. -/
def carryRec (g : ℕ) (b : ℕ → ℕ) (c0 : ℕ) (u : ℕ) : ℕ → ℕ
  | 0 => c0
  | j + 1 => if dig g u j + carryRec g b c0 u j ≤ b j then 0 else 1

lemma carryRec_le_one (g : ℕ) (b : ℕ → ℕ) (c0 : ℕ) (hc0 : c0 ≤ 1) (u j : ℕ) :
    carryRec g b c0 u j ≤ 1 := by
  cases j with
  | zero => exact hc0
  | succ j => simp only [carryRec]; split_ifs <;> omega

lemma carryRec_shift (g : ℕ) (hg : 2 ≤ g) (b : ℕ → ℕ) (c0 u0 u' : ℕ) (hu0 : u0 < g) :
    ∀ j : ℕ, carryRec g b c0 (u0 + g * u') (j + 1) =
      carryRec g (fun i => b (i + 1)) (if u0 + c0 ≤ b 0 then 0 else 1) u' j := by
  intro j
  induction j with
  | zero =>
    simp only [carryRec, dig, pow_zero, Nat.div_one]
    have hmod : (u0 + g * u') % g = u0 := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu0]
    rw [hmod]
  | succ j ih =>
    have hdig : dig g (u0 + g * u') (j + 1) = dig g u' j := by
      unfold dig
      rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left u0 u' (by omega),
        Nat.div_eq_of_lt hu0, zero_add]
    rw [carryRec]; simp only [ih, hdig]; rfl

/-- Total carry sum over `k` steps starting from `c0`. -/
def carrySum (g : ℕ) (b : ℕ → ℕ) (c0 u k : ℕ) : ℕ :=
  ∑ j ∈ Finset.range k, carryRec g b c0 u (j + 1)

lemma carrySum_succ (g : ℕ) (hg : 2 ≤ g) (b : ℕ → ℕ) (c0 u0 u' k : ℕ) (hu0 : u0 < g) :
    carrySum g b c0 (u0 + g * u') (k + 1) =
      (if u0 + c0 ≤ b 0 then 0 else 1) +
      carrySum g (fun i => b (i + 1)) (if u0 + c0 ≤ b 0 then 0 else 1) u' k := by
  unfold carrySum
  rw [Finset.sum_range_succ', add_comm]
  congr 1
  · have h0 := carryRec_shift g hg b c0 u0 u' hu0 0
    simpa [carryRec] using h0
  · refine Finset.sum_congr rfl fun j _ => carryRec_shift g hg b c0 u0 u' hu0 (j + 1)

/-- Product of `matM g (b j) 1` over `j ∈ [a, a + k)`. -/
noncomputable def matProd1 (g : ℕ) (b : ℕ → ℕ) : ℕ → ℕ → Matrix (Fin 2) (Fin 2) ℂ
  | _, 0 => 1
  | a, k + 1 => matM g (b a) 1 * matProd1 g b (a + 1) k

lemma matProd1_add (g : ℕ) (b : ℕ → ℕ) (a k₁ k₂ : ℕ) :
    matProd1 g b a (k₁ + k₂) = matProd1 g b a k₁ * matProd1 g b (a + k₁) k₂ := by
  induction k₁ generalizing a with
  | zero => simp [matProd1]
  | succ k₁ ih =>
    rw [show k₁ + 1 + k₂ = (k₁ + k₂) + 1 by omega, matProd1, matProd1, ih (a + 1),
      Matrix.mul_assoc, show a + 1 + k₁ = a + (k₁ + 1) by omega]

lemma infNorm_matProd1_le_one {g : ℕ} (hg : 3 ≤ g) (b : ℕ → ℕ) (hb : ∀ j, b j < g) (a k : ℕ) :
    infNorm (matProd1 g b a k) ≤ 1 := by
  induction k generalizing a with
  | zero => simp [matProd1, infNorm_one]
  | succ k ih =>
    rw [matProd1]
    have h1 : infNorm (matM g (b a) 1) ≤ 1 := by
      have := infNorm_matM_le_one hg (hb a) 0
      simpa [D9Finish5.ee] using this
    calc infNorm (matM g (b a) 1 * matProd1 g b (a + 1) k)
        ≤ infNorm (matM g (b a) 1) * infNorm (matProd1 g b (a + 1) k) := infNorm_mul_le _ _
      _ ≤ 1 * 1 := mul_le_mul h1 (ih (a + 1)) (infNorm_nonneg _) (by norm_num)
      _ = 1 := one_mul 1

lemma infNorm_matProd1_three_step {g : ℕ} (hg : 3 ≤ g) (b : ℕ → ℕ) (hb : ∀ j, b j < g)
    {k j0 : ℕ} (hj0 : j0 + 3 ≤ k) (hnf : IsNonFlat g (b j0) (b (j0 + 1))) :
    infNorm (matProd1 g b 0 k) ≤ 1 - 2 / (g : ℝ) ^ 2 := by
  have hk : k = j0 + (3 + (k - j0 - 3)) := by omega
  rw [hk, matProd1_add, matProd1_add]
  have hL : infNorm (matProd1 g b 0 j0) ≤ 1 := infNorm_matProd1_le_one hg b hb 0 j0
  have hR : infNorm (matProd1 g b (0 + j0 + 3) (k - j0 - 3)) ≤ 1 :=
    infNorm_matProd1_le_one hg b hb _ _
  have hM : infNorm (matProd1 g b (0 + j0) 3) ≤ 1 - 2 / (g : ℝ) ^ 2 := by
    simp only [zero_add, matProd1, Matrix.mul_one, ← Matrix.mul_assoc]
    exact infNorm_three_step_one hg (hb j0) (hb (j0 + 1)) (hb (j0 + 2)) hnf
  calc infNorm (matProd1 g b 0 j0 * (matProd1 g b (0 + j0) 3 * matProd1 g b (0 + j0 + 3) (k - j0 - 3)))
      ≤ infNorm (matProd1 g b 0 j0) *
          infNorm (matProd1 g b (0 + j0) 3 * matProd1 g b (0 + j0 + 3) (k - j0 - 3)) :=
        infNorm_mul_le _ _
    _ ≤ 1 * (infNorm (matProd1 g b (0 + j0) 3) * infNorm (matProd1 g b (0 + j0 + 3) (k - j0 - 3))) := by
        refine mul_le_mul hL (infNorm_mul_le _ _) (infNorm_nonneg _) (by norm_num)
    _ ≤ 1 * ((1 - 2 / (g : ℝ) ^ 2) * 1) := by
        rw [one_mul, one_mul]
        exact mul_le_mul hM hR (infNorm_nonneg _) (by
          have : (9 : ℝ) ≤ (g : ℝ) ^ 2 := by
            have : 9 ≤ g ^ 2 := by nlinarith
            exact_mod_cast this
          have : 2 / (g : ℝ) ^ 2 ≤ 2 / 9 := div_le_div_of_nonneg_left (by norm_num) (by positivity) this
          linarith)
    _ = 1 - 2 / (g : ℝ) ^ 2 := by ring

/-- Exact identity between the carry-parity sum over `u ∈ [0, g^k)` and the row sum of `matProd1`. -/
lemma parity_sum_eq_matProd1 {g : ℕ} (hg : 2 ≤ g) :
    ∀ (k : ℕ) (b : ℕ → ℕ) (_hb : ∀ j, b j < g) (c0 : Fin 2),
      (1 / (g : ℂ) ^ k) * (∑ u ∈ Finset.range (g ^ k), (-1 : ℂ) ^ (carrySum g b c0.val u k)) =
      (matProd1 g b 0 k) c0 0 + (matProd1 g b 0 k) c0 1 := by
  intro k
  induction k with
  | zero =>
    intro b _ c0
    fin_cases c0 <;> simp [carrySum, matProd1, Matrix.one_apply]
  | succ k ih =>
    intro b hb c0
    -- Split `u ∈ range (g^(k+1))` as `u = u0 + g * u'` with `u0 ∈ range g`, `u' ∈ range (g^k)`
    have hsplit : ∑ u ∈ Finset.range (g ^ (k + 1)), (-1 : ℂ) ^ (carrySum g b c0.val u (k + 1)) =
        ∑ u0 ∈ Finset.range g, ∑ u' ∈ Finset.range (g ^ k),
          (-1 : ℂ) ^ (carrySum g b c0.val (u0 + g * u') (k + 1)) := by
      rw [← Finset.sum_product']
      refine Finset.sum_bij (fun u _ => (u % g, u / g)) ?_ ?_ ?_ ?_
      · intro u hu
        rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
        refine ⟨Nat.mod_lt u (by omega), ?_⟩
        rw [Nat.div_lt_iff_lt_mul (by omega)]
        rw [Finset.mem_range, pow_succ'] at hu; linarith
      · intro u₁ _ u₂ _ h
        have h1 := congrArg Prod.fst h
        have h2 := congrArg Prod.snd h
        dsimp at h1 h2
        have := Nat.mod_add_div u₁ g
        have := Nat.mod_add_div u₂ g
        nlinarith
      · intro p hp
        rcases Finset.mem_product.1 hp with ⟨hp1, hp2⟩
        rw [Finset.mem_range] at hp1 hp2
        refine ⟨p.1 + g * p.2, Finset.mem_range.2 ?_, ?_⟩
        · rw [pow_succ']
          calc p.1 + g * p.2 < g + g * p.2 := by omega
            _ = g * (p.2 + 1) := by ring
            _ ≤ g * g ^ k := Nat.mul_le_mul_left g (by omega)
        · ext
          · simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp1]
          · rw [Nat.add_mul_div_left p.1 p.2 (by omega), Nat.div_eq_of_lt hp1, zero_add]
      · intro u _
        dsimp only; rw [Nat.mod_add_div]
    rw [hsplit]
    have hinner : ∀ u0 ∈ Finset.range g,
        (1 / (g : ℂ) ^ k) * (∑ u' ∈ Finset.range (g ^ k),
          (-1 : ℂ) ^ (carrySum g b c0.val (u0 + g * u') (k + 1))) =
        (-1 : ℂ) ^ (if u0 + c0.val ≤ b 0 then 0 else 1) *
          ((matProd1 g (fun i => b (i + 1)) 0 k) ⟨if u0 + c0.val ≤ b 0 then 0 else 1, by split_ifs <;> omega⟩ 0 +
           (matProd1 g (fun i => b (i + 1)) 0 k) ⟨if u0 + c0.val ≤ b 0 then 0 else 1, by split_ifs <;> omega⟩ 1) := by
      intro u0 hu0
      have hu0_lt : u0 < g := Finset.mem_range.1 hu0
      have hrew : ∑ u' ∈ Finset.range (g ^ k), (-1 : ℂ) ^ (carrySum g b c0.val (u0 + g * u') (k + 1)) =
          (-1 : ℂ) ^ (if u0 + c0.val ≤ b 0 then 0 else 1) *
          ∑ u' ∈ Finset.range (g ^ k), (-1 : ℂ) ^ (carrySum g (fun i => b (i + 1)) (if u0 + c0.val ≤ b 0 then 0 else 1) u' k) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u' _ => ?_
        rw [carrySum_succ g hg b c0.val u0 u' k hu0_lt, pow_add]
      rw [hrew, ← mul_assoc, mul_comm (1 / (g : ℂ) ^ k), mul_assoc]
      congr 1
      exact ih (fun i => b (i + 1)) (fun i => hb (i + 1)) ⟨if u0 + c0.val ≤ b 0 then 0 else 1, by split_ifs <;> omega⟩
    -- Shift `matProd1 g (fun i => b (i + 1)) 0 k = matProd1 g b 1 k`
    have hshift_mat : ∀ (m a : ℕ), matProd1 g (fun i => b (i + 1)) a m = matProd1 g b (a + 1) m := by
      intro m; induction m with
      | zero => intro a; rfl
      | succ m ihm => intro a; simp only [matProd1]; rw [ihm (a + 1)]
    have hpow : (1 / (g : ℂ) ^ (k + 1)) = (1 / (g : ℂ)) * (1 / (g : ℂ) ^ k) := by
      rw [pow_succ']; ring
    rw [hpow, mul_assoc, Finset.mul_sum]
    rw [Finset.sum_congr rfl hinner]
    rw [hshift_mat k 0, zero_add]
    set M := matProd1 g b 1 k
    rw [matProd1, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    have hb0 : b 0 < g := hb 0
    fin_cases c0
    · -- c0 = 0
      simp only [Fin.zero_eta, add_zero, matM, Matrix.of_apply, one_pow,
        Finset.sum_const, Finset.card_range, Nat.card_Ico, nsmul_eq_mul, mul_one]
      have hsplit0 : ∑ u0 ∈ Finset.range g,
          (-1 : ℂ) ^ (if u0 ≤ b 0 then 0 else 1) *
            (M ⟨if u0 ≤ b 0 then 0 else 1, by split_ifs <;> omega⟩ 0 +
             M ⟨if u0 ≤ b 0 then 0 else 1, by split_ifs <;> omega⟩ 1) =
          ((b 0 + 1 : ℕ) : ℂ) * (M 0 0 + M 0 1) - ((g - (b 0 + 1) : ℕ) : ℂ) * (M 1 0 + M 1 1) := by
        have hrg : Finset.range g = Finset.range (b 0 + 1) ∪ Finset.Ico (b 0 + 1) g := by
          ext x; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
        have hdisj : Disjoint (Finset.range (b 0 + 1)) (Finset.Ico (b 0 + 1) g) := by
          rw [Finset.disjoint_left]; intro x h1 h2; simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
        rw [hrg, Finset.sum_union hdisj]
        have hA : ∑ u0 ∈ Finset.range (b 0 + 1),
            (-1 : ℂ) ^ (if u0 ≤ b 0 then 0 else 1) *
              (M ⟨if u0 ≤ b 0 then 0 else 1, by split_ifs <;> omega⟩ 0 +
               M ⟨if u0 ≤ b 0 then 0 else 1, by split_ifs <;> omega⟩ 1) =
            ((b 0 + 1 : ℕ) : ℂ) * (M 0 0 + M 0 1) := by
          have : ∀ u0 ∈ Finset.range (b 0 + 1),
              (-1 : ℂ) ^ (if u0 ≤ b 0 then 0 else 1) *
                (M ⟨if u0 ≤ b 0 then 0 else 1, by split_ifs <;> omega⟩ 0 +
                 M ⟨if u0 ≤ b 0 then 0 else 1, by split_ifs <;> omega⟩ 1) = M 0 0 + M 0 1 := by
            intro u0 hu0; have : u0 ≤ b 0 := by rw [Finset.mem_range] at hu0; omega
            simp [this]
          rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have hB : ∑ u0 ∈ Finset.Ico (b 0 + 1) g,
            (-1 : ℂ) ^ (if u0 ≤ b 0 then 0 else 1) *
              (M ⟨if u0 ≤ b 0 then 0 else 1, by split_ifs <;> omega⟩ 0 +
               M ⟨if u0 ≤ b 0 then 0 else 1, by split_ifs <;> omega⟩ 1) =
            -(((g - (b 0 + 1) : ℕ) : ℂ) * (M 1 0 + M 1 1)) := by
          have : ∀ u0 ∈ Finset.Ico (b 0 + 1) g,
              (-1 : ℂ) ^ (if u0 ≤ b 0 then 0 else 1) *
                (M ⟨if u0 ≤ b 0 then 0 else 1, by split_ifs <;> omega⟩ 0 +
                 M ⟨if u0 ≤ b 0 then 0 else 1, by split_ifs <;> omega⟩ 1) = -(M 1 0 + M 1 1) := by
            intro u0 hu0; have : ¬ (u0 ≤ b 0) := by rw [Finset.mem_Ico] at hu0; omega
            simp [this]
          rw [Finset.sum_congr rfl this, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]; ring
        rw [hA, hB]; ring
      rw [hsplit0]; ring
    · -- c0 = 1
      simp only [Fin.mk_one, matM, Matrix.of_apply, one_pow,
        Finset.sum_const, Finset.card_range, Nat.card_Ico, nsmul_eq_mul, mul_one]
      have hsplit1 : ∑ u0 ∈ Finset.range g,
          (-1 : ℂ) ^ (if u0 + 1 ≤ b 0 then 0 else 1) *
            (M ⟨if u0 + 1 ≤ b 0 then 0 else 1, by split_ifs <;> omega⟩ 0 +
             M ⟨if u0 + 1 ≤ b 0 then 0 else 1, by split_ifs <;> omega⟩ 1) =
          ((b 0 : ℕ) : ℂ) * (M 0 0 + M 0 1) - ((g - b 0 : ℕ) : ℂ) * (M 1 0 + M 1 1) := by
        have hrg : Finset.range g = Finset.range (b 0) ∪ Finset.Ico (b 0) g := by
          ext x; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
        have hdisj : Disjoint (Finset.range (b 0)) (Finset.Ico (b 0) g) := by
          rw [Finset.disjoint_left]; intro x h1 h2; simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
        rw [hrg, Finset.sum_union hdisj]
        have hA : ∑ u0 ∈ Finset.range (b 0),
            (-1 : ℂ) ^ (if u0 + 1 ≤ b 0 then 0 else 1) *
              (M ⟨if u0 + 1 ≤ b 0 then 0 else 1, by split_ifs <;> omega⟩ 0 +
               M ⟨if u0 + 1 ≤ b 0 then 0 else 1, by split_ifs <;> omega⟩ 1) =
            ((b 0 : ℕ) : ℂ) * (M 0 0 + M 0 1) := by
          have : ∀ u0 ∈ Finset.range (b 0),
              (-1 : ℂ) ^ (if u0 + 1 ≤ b 0 then 0 else 1) *
                (M ⟨if u0 + 1 ≤ b 0 then 0 else 1, by split_ifs <;> omega⟩ 0 +
                 M ⟨if u0 + 1 ≤ b 0 then 0 else 1, by split_ifs <;> omega⟩ 1) = M 0 0 + M 0 1 := by
            intro u0 hu0; have : u0 + 1 ≤ b 0 := by rw [Finset.mem_range] at hu0; omega
            simp [this]
          rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have hB : ∑ u0 ∈ Finset.Ico (b 0) g,
            (-1 : ℂ) ^ (if u0 + 1 ≤ b 0 then 0 else 1) *
              (M ⟨if u0 + 1 ≤ b 0 then 0 else 1, by split_ifs <;> omega⟩ 0 +
               M ⟨if u0 + 1 ≤ b 0 then 0 else 1, by split_ifs <;> omega⟩ 1) =
            -(((g - b 0 : ℕ) : ℂ) * (M 1 0 + M 1 1)) := by
          have : ∀ u0 ∈ Finset.Ico (b 0) g,
              (-1 : ℂ) ^ (if u0 + 1 ≤ b 0 then 0 else 1) *
                (M ⟨if u0 + 1 ≤ b 0 then 0 else 1, by split_ifs <;> omega⟩ 0 +
                 M ⟨if u0 + 1 ≤ b 0 then 0 else 1, by split_ifs <;> omega⟩ 1) = -(M 1 0 + M 1 1) := by
            intro u0 hu0; have : ¬ (u0 + 1 ≤ b 0) := by rw [Finset.mem_Ico] at hu0; omega
            simp [this]
          rw [Finset.sum_congr rfl this, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]; ring
        rw [hA, hB]; ring
      rw [hsplit1]; ring
/-- Parity count lower bound: if `b` has a non-flat pair at `j0` with `j0 + 3 ≤ k`, then for every
incoming carry `c0 ≤ 1` and target parity `par < 2`, at least `(1 / g^2) * g^k` values of
`u ∈ range (g^k)` have `carrySum g b c0 u k % 2 = par`. -/
lemma parity_count_lower {g : ℕ} (hg : 3 ≤ g) (b : ℕ → ℕ) (hb : ∀ j, b j < g)
    {k j0 c0 par : ℕ} (hc0 : c0 ≤ 1) (hpar : par < 2)
    (hj0 : j0 + 3 ≤ k) (hnf : IsNonFlat g (b j0) (b (j0 + 1))) :
    (1 / (g : ℝ) ^ 2) * (g : ℝ) ^ k ≤
      (((Finset.range (g ^ k)).filter (fun u => carrySum g b c0 u k % 2 = par)).card : ℝ) := by
  set S := (Finset.range (g ^ k)).filter (fun u => carrySum g b c0 u k % 2 = par)
  set T := (Finset.range (g ^ k)).filter (fun u => carrySum g b c0 u k % 2 ≠ par)
  have hcard_sum : (S.card : ℝ) + (T.card : ℝ) = (g : ℝ) ^ k := by
    have h := Finset.sum_filter_add_sum_filter_not (Finset.range (g ^ k))
      (fun u => carrySum g b c0 u k % 2 = par) (fun _ => (1 : ℕ))
    simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_range] at h
    exact_mod_cast h
  have hsum_real : (∑ u ∈ Finset.range (g ^ k), (-1 : ℂ) ^ (carrySum g b c0 u k)) =
      ((-1 : ℂ) ^ par) * (((S.card : ℝ) - (T.card : ℝ) : ℝ) : ℂ) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (g ^ k)) (fun u => carrySum g b c0 u k % 2 = par)]
    have hS : ∑ u ∈ S, (-1 : ℂ) ^ (carrySum g b c0 u k) = (S.card : ℂ) * (-1 : ℂ) ^ par := by
      have : ∀ u ∈ S, (-1 : ℂ) ^ (carrySum g b c0 u k) = (-1 : ℂ) ^ par := by
        intro u hu
        have hp : carrySum g b c0 u k % 2 = par := (Finset.mem_filter.1 hu).2
        have hdiv : carrySum g b c0 u k = 2 * (carrySum g b c0 u k / 2) + par := by omega
        rw [hdiv, pow_add, pow_mul]; norm_num
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
    have hT : ∑ u ∈ T, (-1 : ℂ) ^ (carrySum g b c0 u k) = -(T.card : ℂ) * (-1 : ℂ) ^ par := by
      have : ∀ u ∈ T, (-1 : ℂ) ^ (carrySum g b c0 u k) = -((-1 : ℂ) ^ par) := by
        intro u hu
        have hp : carrySum g b c0 u k % 2 ≠ par := (Finset.mem_filter.1 hu).2
        have hp2 : carrySum g b c0 u k % 2 = 1 - par := by omega
        have hdiv : carrySum g b c0 u k = 2 * (carrySum g b c0 u k / 2) + (1 - par) := by omega
        rw [hdiv, pow_add, pow_mul]
        interval_cases par <;> norm_num
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]; ring
    rw [hS, hT]; push_cast; ring
  have hmat := parity_sum_eq_matProd1 (by omega : 2 ≤ g) k b hb ⟨c0, by omega⟩
  have hnorm_mat : ‖(matProd1 g b 0 k) ⟨c0, by omega⟩ 0 + (matProd1 g b 0 k) ⟨c0, by omega⟩ 1‖ ≤
      1 - 2 / (g : ℝ) ^ 2 := by
    refine le_trans (norm_add_le _ _) ?_
    have hinf := infNorm_matProd1_three_step hg b hb hj0 hnf
    rw [infNorm_le_iff] at hinf
    rcases (show c0 = 0 ∨ c0 = 1 by omega) with rfl | rfl
    · exact hinf.1
    · exact hinf.2
  rw [← hmat, hsum_real] at hnorm_mat
  have hnorm_eq : ‖(1 / (g : ℂ) ^ k) * ((-1 : ℂ) ^ par * (((S.card : ℝ) - (T.card : ℝ) : ℝ) : ℂ))‖ =
      |(S.card : ℝ) - (T.card : ℝ)| / (g : ℝ) ^ k := by
    rw [norm_mul, norm_mul, norm_div, norm_one, norm_pow, norm_pow, norm_neg, norm_one, one_pow,
      one_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs]
    ring
  rw [hnorm_eq] at hnorm_mat
  have hgk_pos : (0 : ℝ) < (g : ℝ) ^ k := by positivity
  rw [div_le_iff₀ hgk_pos] at hnorm_mat
  have habs := (abs_le.1 hnorm_mat).1
  have halg : (1 - 2 / (g : ℝ) ^ 2) * (g : ℝ) ^ k = (g : ℝ) ^ k - 2 * ((1 / (g : ℝ) ^ 2) * (g : ℝ) ^ k) := by ring
  linarith

/-- Step width `w ∈ [0, g - 1]` for digit `b < g`, incoming carry `c ≤ 1`, outgoing carry `c' ≤ 1`. -/
def stepWidth (g b c c' : ℕ) : ℕ :=
  if c' = 0 then b - c else g + c - 2 - b

/-- Count of zero-width (`w = 0`) steps along `u ∈ [0, g^k)`. -/
def zeroWidthCount (g : ℕ) (b : ℕ → ℕ) (c0 u k : ℕ) : ℕ :=
  ∑ j ∈ Finset.range k,
    if stepWidth g (b j) (carryRec g b c0 u j) (carryRec g b c0 u (j + 1)) = 0 then 1 else 0

lemma zeroWidthCount_succ (g : ℕ) (hg : 2 ≤ g) (b : ℕ → ℕ) (c0 u0 u' k : ℕ) (hu0 : u0 < g) :
    zeroWidthCount g b c0 (u0 + g * u') (k + 1) =
      (if stepWidth g (b 0) c0 (if u0 + c0 ≤ b 0 then 0 else 1) = 0 then 1 else 0) +
      zeroWidthCount g (fun i => b (i + 1)) (if u0 + c0 ≤ b 0 then 0 else 1) u' k := by
  unfold zeroWidthCount
  rw [Finset.sum_range_succ', add_comm]
  congr 1
  · have h0 := carryRec_shift g hg b c0 u0 u' hu0 0
    simp only [carryRec] at h0
    simp only [carryRec, h0]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [carryRec_shift g hg b c0 u0 u' hu0 j, carryRec_shift g hg b c0 u0 u' hu0 (j + 1)]

/-- **Unconditional Zero-Width MGF Bound**: for every `g ≥ 3`, `b : ℕ → ℕ` with `b j < g`,
and `c0 ≤ 1`, at most ONE digit `u_j ∈ {0, ..., g-1}` has `stepWidth = 0`, so
`∑ u ∈ range (g^k), 2^{zeroWidthCount(u)} ≤ ((4/3) * g)^k`. -/
lemma zero_width_mgf_le {g : ℕ} (hg : 3 ≤ g) :
    ∀ (k : ℕ) (b : ℕ → ℕ) (_hb : ∀ j, b j < g) (c0 : ℕ) (_hc0 : c0 ≤ 1),
      ∑ u ∈ Finset.range (g ^ k), (2 : ℝ) ^ (zeroWidthCount g b c0 u k) ≤
        ((4 / 3 : ℝ) * (g : ℝ)) ^ k := by
  intro k
  induction k with
  | zero => intro _ _ _ _; simp [zeroWidthCount]
  | succ k ih =>
    intro b hb c0 hc0
    -- Split `range (g^(k+1))` as `u0 + g * u'`
    have hsplit : ∑ u ∈ Finset.range (g ^ (k + 1)), (2 : ℝ) ^ (zeroWidthCount g b c0 u (k + 1)) =
        ∑ u0 ∈ Finset.range g, ∑ u' ∈ Finset.range (g ^ k),
          (2 : ℝ) ^ (zeroWidthCount g b c0 (u0 + g * u') (k + 1)) := by
      rw [← Finset.sum_product']
      refine Finset.sum_bij (fun u _ => (u % g, u / g)) ?_ ?_ ?_ ?_
      · intro u hu
        rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
        refine ⟨Nat.mod_lt u (by omega), ?_⟩
        rw [Nat.div_lt_iff_lt_mul (by omega)]
        rw [Finset.mem_range, pow_succ'] at hu; linarith
      · intro u₁ _ u₂ _ h
        have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h; dsimp at h1 h2
        have := Nat.mod_add_div u₁ g; have := Nat.mod_add_div u₂ g; nlinarith
      · intro p hp
        rcases Finset.mem_product.1 hp with ⟨hp1, hp2⟩
        rw [Finset.mem_range] at hp1 hp2
        refine ⟨p.1 + g * p.2, Finset.mem_range.2 ?_, ?_⟩
        · rw [pow_succ']
          calc p.1 + g * p.2 < g + g * p.2 := by omega
            _ = g * (p.2 + 1) := by ring
            _ ≤ g * g ^ k := Nat.mul_le_mul_left g (by omega)
        · ext
          · simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp1]
          · rw [Nat.add_mul_div_left p.1 p.2 (by omega), Nat.div_eq_of_lt hp1, zero_add]
      · intro u _; dsimp only; rw [Nat.mod_add_div]
    rw [hsplit]
    have hinner : ∀ u0 ∈ Finset.range g,
        ∑ u' ∈ Finset.range (g ^ k), (2 : ℝ) ^ (zeroWidthCount g b c0 (u0 + g * u') (k + 1)) ≤
        (if stepWidth g (b 0) c0 (if u0 + c0 ≤ b 0 then 0 else 1) = 0 then (2 : ℝ) else 1) *
          ((4 / 3 : ℝ) * (g : ℝ)) ^ k := by
      intro u0 hu0
      have hu0_lt : u0 < g := Finset.mem_range.1 hu0
      have hrew : ∑ u' ∈ Finset.range (g ^ k), (2 : ℝ) ^ (zeroWidthCount g b c0 (u0 + g * u') (k + 1)) =
          (if stepWidth g (b 0) c0 (if u0 + c0 ≤ b 0 then 0 else 1) = 0 then (2 : ℝ) else 1) *
          ∑ u' ∈ Finset.range (g ^ k),
            (2 : ℝ) ^ (zeroWidthCount g (fun i => b (i + 1)) (if u0 + c0 ≤ b 0 then 0 else 1) u' k) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u' _ => ?_
        rw [zeroWidthCount_succ g (by omega) b c0 u0 u' k hu0_lt, pow_add]
        split_ifs <;> simp
      rw [hrew]
      refine mul_le_mul_of_nonneg_left (ih (fun i => b (i + 1)) (fun i => hb (i + 1))
        (if u0 + c0 ≤ b 0 then 0 else 1) (by split_ifs <;> omega)) (by split_ifs <;> positivity)
    calc ∑ u0 ∈ Finset.range g, ∑ u' ∈ Finset.range (g ^ k),
            (2 : ℝ) ^ (zeroWidthCount g b c0 (u0 + g * u') (k + 1))
        ≤ ∑ u0 ∈ Finset.range g,
            (if stepWidth g (b 0) c0 (if u0 + c0 ≤ b 0 then 0 else 1) = 0 then (2 : ℝ) else 1) *
              ((4 / 3 : ℝ) * (g : ℝ)) ^ k := Finset.sum_le_sum hinner
      _ = (∑ u0 ∈ Finset.range g,
            if stepWidth g (b 0) c0 (if u0 + c0 ≤ b 0 then 0 else 1) = 0 then (2 : ℝ) else 1) *
            ((4 / 3 : ℝ) * (g : ℝ)) ^ k := by rw [← Finset.sum_mul]
      _ ≤ ((4 / 3 : ℝ) * (g : ℝ)) * ((4 / 3 : ℝ) * (g : ℝ)) ^ k := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          -- At most ONE `u0 ∈ range g` has `stepWidth = 0`!
          have hcard_le1 : ((Finset.range g).filter
              (fun u0 => stepWidth g (b 0) c0 (if u0 + c0 ≤ b 0 then 0 else 1) = 0)).card ≤ 1 := by
            rw [Finset.card_le_one]
            intro x hx y hy
            rcases Finset.mem_filter.1 hx with ⟨hx_r, hx0⟩
            rcases Finset.mem_filter.1 hy with ⟨hy_r, hy0⟩
            rw [Finset.mem_range] at hx_r hy_r
            have hb0 : b 0 < g := hb 0
            unfold stepWidth at hx0 hy0
            by_cases hx1 : x + c0 ≤ b 0 <;> by_cases hy1 : y + c0 ≤ b 0 <;>
              simp [hx1, hy1] at hx0 hy0 <;> omega
          have hsum_eq : (∑ u0 ∈ Finset.range g,
              if stepWidth g (b 0) c0 (if u0 + c0 ≤ b 0 then 0 else 1) = 0 then (2 : ℝ) else 1) =
              (g : ℝ) + (((Finset.range g).filter
                (fun u0 => stepWidth g (b 0) c0 (if u0 + c0 ≤ b 0 then 0 else 1) = 0)).card : ℝ) := by
            have h1 : ∀ u0 ∈ Finset.range g,
                (if stepWidth g (b 0) c0 (if u0 + c0 ≤ b 0 then 0 else 1) = 0 then (2 : ℝ) else 1) =
                (1 : ℝ) + (if stepWidth g (b 0) c0 (if u0 + c0 ≤ b 0 then 0 else 1) = 0 then (1 : ℝ) else 0) := by
              intro u0 _; split_ifs <;> ring
            rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
              nsmul_eq_mul, mul_one, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          rw [hsum_eq]
          have h1r : (((Finset.range g).filter
              (fun u0 => stepWidth g (b 0) c0 (if u0 + c0 ≤ b 0 then 0 else 1) = 0)).card : ℝ) ≤ 1 := by
            exact_mod_cast hcard_le1
          have hgr : (3 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg
          linarith
      _ = ((4 / 3 : ℝ) * (g : ℝ)) ^ (k + 1) := by rw [pow_succ']

/-- Markov bound: when `2 * (8 / 9)^k ≤ 1 / (4 * g^4)`, at most `(1 / (2 * g^2)) * g^k` values
of `u ∈ range (g^k)` have `k - zeroWidthCount < (k + 2) / 2`. -/
lemma bad_width_count_upper {g k : ℕ} (hg : 3 ≤ g) (hk : 4 ≤ k)
    (hgeo : 2 * ((8 : ℝ) / 9) ^ k ≤ 1 / (4 * (g : ℝ) ^ 4))
    (b : ℕ → ℕ) (hb : ∀ j, b j < g) (c0 : ℕ) (hc0 : c0 ≤ 1) :
    (((Finset.range (g ^ k)).filter
      (fun u => k - zeroWidthCount g b c0 u k < (k + 2) / 2)).card : ℝ) ≤
      (1 / (2 * (g : ℝ) ^ 2)) * (g : ℝ) ^ k := by
  set B := (Finset.range (g ^ k)).filter (fun u => k - zeroWidthCount g b c0 u k < (k + 2) / 2)
  have hmgf := zero_width_mgf_le hg k b hb c0 hc0
  have hlow : ∑ u ∈ B, (2 : ℝ) ^ (zeroWidthCount g b c0 u k) ≤ ((4 / 3 : ℝ) * (g : ℝ)) ^ k :=
    le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity) hmgf
  -- For `u ∈ B`, `2 * zeroWidthCount ≥ k - 1`, so `(2^Z)^2 ≥ 2^(k - 1)`
  have hB_sq : ((B.card : ℝ) ^ 2) * (2 : ℝ) ^ (k - 1) ≤ (((4 / 3 : ℝ) * (g : ℝ)) ^ k) ^ 2 := by
    have hpt : ∀ u ∈ B, (2 : ℝ) ^ (k - 1) ≤ ((2 : ℝ) ^ (zeroWidthCount g b c0 u k)) ^ 2 := by
      intro u hu
      have hlt : k - zeroWidthCount g b c0 u k < (k + 2) / 2 := (Finset.mem_filter.1 hu).2
      have h2z : k - 1 ≤ zeroWidthCount g b c0 u k * 2 := by omega
      rw [← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) h2z
    -- `(B.card * √(2^(k-1))) ≤ ∑_{u ∈ B} 2^Z ≤ ((4/3)*g)^k`, then square!
    have hsqrt : (B.card : ℝ) * Real.sqrt ((2 : ℝ) ^ (k - 1)) ≤ ((4 / 3 : ℝ) * (g : ℝ)) ^ k := by
      calc (B.card : ℝ) * Real.sqrt ((2 : ℝ) ^ (k - 1))
          = ∑ _u ∈ B, Real.sqrt ((2 : ℝ) ^ (k - 1)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ u ∈ B, (2 : ℝ) ^ (zeroWidthCount g b c0 u k) := by
            refine Finset.sum_le_sum fun u hu => ?_
            calc Real.sqrt ((2 : ℝ) ^ (k - 1))
                ≤ Real.sqrt (((2 : ℝ) ^ (zeroWidthCount g b c0 u k)) ^ 2) := Real.sqrt_le_sqrt (hpt u hu)
              _ = (2 : ℝ) ^ (zeroWidthCount g b c0 u k) := Real.sqrt_sq (by positivity)
        _ ≤ ((4 / 3 : ℝ) * (g : ℝ)) ^ k := hlow
    have hsq := pow_le_pow_left₀ (by positivity) hsqrt 2
    rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq
    exact hsq
  -- Divide by `2^(k - 1)` and simplify
  have hsq_bound : ((B.card : ℝ)) ^ 2 ≤ ((1 / (2 * (g : ℝ) ^ 2)) * (g : ℝ) ^ k) ^ 2 := by
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (k - 1) := by positivity
    have hrew : (((4 / 3 : ℝ) * (g : ℝ)) ^ k) ^ 2 / (2 : ℝ) ^ (k - 1) =
        (2 * ((8 : ℝ) / 9) ^ k) * ((g : ℝ) ^ k) ^ 2 := by
      have hk1 : k = (k - 1) + 1 := by omega
      have h2k : (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) := by conv_lhs => rw [hk1, pow_succ']
      rw [mul_pow, mul_pow, ← pow_mul, mul_comm k 2, pow_mul]
      have h169 : ((4 / 3 : ℝ) ^ 2) ^ k = (2 : ℝ) ^ k * ((8 : ℝ) / 9) ^ k := by
        rw [← mul_pow]; congr 1; norm_num
      rw [h169, h2k]
      field_simp [h2pos.ne']
    have h1 : ((B.card : ℝ)) ^ 2 ≤ (2 * ((8 : ℝ) / 9) ^ k) * ((g : ℝ) ^ k) ^ 2 := by
      rw [← hrew, le_div_iff₀ h2pos]; exact hB_sq
    refine le_trans h1 ?_
    have h2 : (1 / (4 * (g : ℝ) ^ 4)) * ((g : ℝ) ^ k) ^ 2 = ((1 / (2 * (g : ℝ) ^ 2)) * (g : ℝ) ^ k) ^ 2 := by
      ring
    rw [← h2]
    exact mul_le_mul_of_nonneg_right hgeo (by positivity)
  nlinarith [show (0 : ℝ) ≤ (B.card : ℝ) by positivity,
             show (0 : ℝ) ≤ (1 / (2 * (g : ℝ) ^ 2)) * (g : ℝ) ^ k by positivity]
/-- Carry sequence of length `k` for `u` along digits `b` starting from `c0`. -/
def carrySeq (g : ℕ) (b : ℕ → ℕ) (c0 u : ℕ) : ℕ → List ℕ
  | 0 => []
  | k + 1 =>
      let c1 := if dig g u 0 + c0 ≤ b 0 then 0 else 1
      c1 :: carrySeq g (fun i => b (i + 1)) c1 (u / g) k

lemma carrySeq_length (g : ℕ) (b : ℕ → ℕ) (c0 u k : ℕ) :
    (carrySeq g b c0 u k).length = k := by
  induction k generalizing b c0 u with
  | zero => rfl
  | succ k ih => simp [carrySeq, ih]

lemma carrySeq_sum_eq_carrySum {g : ℕ} (hg : 2 ≤ g) :
    ∀ (k : ℕ) (b : ℕ → ℕ) (c0 u : ℕ),
      (carrySeq g b c0 u k).sum = carrySum g b c0 u k := by
  intro k
  induction k with
  | zero => intro _ _ _; simp [carrySeq, carrySum]
  | succ k ih =>
    intro b c0 u
    have hu : u = u % g + g * (u / g) := (Nat.mod_add_div u g).symm
    have hmod_lt : u % g < g := Nat.mod_lt u (by omega)
    have hdig0 : dig g u 0 = u % g := by simp [dig]
    conv_rhs => rw [hu]
    rw [carrySum_succ g hg b c0 (u % g) (u / g) k hmod_lt]
    simp only [carrySeq, List.sum_cons, hdig0]
    rw [ih]

/-- Step-width list determined by a carry sequence `cs : List ℕ`. -/
def widthList (g : ℕ) (b : ℕ → ℕ) (c0 : ℕ) : List ℕ → List ℕ
  | [] => []
  | c1 :: cs => stepWidth g (b 0) c0 c1 :: widthList g (fun i => b (i + 1)) c1 cs

lemma widthList_length (g : ℕ) (b : ℕ → ℕ) (c0 : ℕ) (cs : List ℕ) :
    (widthList g b c0 cs).length = cs.length := by
  induction cs generalizing b c0 with
  | nil => rfl
  | cons c1 cs ih => simp [widthList, ih]

lemma widthList_le {g : ℕ} (hg : 2 ≤ g) (b : ℕ → ℕ) (hb : ∀ j, b j < g) (c0 : ℕ) (hc0 : c0 ≤ 1)
    (cs : List ℕ) (hcs : ∀ c ∈ cs, c ≤ 1) :
    ∀ w ∈ widthList g b c0 cs, w ≤ g - 1 := by
  induction cs generalizing b c0 with
  | nil => intro _ hw; cases hw
  | cons c1 cs ih =>
    intro w hw
    simp only [widthList, List.mem_cons] at hw
    rcases hw with rfl | hmem
    · unfold stepWidth; have := hb 0; split_ifs <;> omega
    · exact ih (fun i => b (i + 1)) (fun i => hb (i + 1)) c1 (hcs c1 List.mem_cons_self)
        (fun c hc => hcs c (List.mem_cons_of_mem _ hc)) w hmem

lemma widthList_nonzero_count {g : ℕ} (hg : 2 ≤ g) :
    ∀ (k : ℕ) (b : ℕ → ℕ) (c0 u : ℕ),
      ((widthList g b c0 (carrySeq g b c0 u k)).filter (fun (w : ℕ) => decide (1 ≤ w))).length =
        k - zeroWidthCount g b c0 u k := by
  intro k
  induction k with
  | zero => intro _ _ _; simp [carrySeq, widthList, zeroWidthCount]
  | succ k ih =>
    intro b c0 u
    have hu : u = u % g + g * (u / g) := (Nat.mod_add_div u g).symm
    have hmod_lt : u % g < g := Nat.mod_lt u (by omega)
    have hdig0 : dig g u 0 = u % g := by simp [dig]
    have hzw : zeroWidthCount g b c0 u (k + 1) =
        (if stepWidth g (b 0) c0 (if u % g + c0 ≤ b 0 then 0 else 1) = 0 then 1 else 0) +
        zeroWidthCount g (fun i => b (i + 1)) (if u % g + c0 ≤ b 0 then 0 else 1) (u / g) k := by
      conv_lhs => rw [hu]
      exact zeroWidthCount_succ g hg b c0 (u % g) (u / g) k hmod_lt
    have hzw_le : zeroWidthCount g (fun i => b (i + 1)) (if u % g + c0 ≤ b 0 then 0 else 1) (u / g) k ≤ k := by
      unfold zeroWidthCount
      calc ∑ j ∈ Finset.range k, _ ≤ ∑ _j ∈ Finset.range k, 1 := Finset.sum_le_sum fun _ _ => by split_ifs <;> omega
        _ = k := by simp
    simp only [carrySeq, widthList, hdig0, List.filter_cons]
    rw [hzw]
    set w0 := stepWidth g (b 0) c0 (if u % g + c0 ≤ b 0 then 0 else 1)
    by_cases hw0 : w0 = 0
    · simp only [hw0, show decide (1 ≤ 0) = false by decide, Bool.false_eq_true, ↓reduceIte]
      rw [ih]; omega
    · have hw1 : 1 ≤ w0 := by omega
      simp only [show decide (1 ≤ w0) = true by simp [hw1], hw0, ↓reduceIte, List.length_cons]
      rw [ih]; omega

/-- Digit-difference sum `∑_{j=0}^{k-1} (2 u_j - t_j)` along `k` digits. -/
def diffSum (g : ℕ) (b : ℕ → ℕ) (c0 u : ℕ) : ℕ → ℤ
  | 0 => 0
  | k + 1 =>
      let u0 := dig g u 0
      let c1 : ℕ := if u0 + c0 ≤ b 0 then 0 else 1
      let t0 : ℤ := (b 0 : ℤ) + (g : ℤ) * (c1 : ℤ) - (c0 : ℤ)
      (2 * (u0 : ℤ) - t0) + diffSum g (fun i => b (i + 1)) c1 (u / g) k

/-- **Exact Carry-Fiber `betaConv` Theorem**: for any reachable carry sequence `ε` of length `k`,
the fiber `{u ∈ range (g^k) : carrySeq u = ε}` has cardinality `((widthList ε).map (· + 1)).prod`,
and for every `Δ : ℤ`, the number of `u` in that fiber with `diffSum u = Δ` equals
`(widthList ε).foldr betaConv δ_0 Δ`. -/
theorem fiber_betaConv_eq {g : ℕ} (hg : 2 ≤ g) :
    ∀ (k : ℕ) (b : ℕ → ℕ) (_hb : ∀ j, b j < g) (c0 : ℕ) (_hc0 : c0 ≤ 1) (ε : List ℕ),
      (∃ u ∈ Finset.range (g ^ k), carrySeq g b c0 u k = ε) →
      ((Finset.range (g ^ k)).filter (fun u => carrySeq g b c0 u k = ε)).card =
        ((widthList g b c0 ε).map (fun (w : ℕ) => w + 1)).prod ∧
      ∀ Δ : ℤ,
        ((Finset.range (g ^ k)).filter (fun u => carrySeq g b c0 u k = ε ∧ diffSum g b c0 u k = Δ)).card =
          (widthList g b c0 ε).foldr betaConv (fun D => if D = 0 then 1 else 0) Δ := by
  intro k
  induction k with
  | zero =>
    intro b _ c0 _ ε ⟨u, hu, heq⟩
    simp only [carrySeq] at heq; subst heq
    simp only [pow_zero, Finset.range_one, widthList, List.map_nil, List.prod_nil, List.foldr_nil,
      carrySeq, diffSum, true_and]
    refine ⟨by simp, fun Δ => ?_⟩
    by_cases h0 : Δ = 0
    · subst h0; simp
    · have hne : (0 : ℤ) ≠ Δ := Ne.symm h0
      simp [h0, hne]
  | succ k ih =>
    intro b hb c0 hc0 ε ⟨u_wit, hu_wit, heq_wit⟩
    simp only [carrySeq] at heq_wit
    set c1 := if dig g u_wit 0 + c0 ≤ b 0 then 0 else 1
    set ε' := carrySeq g (fun i => b (i + 1)) c1 (u_wit / g) k
    have hc1_le : c1 ≤ 1 := by dsimp [c1]; split_ifs <;> omega
    have hu'_wit : u_wit / g ∈ Finset.range (g ^ k) := by
      rw [Finset.mem_range] at hu_wit ⊢
      rw [Nat.div_lt_iff_lt_mul (by omega)]; rw [pow_succ'] at hu_wit; linarith
    have ih' := ih (fun i => b (i + 1)) (fun i => hb (i + 1)) c1 hc1_le ε' ⟨u_wit / g, hu'_wit, rfl⟩
    rw [← heq_wit]
    simp only [widthList, List.map_cons, List.prod_cons, List.foldr_cons]
    set w0 := stepWidth g (b 0) c0 c1
    set U0 := (Finset.range g).filter (fun u0 => (if u0 + c0 ≤ b 0 then 0 else 1) = c1)
    have hlo_hi : ∃ lo : ℕ, (∀ u0, u0 ∈ U0 ↔ lo ≤ u0 ∧ u0 ≤ lo + w0) ∧
        (∀ j ≤ w0, 2 * ((lo + j : ℕ) : ℤ) - ((b 0 : ℤ) + (g : ℤ) * (c1 : ℤ) - (c0 : ℤ)) =
          2 * (j : ℤ) - (w0 : ℤ)) := by
      have hb0 : b 0 < g := hb 0
      have hwit_dig : dig g u_wit 0 < g := Nat.mod_lt _ (by omega)
      by_cases hcond : dig g u_wit 0 + c0 ≤ b 0
      · have hc1_0 : c1 = 0 := by dsimp [c1]; simp [hcond]
        have hc0_le_b0 : c0 ≤ b 0 := by omega
        refine ⟨0, ?_, ?_⟩
        · intro u0; simp only [U0, Finset.mem_filter, Finset.mem_range, hc1_0, w0, stepWidth, ↓reduceIte]
          constructor
          · intro ⟨h1, h2⟩; split_ifs at h2 with hle; omega
          · intro ⟨h1, h2⟩; refine ⟨by omega, ?_⟩; have hle : u0 + c0 ≤ b 0 := (by omega); simp [hle]
        · intro j hj; simp only [hc1_0, w0, stepWidth, ↓reduceIte, zero_add, Nat.cast_zero, mul_zero, add_zero]
          have hsub : ((b 0 - c0 : ℕ) : ℤ) = (b 0 : ℤ) - (c0 : ℤ) := Nat.cast_sub hc0_le_b0
          omega
      · have hc1_1 : c1 = 1 := by dsimp [c1]; simp [hcond]
        have hbc_lt : b 0 + 1 - c0 < g := by omega
        have hlo_w0 : b 0 + 1 - c0 + (g + c0 - 2 - b 0) = g - 1 := by omega
        refine ⟨b 0 + 1 - c0, ?_, ?_⟩
        · intro u0; simp only [U0, Finset.mem_filter, Finset.mem_range, hc1_1, w0, stepWidth,
            show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]
          constructor
          · intro ⟨h1, h2⟩; split_ifs at h2 with hle; omega
          · intro ⟨h1, h2⟩; refine ⟨by omega, ?_⟩; have hle : ¬ (u0 + c0 ≤ b 0) := (by omega); simp [hle]
        · intro j hj
          simp only [hc1_1, w0, stepWidth, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, Nat.cast_one, mul_one]
          have h1 : ((b 0 + 1 - c0 : ℕ) : ℤ) = (b 0 : ℤ) + 1 - (c0 : ℤ) := by omega
          have h2 : ((g + c0 - 2 - b 0 : ℕ) : ℤ) = (g : ℤ) + (c0 : ℤ) - 2 - (b 0 : ℤ) := by omega
          rw [Nat.cast_add]; omega
    rcases hlo_hi with ⟨lo, hU0_iff, hdiff_eq⟩
    have hU0_card : U0.card = w0 + 1 := by
      have hbij : U0 = (Finset.range (w0 + 1)).image (fun j => lo + j) := by
        ext u0; rw [hU0_iff, Finset.mem_image]
        constructor
        · intro ⟨h1, h2⟩; exact ⟨u0 - lo, Finset.mem_range.2 (by omega), by omega⟩
        · rintro ⟨j, hj, rfl⟩; rw [Finset.mem_range] at hj; omega
      rw [hbij, Finset.card_image_of_injective _ (fun _ _ h => by omega), Finset.card_range]
    -- Part 1: fiber cardinality
    constructor
    · set F' := (Finset.range (g ^ k)).filter (fun u' => carrySeq g (fun i => b (i + 1)) c1 u' k = ε')
      have hbij : ((Finset.range (g ^ (k + 1))).filter
          (fun u => carrySeq g b c0 u (k + 1) = c1 :: ε')).card = (U0 ×ˢ F').card := by
        refine Finset.card_bij (fun u _ => (u % g, u / g)) ?_ ?_ ?_
        · intro u hu
          rcases Finset.mem_filter.1 hu with ⟨hu_r, hcs⟩
          simp only [carrySeq, List.cons.injEq, dig, pow_zero, Nat.div_one] at hcs
          rcases hcs with ⟨hc1_eq, hcs'⟩
          rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter, Finset.mem_range, Finset.mem_range]
          refine ⟨⟨Nat.mod_lt u (by omega), hc1_eq⟩, ⟨?_, ?_⟩⟩
          · rw [Nat.div_lt_iff_lt_mul (by omega)]; rw [Finset.mem_range, pow_succ'] at hu_r; linarith
          · rwa [hc1_eq] at hcs'
        · intro u₁ _ u₂ _ h
          have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
          have hm1 := Nat.mod_add_div u₁ g; have hm2 := Nat.mod_add_div u₂ g; dsimp at h1 h2; nlinarith
        · intro p hp
          rcases Finset.mem_product.1 hp with ⟨hp1, hp2⟩
          rcases Finset.mem_filter.1 hp1 with ⟨h1r, hc1_eq⟩
          rcases Finset.mem_filter.1 hp2 with ⟨h2r, hcs'⟩
          rw [Finset.mem_range] at h1r h2r
          refine ⟨p.1 + g * p.2, Finset.mem_filter.2 ⟨Finset.mem_range.2 ?_, ?_⟩, ?_⟩
          · rw [pow_succ']
            calc p.1 + g * p.2 < g + g * p.2 := by omega
              _ = g * (p.2 + 1) := by ring
              _ ≤ g * g ^ k := Nat.mul_le_mul_left g (by omega)
          · simp only [carrySeq, dig, pow_zero, Nat.div_one, Nat.add_mul_mod_self_left,
              Nat.mod_eq_of_lt h1r, Nat.add_mul_div_left p.1 p.2 (show 0 < g by omega), Nat.div_eq_of_lt h1r, zero_add]
            rw [hc1_eq, hcs']
          · ext
            · simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1r]
            · rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt h1r, zero_add]
      rw [hbij, Finset.card_product, hU0_card, ih'.1]
    · -- Part 2: balanced count = `betaConv`
      intro Δ
      unfold betaConv
      -- Partition by `j ∈ range (w0 + 1)` via `u = (lo + j) + g * u'`
      have hpart : ((Finset.range (g ^ (k + 1))).filter
          (fun u => carrySeq g b c0 u (k + 1) = c1 :: ε' ∧ diffSum g b c0 u (k + 1) = Δ)).card =
          ∑ j ∈ Finset.range (w0 + 1),
            ((Finset.range (g ^ k)).filter (fun u' =>
              carrySeq g (fun i => b (i + 1)) c1 u' k = ε' ∧
              diffSum g (fun i => b (i + 1)) c1 u' k = Δ + (w0 : ℤ) - 2 * (j : ℤ))).card := by
        have hbi : ∑ j ∈ Finset.range (w0 + 1),
            ((Finset.range (g ^ k)).filter (fun u' =>
              carrySeq g (fun i => b (i + 1)) c1 u' k = ε' ∧
              diffSum g (fun i => b (i + 1)) c1 u' k = Δ + (w0 : ℤ) - 2 * (j : ℤ))).card =
            ((Finset.range (w0 + 1)).biUnion (fun j =>
              ((Finset.range (g ^ k)).filter (fun u' =>
                carrySeq g (fun i => b (i + 1)) c1 u' k = ε' ∧
                diffSum g (fun i => b (i + 1)) c1 u' k = Δ + (w0 : ℤ) - 2 * (j : ℤ))).image
                (fun u' => (lo + j) + g * u'))).card := by
          rw [Finset.card_biUnion]
          · refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.card_image_of_injective _ (fun a b hab => by nlinarith)]
          · intro j₁ hj₁ j₂ hj₂ hne
            have h1lt : lo + j₁ < g := by
              have := (hU0_iff (lo + j₁)).2 ⟨by omega, by rw [Finset.mem_coe, Finset.mem_range] at hj₁; omega⟩
              exact Finset.mem_range.1 (Finset.mem_filter.1 this).1
            have h2lt : lo + j₂ < g := by
              have := (hU0_iff (lo + j₂)).2 ⟨by omega, by rw [Finset.mem_coe, Finset.mem_range] at hj₂; omega⟩
              exact Finset.mem_range.1 (Finset.mem_filter.1 this).1
            change Disjoint _ _; rw [Finset.disjoint_left]; intro x hx1 hx2
            rcases Finset.mem_image.1 hx1 with ⟨a, _, rfl⟩
            rcases Finset.mem_image.1 hx2 with ⟨b, _, hab⟩
            have hmod := congrArg (· % g) hab
            simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1lt, Nat.mod_eq_of_lt h2lt] at hmod
            exact hne (by omega)
        rw [hbi]
        congr 1; ext u
        simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
        constructor
        · intro ⟨hu_r, hcs, hds⟩
          simp only [carrySeq, List.cons.injEq, dig, pow_zero, Nat.div_one] at hcs
          rcases hcs with ⟨hc1_eq, hcs'⟩
          have hu0_mem : u % g ∈ U0 := Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.mod_lt u (by omega)), hc1_eq⟩
          have hu0_bounds := (hU0_iff (u % g)).1 hu0_mem
          set j := u % g - lo
          have hj_le : j ≤ w0 := by omega
          have hu0_eq : lo + j = u % g := by omega
          refine ⟨j, by omega, u / g, ⟨?_, ?_, ?_⟩, ?_⟩
          · rw [Nat.div_lt_iff_lt_mul (by omega)]; rw [pow_succ'] at hu_r; linarith
          · rwa [hc1_eq] at hcs'
          · simp only [diffSum, dig, pow_zero, Nat.div_one] at hds
            rw [hc1_eq, ← hu0_eq, hdiff_eq j hj_le] at hds
            omega
          · rw [hu0_eq]; exact Nat.mod_add_div u g
        · rintro ⟨j, hj, u', ⟨hu'_r, hcs', hds'⟩, rfl⟩
          have hu0_mem : lo + j ∈ U0 := (hU0_iff (lo + j)).2 ⟨by omega, by omega⟩
          rcases Finset.mem_filter.1 hu0_mem with ⟨h1r, hc1_eq⟩
          rw [Finset.mem_range] at h1r
          have hmod_eq : ((lo + j) + g * u') % g = lo + j := by
            rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1r]
          have hdiv_eq : ((lo + j) + g * u') / g = u' := by
            rw [Nat.add_mul_div_left (lo + j) u' (by omega), Nat.div_eq_of_lt h1r, zero_add]
          refine ⟨?_, ?_, ?_⟩
          · rw [pow_succ']
            calc (lo + j) + g * u' < g + g * u' := by omega
              _ = g * (u' + 1) := by ring
              _ ≤ g * g ^ k := Nat.mul_le_mul_left g (by omega)
          · simp only [carrySeq, dig, pow_zero, Nat.div_one, hmod_eq, hdiv_eq, hc1_eq, hcs']
          · simp only [diffSum, dig, pow_zero, Nat.div_one, hmod_eq, hdiv_eq, hc1_eq,
              hdiff_eq j (by omega), hds']
            omega
      rw [hpart]
      refine Finset.sum_congr rfl fun j _ => ih'.2 _
/-- Last carry `carryRec g b c0 u k` expressed directly as a function of `carrySeq g b c0 u k`. -/
lemma carryRec_eq_getLastD {g : ℕ} (hg : 2 ≤ g) :
    ∀ (k : ℕ) (b : ℕ → ℕ) (c0 u : ℕ),
      carryRec g b c0 u k = (carrySeq g b c0 u k).getLastD c0 := by
  intro k
  induction k with
  | zero => intro _ _ _; rfl
  | succ k ih =>
    intro b c0 u
    have hu : u = u % g + g * (u / g) := (Nat.mod_add_div u g).symm
    have hmod_lt : u % g < g := Nat.mod_lt u (by omega)
    have hdig0 : dig g u 0 = u % g := by simp [dig]
    conv_lhs => rw [hu]
    rw [carryRec_shift g hg b c0 (u % g) (u / g) hmod_lt k, ih]
    simp only [carrySeq, hdig0, List.getLastD_cons]

/-- **Exact `cg` and `sg` Bridge** by induction on `k`: for `u < g^k` and `u + v + c = n` (`c ≤ 1`),
`v / g^k + carryRec = n / g^k`, `cg g u v c = carrySum + cg g 0 (v / g^k) carryRec`, and
`(sg g u : ℤ) - (sg g v : ℤ) = diffSum - sg g (v / g^k)`. -/
lemma cg_and_sg_diff_eq {g : ℕ} (hg : 2 ≤ g) :
    ∀ (k n u v c : ℕ), c ≤ 1 → u < g ^ k → u + v + c = n →
      v / g ^ k + carryRec g (dig g n) c u k = n / g ^ k ∧
      cg g u v c = carrySum g (dig g n) c u k + cg g 0 (v / g ^ k) (carryRec g (dig g n) c u k) ∧
      (sg g u : ℤ) - (sg g v : ℤ) = diffSum g (dig g n) c u k - (sg g (v / g ^ k) : ℤ) := by
  intro k
  induction k with
  | zero =>
    intro n u v c _ hu hsum
    have hu0 : u = 0 := by simp at hu; omega
    subst hu0
    simp [carryRec, carrySum, diffSum, sg_zero]; omega
  | succ k ih =>
    intro n u v c hc hu hsum
    set u0 := u % g; set u' := u / g
    set v0 := v % g; set v' := v / g
    set n0 := n % g; set n' := n / g
    have hu0_lt : u0 < g := Nat.mod_lt u (by omega)
    have hv0_lt : v0 < g := Nat.mod_lt v (by omega)
    have hn0_lt : n0 < g := Nat.mod_lt n (by omega)
    have hu_eq : u = u0 + g * u' := (Nat.mod_add_div u g).symm
    have hv_eq : v = v0 + g * v' := (Nat.mod_add_div v g).symm
    have hn_eq : n = n0 + g * n' := (Nat.mod_add_div n g).symm
    set c1 := (u0 + v0 + c) / g
    have hc1_le : c1 ≤ 1 := by dsimp [c1]; rw [Nat.div_le_iff_le_mul_add_pred (by omega)]; omega
    have hstep_mod : u0 + v0 + c = n0 + g * c1 := by
      have hmod : (u0 + v0 + c) % g = n0 := by
        have h1 : (u + v + c) % g = n % g := by rw [hsum]
        rw [hu_eq, hv_eq] at h1
        have h2 : u0 + g * u' + (v0 + g * v') + c = (u0 + v0 + c) + g * (u' + v') := by ring
        rw [h2, Nat.add_mul_mod_self_left] at h1
        exact h1
      have hdiv := Nat.mod_add_div (u0 + v0 + c) g
      dsimp [c1]; omega
    have hc1_if : c1 = if u0 + c ≤ n0 then 0 else 1 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hc1_le with h0 | h1
      · rw [h0, mul_zero, add_zero] at hstep_mod; rw [h0]; split_ifs <;> omega
      · rw [h1, mul_one] at hstep_mod; rw [h1]; split_ifs <;> omega
    have hsum' : u' + v' + c1 = n' := by
      have h1 : u0 + g * u' + (v0 + g * v') + c = n0 + g * n' := by rw [← hu_eq, ← hv_eq, ← hn_eq, hsum]
      nlinarith
    have hu'_lt : u' < g ^ k := by
      dsimp [u']; rw [Nat.div_lt_iff_lt_mul (by omega)]; rw [pow_succ'] at hu; linarith
    have hdig_shift : (fun i => dig g n (i + 1)) = dig g n' := by
      funext i; unfold dig; rw [pow_succ', ← Nat.div_div_eq_div_mul]
    have hih := ih n' u' v' c1 hc1_le hu'_lt hsum'
    have hdiv_v : v / g ^ (k + 1) = v' / g ^ k := by rw [pow_succ', ← Nat.div_div_eq_div_mul]
    have hdiv_n : n / g ^ (k + 1) = n' / g ^ k := by rw [pow_succ', ← Nat.div_div_eq_div_mul]
    have hdig_n0 : dig g n 0 = n0 := by simp [dig, n0]
    have hdig_u0 : dig g u 0 = u0 := by simp [dig, u0]
    have hrec : carryRec g (dig g n) c u (k + 1) = carryRec g (dig g n') c1 u' k := by
      conv_lhs => rw [hu_eq]
      rw [carryRec_shift g hg (dig g n) c u0 u' hu0_lt k, hdig_shift, hdig_n0, ← hc1_if]
    have hcsum : carrySum g (dig g n) c u (k + 1) = c1 + carrySum g (dig g n') c1 u' k := by
      conv_lhs => rw [hu_eq]
      rw [carrySum_succ g hg (dig g n) c u0 u' k hu0_lt, hdig_shift, hdig_n0, ← hc1_if]
    have hcg : cg g u v c = c1 + cg g u' v' c1 := by
      conv_lhs => rw [hu_eq, hv_eq]
      exact cg_step hg hu0_lt hv0_lt hc u' v'
    have hsg_u : sg g u = u0 + sg g u' := by conv_lhs => rw [hu_eq]; exact sg_step hg hu0_lt u'
    have hsg_v : sg g v = v0 + sg g v' := by conv_lhs => rw [hv_eq]; exact sg_step hg hv0_lt v'
    have hdsum : diffSum g (dig g n) c u (k + 1) =
        (2 * (u0 : ℤ) - ((n0 : ℤ) + (g : ℤ) * (c1 : ℤ) - (c : ℤ))) + diffSum g (dig g n') c1 u' k := by
      simp only [diffSum, hdig_u0, hdig_n0, ← hc1_if, hdig_shift]; rfl
    refine ⟨?_, ?_, ?_⟩
    · rw [hdiv_v, hdiv_n, hrec]; exact hih.1
    · rw [hcg, hcsum, hdiv_v, hrec, hih.2.1]; omega
    · rw [hsg_u, hsg_v, hdsum, hdiv_v]
      have h2 := hih.2.2
      have hcast : (u0 : ℤ) + (v0 : ℤ) + (c : ℤ) = (n0 : ℤ) + (g : ℤ) * (c1 : ℤ) := by exact_mod_cast hstep_mod
      push_cast; linarith

/-- Helper: `cg g 0 y c = 0` whenever `y + c < g` and `c ≤ 1`. -/
lemma cg_zero_left_lt {g y c : ℕ} (hg : 2 ≤ g) (hc : c ≤ 1) (hyc : y + c < g) :
    cg g 0 y c = 0 := by
  have h := cg_step hg (x0 := 0) (y0 := y) (c := c) (by omega) (by omega) hc 0 0
  simp only [mul_zero, add_zero, zero_add] at h
  rw [h, Nat.div_eq_of_lt hyc, zero_add, cg_zero_left]

/-- Factored bridge for `u = u0 + g * u'` with `u' < g^(L - 2)` and `g^(L - 1) ≤ n < g^L`:
gives exact formulas for `cg g u (n - u) 0` and `(sg g u : ℤ) - (sg g (n - u) : ℤ)`. -/
lemma u0_tail_cg_sg {g L n u0 u' : ℕ} (hg : 2 ≤ g) (hL : 2 ≤ L)
    (hn_lo : g ^ (L - 1) ≤ n) (hn_hi : n < g ^ L)
    (hu0 : u0 < g) (hu' : u' < g ^ (L - 2)) :
    let k := L - 2
    let b : ℕ → ℕ := fun i => dig g n (i + 1)
    let c1 : ℕ := if u0 ≤ dig g n 0 then 0 else 1
    let cLast : ℕ := (carrySeq g b c1 u' k).getLastD c1
    let Δ0 : ℤ := (2 * (u0 : ℤ) - ((dig g n 0 : ℤ) + (g : ℤ) * (c1 : ℤ))) -
      ((dig g n (L - 1) : ℤ) - (cLast : ℤ))
    u0 + g * u' < n ∧
    cg g (u0 + g * u') (n - (u0 + g * u')) 0 = c1 + carrySum g b c1 u' k ∧
    (sg g (u0 + g * u') : ℤ) - (sg g (n - (u0 + g * u')) : ℤ) =
      diffSum g b c1 u' k + Δ0 := by
  dsimp only
  set k := L - 2
  set b : ℕ → ℕ := fun i => dig g n (i + 1)
  set c1 : ℕ := if u0 ≤ dig g n 0 then 0 else 1
  set cLast : ℕ := (carrySeq g b c1 u' k).getLastD c1
  have hc1_le : c1 ≤ 1 := by dsimp [c1]; split_ifs <;> omega
  have hu_lt_gl : u0 + g * u' < g ^ (L - 1) := by
    have hk1 : L - 1 = k + 1 := by dsimp [k]; omega
    rw [hk1, pow_succ']
    calc u0 + g * u' < g + g * u' := by omega
      _ = g * (u' + 1) := by ring
      _ ≤ g * g ^ k := Nat.mul_le_mul_left g (by omega)
  have hu_lt_n : u0 + g * u' < n := lt_of_lt_of_le hu_lt_gl hn_lo
  set u := u0 + g * u'
  set v := n - u
  have huv : u + v = n := Nat.add_sub_of_le (le_of_lt hu_lt_n)
  have hv0_lt : v % g < g := Nat.mod_lt v (by omega)
  have hn0_lt : dig g n 0 < g := Nat.mod_lt _ (by omega)
  have hstep0 : u0 + v % g = dig g n 0 + g * c1 := by
    have hmod : (u0 + v % g) % g = dig g n 0 := by
      have h1 : (u + v) % g = n % g := by rw [huv]
      have hv_eq : v = v % g + g * (v / g) := (Nat.mod_add_div v g).symm
      rw [hv_eq] at h1
      have h2 : u0 + g * u' + (v % g + g * (v / g)) = (u0 + v % g) + g * (u' + v / g) := by ring
      dsimp [u] at h1; rw [h2, Nat.add_mul_mod_self_left] at h1; simpa [dig] using h1
    have hdiv := Nat.mod_add_div (u0 + v % g) g
    have hq_le : (u0 + v % g) / g ≤ 1 := by have : (u0 + v % g) / g < 2 := (Nat.div_lt_iff_lt_mul (by omega)).2 (by omega); omega
    have hq_eq : (u0 + v % g) / g = c1 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hq_le with hq0 | hq1
      · rw [hq0, mul_zero, add_zero, hmod] at hdiv
        rw [hq0]; dsimp [c1]; split_ifs <;> omega
      · rw [hq1, mul_one, hmod] at hdiv
        rw [hq1]; dsimp [c1]; split_ifs <;> omega
    rw [← hq_eq, ← hmod]; exact (Nat.mod_add_div (u0 + v % g) g).symm
  have huv' : u' + v / g + c1 = n / g := by
    have hv_eq : v = v % g + g * (v / g) := (Nat.mod_add_div v g).symm
    have hn_eq : n = dig g n 0 + g * (n / g) := by simpa [dig] using (Nat.mod_add_div n g).symm
    dsimp [u] at huv; nlinarith
  have hdig_shift : dig g (n / g) = b := by
    funext i; unfold b dig; rw [Nat.div_div_eq_div_mul, ← pow_succ']
  have hbr := cg_and_sg_diff_eq hg k (n / g) u' (v / g) c1 hc1_le hu' huv'
  rw [hdig_shift] at hbr
  have hcRec_eq : carryRec g b c1 u' k = cLast := carryRec_eq_getLastD hg k b c1 u'
  have hcLast_le : cLast ≤ 1 := by rw [← hcRec_eq]; exact carryRec_le_one g b c1 hc1_le u' k
  have hn_top : (n / g) / g ^ k = dig g n (L - 1) := by
    unfold dig
    rw [Nat.div_div_eq_div_mul, ← pow_succ', show k + 1 = L - 1 by dsimp [k]; omega]
    rw [Nat.mod_eq_of_lt]
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_succ', show L - 1 + 1 = L by omega]; exact hn_hi
  have htop_lt : dig g n (L - 1) < g := Nat.mod_lt _ (by omega)
  have htop_ge1 : 1 ≤ dig g n (L - 1) := by
    rw [← hn_top, Nat.div_div_eq_div_mul, ← pow_succ', show k + 1 = L - 1 by dsimp [k]; omega]
    exact Nat.div_pos hn_lo (by positivity)
  have hv_top : (v / g) / g ^ k = dig g n (L - 1) - cLast := by
    have h1 := hbr.1; rw [hcRec_eq, hn_top] at h1; omega
  have hcg_top : cg g 0 ((v / g) / g ^ k) cLast = 0 := by
    apply cg_zero_left_lt hg hcLast_le; rw [hv_top]; omega
  refine ⟨hu_lt_n, ?_, ?_⟩
  · have hstep_cg : cg g u v 0 = c1 + cg g u' (v / g) c1 := by
      have hv_eq : v = v % g + g * (v / g) := (Nat.mod_add_div v g).symm
      have h1 := cg_step hg hu0 hv0_lt (Nat.zero_le 1) u' (v / g)
      have hdiv : (u0 + v % g + 0) / g = c1 := by
        rw [add_zero, hstep0, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hn0_lt, zero_add]
      rw [hdiv] at h1
      conv_lhs => dsimp [u]; rw [hv_eq]
      exact h1
    rw [hstep_cg, hbr.2.1, hcRec_eq, hcg_top, add_zero]
  · have hsu : sg g u = u0 + sg g u' := sg_step hg hu0 u'
    have hsv : sg g v = v % g + sg g (v / g) := by
      conv_lhs => rw [(Nat.mod_add_div v g).symm]
      exact sg_step hg hv0_lt (v / g)
    have hsg_top : sg g ((v / g) / g ^ k) = dig g n (L - 1) - cLast := by
      rw [hv_top]; exact sg_lt hg (by omega)
    have hdiff := hbr.2.2; rw [hsg_top] at hdiff
    have hstep0_z : (u0 : ℤ) + (v % g : ℤ) = (dig g n 0 : ℤ) + (g : ℤ) * (c1 : ℤ) := by
      exact_mod_cast hstep0
    have htop_z : ((dig g n (L - 1) - cLast : ℕ) : ℤ) = (dig g n (L - 1) : ℤ) - (cLast : ℤ) :=
      Nat.cast_sub (by omega)
    rw [hsu, hsv]
    push_cast at hdiff ⊢
    rw [htop_z] at hdiff
    linarith
/-- Parity-restricted subset of `Z_g(n)` using `cg g u (n - u) 0 % 2 = par`. -/
def ZgParitySet (g n par : ℕ) : Finset ℕ :=
  (Finset.Ico 1 n).filter (fun u =>
    Nat.Coprime (u % g) g ∧ sg g u = sg g (n - u) ∧ cg g u (n - u) 0 % 2 = par)

lemma piStar_lt_two' (g n : ℕ) : piStar g n < 2 := by
  unfold piStar; split_ifs <;> omega

/-- Parity helper: `diffSum` has the same parity as `(widthList ...).sum`. -/
lemma diffSum_sub_widthList_sum_even {g : ℕ} (hg : 2 ≤ g) :
    ∀ (m : ℕ) (b : ℕ → ℕ) (_hb : ∀ j, b j < g) (c0 : ℕ) (_hc0 : c0 ≤ 1) (u : ℕ),
      (diffSum g b c0 u m - ((widthList g b c0 (carrySeq g b c0 u m)).sum : ℤ)) % 2 = 0 := by
  intro m
  induction m with
  | zero => intro _ _ _ _ _; simp [diffSum, carrySeq, widthList]
  | succ m ihm =>
    intro b hb c0 hc0 u
    simp only [diffSum, carrySeq, widthList, List.sum_cons, Nat.cast_add]
    have hstep := ihm (fun i => b (i + 1)) (fun i => hb (i + 1))
      (if dig g u 0 + c0 ≤ b 0 then 0 else 1) (by split_ifs <;> omega) (u / g)
    have hb0 : b 0 < g := hb 0
    have hu0 : dig g u 0 < g := Nat.mod_lt _ (by omega)
    unfold stepWidth
    by_cases hle : dig g u 0 + c0 ≤ b 0
    · simp only [hle, ↓reduceIte] at hstep ⊢
      have hc0_le : c0 ≤ b 0 := by omega
      have hsub : ((b 0 - c0 : ℕ) : ℤ) = (b 0 : ℤ) - (c0 : ℤ) := Nat.cast_sub hc0_le
      omega
    · simp only [hle, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte] at hstep ⊢
      have hsub : ((g + c0 - 2 - b 0 : ℕ) : ℤ) = (g : ℤ) + (c0 : ℤ) - 2 - (b 0 : ℤ) := by omega
      omega

/-- **Main Target (L033): Unconditional Discharge of `hpar_count` in `lem:bgr-Zpoly`**:
For every base `g ≥ 3`, there exists `L0(g)` such that for all `L ≥ L0(g)` and every
locally admissible `n ∈ [g^{L-1}, g^L)` with `5 ≤ Nnf g n 0 L`,
`(ZgParitySet g n (piStar g n)).card ≥ (φ(g) / g^2) * (1 / (2 g^2)) * (1 / (4 g √L)) * g^L`. -/
theorem lem_bgr_Zpoly_hpar_count {g : ℕ} (hg : 3 ≤ g) :
    ∃ L0 : ℕ, ∀ {L n : ℕ}, L0 ≤ L → g ^ (L - 1) ≤ n → n < g ^ L →
      LocAdm g (M1 g) n → 5 ≤ Nnf g n 0 L →
      ((Nat.totient g : ℝ) / ((g : ℝ) ^ 2)) *
        (1 / (2 * (g : ℝ) ^ 2)) *
        (1 / (4 * (g : ℝ) * Real.sqrt (L : ℝ))) *
        ((g : ℝ) ^ L) ≤ ((ZgParitySet g n (piStar g n)).card : ℝ) := by
  have htend : Filter.Tendsto (fun k : ℕ => ((8 : ℝ) / 9) ^ k) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hpos_eps : (0 : ℝ) < 1 / (8 * (g : ℝ) ^ 4) := by positivity
  obtain ⟨K0, hK0⟩ := (Metric.tendsto_atTop.1 htend) (1 / (8 * (g : ℝ) ^ 4)) hpos_eps
  refine ⟨max (25600 * g ^ 2) (K0 + 6), ?_⟩
  intro L n hL hn_lo hn_hi hloc hnf5
  have hL_25600 : 25600 * g ^ 2 ≤ L := le_trans (le_max_left _ _) hL
  have hL_K0 : K0 + 6 ≤ L := le_trans (le_max_right _ _) hL
  set k := L - 2
  have hk_ge4 : 4 ≤ k := by omega
  have hgeo : 2 * ((8 : ℝ) / 9) ^ k ≤ 1 / (4 * (g : ℝ) ^ 4) := by
    have h1 := hK0 k (by omega)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
    have h2 : 2 * (1 / (8 * (g : ℝ) ^ 4)) = 1 / (4 * (g : ℝ) ^ 4) := by ring
    linarith
  set b : ℕ → ℕ := fun i => dig g n (i + 1)
  have hb : ∀ j, b j < g := fun j => Nat.mod_lt _ (by omega)
  have hex_nf : ∃ j0 : ℕ, j0 + 3 ≤ k ∧ IsNonFlat g (b j0) (b (j0 + 1)) := by
    unfold Nnf countNonFlat at hnf5
    simp only [Nat.sub_zero, zero_add] at hnf5
    set S_nf := (Finset.range (L - 1)).filter (fun j => IsNonFlat g (digit g n j) (digit g n (j + 1)))
    set B_bdry : Finset ℕ := {0, L - 3, L - 2}
    have hB_card : B_bdry.card ≤ 3 := by
      calc ({0, L - 3, L - 2} : Finset ℕ).card
          ≤ ({L - 3, L - 2} : Finset ℕ).card + 1 := Finset.card_insert_le _ _
        _ ≤ (({L - 2} : Finset ℕ).card + 1) + 1 := by gcongr; exact Finset.card_insert_le _ _
        _ = 3 := by simp
    have hne : (S_nf \ B_bdry).Nonempty := by
      rw [← Finset.card_pos]
      have := Finset.card_sdiff_add_card_inter S_nf B_bdry
      have := Finset.card_le_card (Finset.inter_subset_right (s₁ := S_nf) (s₂ := B_bdry))
      omega
    rcases hne with ⟨j, hj⟩
    rcases Finset.mem_sdiff.1 hj with ⟨hj_nf, hj_not⟩
    rcases Finset.mem_filter.1 hj_nf with ⟨hj_r, hnf_j⟩
    have hj_lt : j < L - 1 := Finset.mem_range.1 hj_r
    simp only [B_bdry, Finset.mem_insert, Finset.mem_singleton, not_or] at hj_not
    refine ⟨j - 1, by omega, ?_⟩
    have h1 : j - 1 + 1 = j := by omega
    have h2 : j - 1 + 1 + 1 = j + 1 := by omega
    simpa [b, dig_eq_digit, h1, h2] using hnf_j
  rcases hex_nf with ⟨j0, hj0, hnf_j0⟩
  set U0_cop := (Finset.range g).filter (fun u0 => Nat.Coprime u0 g)
  have hU0_card : U0_cop.card = Nat.totient g := by
    rw [Nat.totient_eq_card_coprime]; congr 1; ext u0; simp [U0_cop, Nat.coprime_comm]
  set Z := ZgParitySet g n (piStar g n)
  have hpi_lt : piStar g n < 2 := piStar_lt_two' g n
  have hper_u0 : ∀ u0 ∈ U0_cop,
      (1 / (2 * (g : ℝ) ^ 2)) * (1 / (4 * (g : ℝ) * Real.sqrt (L : ℝ))) * ((g : ℝ) ^ k) ≤
      (((Finset.range (g ^ k)).filter (fun u' => u0 + g * u' ∈ Z)).card : ℝ) := by
    intro u0 hu0
    rcases Finset.mem_filter.1 hu0 with ⟨hu0_r, hcop_u0⟩
    have hu0_lt : u0 < g := Finset.mem_range.1 hu0_r
    have hu0_pos : 1 ≤ u0 := by
      by_contra h0; have hu0_0 : u0 = 0 := by omega
      rw [hu0_0, Nat.coprime_zero_left] at hcop_u0; omega
    set c1 : ℕ := if u0 ≤ dig g n 0 then 0 else 1
    have hc1_le : c1 ≤ 1 := by dsimp [c1]; split_ifs <;> omega
    set par' : ℕ := (piStar g n + c1) % 2
    have hpar'_lt : par' < 2 := Nat.mod_lt _ (by norm_num)
    set G_u' := (Finset.range (g ^ k)).filter (fun u' =>
      carrySum g b c1 u' k % 2 = par' ∧ L / 2 ≤ k - zeroWidthCount g b c1 u' k)
    have hG_card : (1 / (2 * (g : ℝ) ^ 2)) * (g : ℝ) ^ k ≤ (G_u'.card : ℝ) := by
      set P_set := (Finset.range (g ^ k)).filter (fun u' => carrySum g b c1 u' k % 2 = par')
      set B_set := (Finset.range (g ^ k)).filter (fun u' => k - zeroWidthCount g b c1 u' k < (k + 2) / 2)
      have hP := parity_count_lower hg b hb hc1_le hpar'_lt hj0 hnf_j0
      have hB := bad_width_count_upper hg hk_ge4 hgeo b hb c1 hc1_le
      have hsub : P_set \ B_set ⊆ G_u' := by
        intro u' hu'
        rcases Finset.mem_sdiff.1 hu' with ⟨h1, h2⟩
        rcases Finset.mem_filter.1 h1 with ⟨hr, hp⟩
        refine Finset.mem_filter.2 ⟨hr, hp, ?_⟩
        have hnotB : ¬ (k - zeroWidthCount g b c1 u' k < (k + 2) / 2) := by
          intro hbad; exact h2 (Finset.mem_filter.2 ⟨hr, hbad⟩)
        have : (k + 2) / 2 = L / 2 := by dsimp [k]; omega
        omega
      have hcard_le : (P_set.card : ℝ) - (B_set.card : ℝ) ≤ (G_u'.card : ℝ) := by
        have h1 : (P_set \ B_set).card ≤ G_u'.card := Finset.card_le_card hsub
        have h2 : P_set.card ≤ (P_set \ B_set).card + B_set.card := by
          have := Finset.card_sdiff_add_card_inter P_set B_set
          have := Finset.card_le_card (Finset.inter_subset_right (s₁ := P_set) (s₂ := B_set))
          omega
        have h1r : ((P_set \ B_set).card : ℝ) ≤ (G_u'.card : ℝ) := by exact_mod_cast h1
        have h2r : (P_set.card : ℝ) ≤ ((P_set \ B_set).card : ℝ) + (B_set.card : ℝ) := by exact_mod_cast h2
        linarith
      have halg : (1 / (g : ℝ) ^ 2) * (g : ℝ) ^ k - (1 / (2 * (g : ℝ) ^ 2)) * (g : ℝ) ^ k =
          (1 / (2 * (g : ℝ) ^ 2)) * (g : ℝ) ^ k := by ring
      linarith
    set E_good := G_u'.image (fun u' => carrySeq g b c1 u' k)
    have hG_part : (G_u'.card : ℝ) = ∑ ε ∈ E_good,
        (((Finset.range (g ^ k)).filter (fun u' => carrySeq g b c1 u' k = ε)).card : ℝ) := by
      have hnat : G_u'.card = ∑ ε ∈ E_good,
          ((Finset.range (g ^ k)).filter (fun u' => carrySeq g b c1 u' k = ε)).card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext u'; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_image, E_good]
          constructor
          · intro hu'; exact ⟨carrySeq g b c1 u' k, ⟨u', hu', rfl⟩, (Finset.mem_filter.1 hu').1, rfl⟩
          · rintro ⟨ε, ⟨w, hw, rfl⟩, hu'_r, hcs_eq⟩
            rcases Finset.mem_filter.1 hw with ⟨_, hpar_w, hzw_w⟩
            refine Finset.mem_filter.2 ⟨hu'_r, ?_, ?_⟩
            · rw [← carrySeq_sum_eq_carrySum (by omega), hcs_eq, carrySeq_sum_eq_carrySum (by omega)]; exact hpar_w
            · rw [← widthList_nonzero_count (by omega), hcs_eq, widthList_nonzero_count (by omega)]; exact hzw_w
        · intro ε₁ _ ε₂ _ hne
          change Disjoint _ _; rw [Finset.disjoint_left]; intro u' h1 h2
          exact hne ((Finset.mem_filter.1 h1).2.symm.trans (Finset.mem_filter.1 h2).2)
      exact_mod_cast hnat
    have hfiber_lb : ∀ ε ∈ E_good,
        (1 / (4 * (g : ℝ) * Real.sqrt (L : ℝ))) *
          (((Finset.range (g ^ k)).filter (fun u' => carrySeq g b c1 u' k = ε)).card : ℝ) ≤
        (((Finset.range (g ^ k)).filter (fun u' => carrySeq g b c1 u' k = ε ∧ u0 + g * u' ∈ Z)).card : ℝ) := by
      intro ε hε
      rcases Finset.mem_image.1 hε with ⟨w, hw, rfl⟩
      rcases Finset.mem_filter.1 hw with ⟨hw_r, hpar_w, hzw_w⟩
      set ε := carrySeq g b c1 w k
      have hfib := fiber_betaConv_eq (by omega) k b hb c1 hc1_le ε ⟨w, hw_r, rfl⟩
      set cLast := ε.getLastD c1
      have hcLast_le : cLast ≤ 1 := by
        dsimp [cLast, ε]; rw [← carryRec_eq_getLastD (by omega)]; exact carryRec_le_one g b c1 hc1_le w k
      set Δ0 : ℤ := (2 * (u0 : ℤ) - ((dig g n 0 : ℤ) + (g : ℤ) * (c1 : ℤ))) -
        ((dig g n (L - 1) : ℤ) - (cLast : ℤ))
      have hsub_Z : (Finset.range (g ^ k)).filter (fun u' => carrySeq g b c1 u' k = ε ∧ diffSum g b c1 u' k = -Δ0) ⊆
          (Finset.range (g ^ k)).filter (fun u' => carrySeq g b c1 u' k = ε ∧ u0 + g * u' ∈ Z) := by
        intro u' hu'
        rcases Finset.mem_filter.1 hu' with ⟨hu'_r, hcs_eq, hds_eq⟩
        refine Finset.mem_filter.2 ⟨hu'_r, hcs_eq, ?_⟩
        have hbr := u0_tail_cg_sg (by omega) (by omega) hn_lo hn_hi hu0_lt (Finset.mem_range.1 hu'_r)
        dsimp only at hbr
        have hcL_eq : (carrySeq g b c1 u' k).getLastD c1 = cLast := by rw [hcs_eq]
        refine Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨by omega, hbr.1⟩, ?_, ?_, ?_⟩
        · have hmod_u : (u0 + g * u') % g = u0 := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu0_lt]
          rw [hmod_u]; exact hcop_u0
        · have hdiff : (sg g (u0 + g * u') : ℤ) - (sg g (n - (u0 + g * u')) : ℤ) =
              diffSum g b c1 u' k + ((2 * (u0 : ℤ) - ((dig g n 0 : ℤ) + (g : ℤ) * (c1 : ℤ))) -
                ((dig g n (L - 1) : ℤ) - ((carrySeq g b c1 u' k).getLastD c1 : ℤ))) := hbr.2.2
          rw [hcL_eq, hds_eq] at hdiff; dsimp only [Δ0] at hdiff; omega
        · rw [hbr.2.1, ← carrySeq_sum_eq_carrySum (by omega), hcs_eq, carrySeq_sum_eq_carrySum (by omega)]
          omega
      set ws := widthList g b c1 ε
      have hws_len : ws.length ≤ L := by rw [widthList_length, carrySeq_length]; omega
      have hcs_le1 : ∀ c ∈ ε, c ≤ 1 := by
        have hmem_cs : ∀ (m : ℕ) (b' : ℕ → ℕ) (c0' u' : ℕ), ∀ c ∈ carrySeq g b' c0' u' m, c ≤ 1 := by
          intro m; induction m with
          | zero => intro _ _ _ _ hc; cases hc
          | succ m ihm =>
            intro b' c0' u' c hc; simp only [carrySeq, List.mem_cons] at hc
            rcases hc with rfl | hrest
            · split_ifs <;> omega
            · exact ihm _ _ _ c hrest
        exact hmem_cs k b c1 w
      have hws_le : ∀ w' ∈ ws, w' ≤ g - 1 := widthList_le (by omega) b hb c1 hc1_le ε hcs_le1
      have hws_m : L / 2 ≤ (ws.filter (fun (w' : ℕ) => decide (1 ≤ w'))).length := by
        dsimp [ws, ε]; rw [widthList_nonzero_count (by omega)]; exact hzw_w
      have hΔ_abs : |-Δ0| ≤ 2 * (g : ℤ) := by
        have hn0_lt : dig g n 0 < g := Nat.mod_lt _ (by omega)
        have hntop_lt : dig g n (L - 1) < g := Nat.mod_lt _ (by omega)
        rw [abs_neg, abs_le]; by_cases hc : u0 ≤ dig g n 0 <;> simp only [Δ0, c1, hc, ↓reduceIte, Nat.cast_zero, Nat.cast_one, mul_zero, mul_one] <;> omega
      have hΔ_par : (-Δ0 - (ws.sum : ℤ)) % 2 = 0 := by
        have hds_par : (diffSum g b c1 w k - (ws.sum : ℤ)) % 2 = 0 := diffSum_sub_widthList_sum_even (by omega) k b hb c1 hc1_le w
        have hbr := u0_tail_cg_sg (by omega) (by omega) hn_lo hn_hi hu0_lt (Finset.mem_range.1 hw_r)
        dsimp only at hbr
        set u_w := u0 + g * w
        set v_w := n - u_w
        have huv_w : u_w + v_w = n := Nat.add_sub_of_le (le_of_lt hbr.1)
        have hsum_id := sg_add_carries (g := g) (by omega) (u_w + v_w) u_w v_w 0 rfl (Nat.zero_le 1)
        simp only [add_zero, huv_w] at hsum_id
        have heven_sum : (sg g n + (g - 1) * cg g u_w v_w 0) % 2 = 0 := by
          by_cases hgev : g % 2 = 0
          · have hpi_eq : piStar g n = sg g n % 2 := by simp [piStar, hgev]
            have hcg_w : cg g u_w v_w 0 = c1 + carrySum g b c1 w k := hbr.2.1
            have hcg_par : cg g u_w v_w 0 % 2 = sg g n % 2 := by rw [hcg_w]; omega
            have hg1_odd : (g - 1) % 2 = 1 := by omega
            rw [Nat.add_mod, Nat.mul_mod, hg1_odd, hcg_par, one_mul, Nat.mod_mod]; omega
          · rcases hloc with ⟨x, y, hsum_mod, _, _, hxy_mod, _⟩
            have h2_g1 : 2 ∣ g - 1 := Nat.dvd_of_mod_eq_zero (by omega)
            have h2_mod : 2 ∣ g ^ (M1 g).r * (g - 1) := dvd_mul_of_dvd_right h2_g1 _
            have hxy2 : x % 2 = y % 2 := by
              have h1 := congrArg (· % 2) hxy_mod
              rw [Nat.mod_mod_of_dvd _ h2_g1, Nat.mod_mod_of_dvd _ h2_g1] at h1; exact h1
            have hn2 : n % 2 = 0 := by
              have h1 := congrArg (· % 2) hsum_mod
              rw [Nat.mod_mod_of_dvd _ h2_mod, Nat.mod_mod_of_dvd _ h2_mod] at h1
              omega
            have hsg_mod2 : ∀ m : ℕ, sg g m % 2 = m % 2 := by
              intro m; induction m using Nat.strong_induction_on with
              | _ m ihm =>
                by_cases hm : m < g
                · rw [sg_lt (by omega) hm]
                · have hm_eq : m = m % g + g * (m / g) := (Nat.mod_add_div m g).symm
                  have hdiv_lt : m / g < m := Nat.div_lt_self (by omega) (by omega)
                  have hsg_s : sg g m = m % g + sg g (m / g) := by
                    conv_lhs => rw [hm_eq]; exact sg_step (by omega) (Nat.mod_lt m (by omega)) (m / g)
                  have hih := ihm (m / g) hdiv_lt
                  have hg_odd : g % 2 = 1 := by omega
                  have hm_mod2 : m % 2 = (m % g + (m / g)) % 2 := by
                    conv_lhs => rw [hm_eq]
                    rw [Nat.add_mod, Nat.mul_mod, hg_odd, one_mul, Nat.mod_mod, ← Nat.add_mod]
                  omega
            have hsgn2 : sg g n % 2 = 0 := by rw [hsg_mod2, hn2]
            have hg1_ev : (g - 1) % 2 = 0 := by omega
            rw [Nat.add_mod, Nat.mul_mod, hg1_ev, zero_mul, Nat.zero_mod]; omega
        have hdiff_w : (sg g u_w : ℤ) - (sg g v_w : ℤ) = diffSum g b c1 w k + Δ0 := hbr.2.2
        have hsum_z : (sg g u_w : ℤ) + (sg g v_w : ℤ) = (sg g n : ℤ) + (((g - 1) * cg g u_w v_w 0 : ℕ) : ℤ) := by
          exact_mod_cast hsum_id
        have heven_z : ((sg g n : ℤ) + (((g - 1) * cg g u_w v_w 0 : ℕ) : ℤ)) % 2 = 0 := by
          exact_mod_cast heven_sum
        omega
      have hlow := peaked_betaConv_point_lower hg hL_25600 ws hws_len hws_le hws_m (-Δ0) hΔ_abs hΔ_par
      dsimp only at hlow
      rw [← hfib.1, ← hfib.2 (-Δ0)] at hlow
      refine le_trans hlow ?_
      exact_mod_cast Finset.card_le_card hsub_Z
    have hsum_fib : (1 / (4 * (g : ℝ) * Real.sqrt (L : ℝ))) * (G_u'.card : ℝ) ≤
        (((Finset.range (g ^ k)).filter (fun u' => u0 + g * u' ∈ Z)).card : ℝ) := by
      calc (1 / (4 * (g : ℝ) * Real.sqrt (L : ℝ))) * (G_u'.card : ℝ)
          = ∑ ε ∈ E_good, (1 / (4 * (g : ℝ) * Real.sqrt (L : ℝ))) *
              (((Finset.range (g ^ k)).filter (fun u' => carrySeq g b c1 u' k = ε)).card : ℝ) := by
            rw [hG_part, Finset.mul_sum]
        _ ≤ ∑ ε ∈ E_good,
              (((Finset.range (g ^ k)).filter (fun u' => carrySeq g b c1 u' k = ε ∧ u0 + g * u' ∈ Z)).card : ℝ) :=
            Finset.sum_le_sum hfiber_lb
        _ ≤ (((Finset.range (g ^ k)).filter (fun u' => u0 + g * u' ∈ Z)).card : ℝ) := by
            have hnat : ∑ ε ∈ E_good,
                ((Finset.range (g ^ k)).filter (fun u' => carrySeq g b c1 u' k = ε ∧ u0 + g * u' ∈ Z)).card ≤
                ((Finset.range (g ^ k)).filter (fun u' => u0 + g * u' ∈ Z)).card := by
              rw [← Finset.card_biUnion]
              · apply Finset.card_le_card
                intro u' hu'
                rcases Finset.mem_biUnion.1 hu' with ⟨_, _, hu'f⟩
                rcases Finset.mem_filter.1 hu'f with ⟨hr, _, hZ⟩
                exact Finset.mem_filter.2 ⟨hr, hZ⟩
              · intro ε₁ _ ε₂ _ hne
                change Disjoint _ _; rw [Finset.disjoint_left]; intro u' h1 h2
                exact hne ((Finset.mem_filter.1 h1).2.1.symm.trans (Finset.mem_filter.1 h2).2.1)
            exact_mod_cast hnat
    have h1 := mul_le_mul_of_nonneg_left hG_card (by positivity : (0 : ℝ) ≤ 1 / (4 * (g : ℝ) * Real.sqrt (L : ℝ)))
    linarith
  have hdisj_u0 : (∑ u0 ∈ U0_cop,
      ((Finset.range (g ^ k)).filter (fun u' => u0 + g * u' ∈ Z)).card) ≤ Z.card := by
    have hbi : ∑ u0 ∈ U0_cop, ((Finset.range (g ^ k)).filter (fun u' => u0 + g * u' ∈ Z)).card =
        (U0_cop.biUnion (fun u0 =>
          ((Finset.range (g ^ k)).filter (fun u' => u0 + g * u' ∈ Z)).image (fun u' => u0 + g * u'))).card := by
      rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun u0 _ => ?_
        rw [Finset.card_image_of_injective _ (fun a b hab => by nlinarith)]
      · intro u₁ hu₁ u₂ hu₂ hne
        have h1lt : u₁ < g := Finset.mem_range.1 (Finset.mem_filter.1 hu₁).1
        have h2lt : u₂ < g := Finset.mem_range.1 (Finset.mem_filter.1 hu₂).1
        change Disjoint _ _; rw [Finset.disjoint_left]; intro x hx1 hx2
        rcases Finset.mem_image.1 hx1 with ⟨a, _, rfl⟩
        rcases Finset.mem_image.1 hx2 with ⟨b, _, hab⟩
        have hmod := congrArg (· % g) hab
        simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1lt, Nat.mod_eq_of_lt h2lt] at hmod
        exact hne hmod.symm
    rw [hbi]
    apply Finset.card_le_card
    intro x hx
    rcases Finset.mem_biUnion.1 hx with ⟨u0, _, hxu⟩
    rcases Finset.mem_image.1 hxu with ⟨u', hu', rfl⟩
    exact (Finset.mem_filter.1 hu').2
  have hsum_all : (Nat.totient g : ℝ) *
      ((1 / (2 * (g : ℝ) ^ 2)) * (1 / (4 * (g : ℝ) * Real.sqrt (L : ℝ))) * ((g : ℝ) ^ k)) ≤ (Z.card : ℝ) := by
    calc (Nat.totient g : ℝ) *
          ((1 / (2 * (g : ℝ) ^ 2)) * (1 / (4 * (g : ℝ) * Real.sqrt (L : ℝ))) * ((g : ℝ) ^ k))
        = ∑ _u0 ∈ U0_cop,
            ((1 / (2 * (g : ℝ) ^ 2)) * (1 / (4 * (g : ℝ) * Real.sqrt (L : ℝ))) * ((g : ℝ) ^ k)) := by
          rw [Finset.sum_const, hU0_card, nsmul_eq_mul]
      _ ≤ ∑ u0 ∈ U0_cop, (((Finset.range (g ^ k)).filter (fun u' => u0 + g * u' ∈ Z)).card : ℝ) :=
          Finset.sum_le_sum hper_u0
      _ ≤ (Z.card : ℝ) := by exact_mod_cast hdisj_u0
  have hpowL : (g : ℝ) ^ L = (g : ℝ) ^ 2 * (g : ℝ) ^ k := by
    have : L = 2 + k := by dsimp [k]; omega
    conv_lhs => rw [this, pow_add]
  have hg0 : (g : ℝ) ≠ 0 := by exact_mod_cast (show g ≠ 0 by omega)
  have halg : ((Nat.totient g : ℝ) / ((g : ℝ) ^ 2)) *
      (1 / (2 * (g : ℝ) ^ 2)) * (1 / (4 * (g : ℝ) * Real.sqrt (L : ℝ))) * ((g : ℝ) ^ L) =
      (Nat.totient g : ℝ) *
      ((1 / (2 * (g : ℝ) ^ 2)) * (1 / (4 * (g : ℝ) * Real.sqrt (L : ℝ))) * ((g : ℝ) ^ k)) := by
    rw [hpowL]; field_simp [hg0]
  rw [halg]; exact hsum_all

/-- **Paper: D9 §4.8, Lemma `lem:bgr-Zpoly` (COMPLETELY UNCONDITIONAL)**:
For every base `g ≥ 3`, there exists `L_0(g)` such that for every `L ≥ L_0(g)` and every
locally admissible `n ∈ [g^{L-1}, g^L)` with `5 ≤ N_nf(n)`,
`Z_g(n) ≥ (φ(g) / (8 g^5)) * (g^L / √L)`.
All hypotheses `hpar_count` from `D9M2CaseSplitWhole.lem_bgr_Zpoly_lower_bound` are discharged. -/
theorem lem_bgr_Zpoly_unconditional {g : ℕ} (hg : 3 ≤ g) :
    ∃ L0 : ℕ, ∀ {L n : ℕ}, L0 ≤ L → g ^ (L - 1) ≤ n → n < g ^ L →
      LocAdm g (M1 g) n → 5 ≤ Nnf g n 0 L →
      (Nat.totient g : ℝ) / (8 * (g : ℝ) ^ 5) * ((g : ℝ) ^ L / Real.sqrt (L : ℝ)) ≤ (Zg g n : ℝ) := by
  obtain ⟨L0, hL0⟩ := lem_bgr_Zpoly_hpar_count hg
  refine ⟨max L0 1, fun {L n} hL hn_lo hn_hi hloc hnf5 => ?_⟩
  have hL1 : 1 ≤ L := le_trans (le_max_right _ _) hL
  have hpar := hL0 (le_trans (le_max_left _ _) hL) hn_lo hn_hi hloc hnf5
  have hsub : (ZgParitySet g n (piStar g n)).card ≤ Zg g n := by
    unfold ZgParitySet Zg
    refine Finset.card_le_card fun u hu => ?_
    rcases Finset.mem_filter.1 hu with ⟨hu_Ico, hcop_u0, hbal, hcg_par⟩
    rcases Finset.mem_Ico.1 hu_Ico with ⟨hu1, hun⟩
    have hcar_eq : totalCarries g L n u = cg g u (n - u) 0 := by
      have h1 := sg_add_sg_sub_eq_carries (by omega) hn_hi (le_of_lt hun)
      have h2 := sg_add_carries (g := g) (by omega) (u + (n - u)) u (n - u) 0 rfl (Nat.zero_le 1)
      simp only [add_zero, Nat.add_sub_of_le (le_of_lt hun)] at h2
      have hg1 : 0 < g - 1 := by omega
      have hmul : (g - 1) * totalCarries g L n u = (g - 1) * cg g u (n - u) 0 := by omega
      exact Nat.eq_of_mul_eq_mul_left hg1 hmul
    have hu0_dig : Nat.Coprime (digit g u 0) g := by simpa [digit] using hcop_u0
    have hsel := (zpoly_parity_selection (by omega) hn_hi hloc hu1 hun hu0_dig hbal).2.2.2
    rw [hcar_eq] at hsel
    exact Finset.mem_filter.2 ⟨hu_Ico, hsel hcg_par, hbal⟩
  have hsub_r : ((ZgParitySet g n (piStar g n)).card : ℝ) ≤ (Zg g n : ℝ) := by exact_mod_cast hsub
  have hg0 : (g : ℝ) ≠ 0 := by exact_mod_cast (show g ≠ 0 by omega)
  have hL0_pos : (0 : ℝ) < Real.sqrt (L : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hL1)
  have halg : (Nat.totient g : ℝ) / (8 * (g : ℝ) ^ 5) * ((g : ℝ) ^ L / Real.sqrt (L : ℝ)) =
      ((Nat.totient g : ℝ) / ((g : ℝ) ^ 2)) *
        (1 / (2 * (g : ℝ) ^ 2)) *
        (1 / (4 * (g : ℝ) * Real.sqrt (L : ℝ))) *
        ((g : ℝ) ^ L) := by
    field_simp [hg0, hL0_pos.ne']; ring
  rw [halg]
  exact le_trans hpar hsub_r

#print axioms peaked_betaConv_point_lower
#print axioms zero_width_mgf_le
#print axioms fiber_betaConv_eq
#print axioms lem_bgr_Zpoly_hpar_count
#print axioms lem_bgr_Zpoly_unconditional

end DigitSums.D9M2ZpolyUncond
