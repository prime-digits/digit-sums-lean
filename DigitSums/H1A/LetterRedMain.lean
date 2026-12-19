import Mathlib
import DigitSums.H1A.LetterRedTop
import DigitSums.H1A.LetterRedDecomp
import DigitSums.H1A.LetterRedFinal
import DigitSums.H1A.GapLetterClose
/-!
# `LetterReduction` from the short-interval minor-arc bound

`prop_gap_v43_of_minor : MinorAPBound → BoxMajorBound → GapClose.prop_gap_v43`, hence
`letterReduction_of_minor : MinorAPBound → GapLetter.LetterReduction`.

Organisation (v4.3 ll. 887–1111, `b = 2`): the sum is split into top cells `t` and middle
patterns `p ⊆ [G, n − l)` (`G = l + 3κ + 2`, `κ = ⌊gapY n⌋`); the low bits, the scalar and the
indicator of the pattern form a weight of `m mod 2^G`; the high bits are constant on the top cell.
Each piece is bounded by `top_cell` (Fejér smoothing + dichotomy).  The constants are tied so that
the pattern count `(n+1)^w` and the Fourier mass `(8(κ+1))^w` (`w ≤ Z(n)/(16(cI+1))`) cost
`exp(5 gapY/(16(cI+1)))`, absorbed by the saving `exp(−c₂ gapY)` once `(cI+1) c₂ ≥ 4`.
-/

namespace LetterRed

open Finset DigitSums.H1A.Spec DigitSums.H1A.InternalSpecs D40dSampler
open scoped BigOperators

noncomputable section

lemma walshChar_norm' {n : ℕ} (S x : Word n) : ‖walshChar S x‖ = 1 := by
  unfold walshChar; split_ifs <;> simp

/-- The middle pattern of a mask. -/
def pat {n : ℕ} (G T : ℕ) (S : Word n) : Finset ℕ := (supp S).filter (fun i => G ≤ i ∧ i < T)

/-- Weight of `m mod 2^G` on the top cell `t` for the pattern `p`. -/
def hfun (n l G : ℕ) (sc : Label → ℂ) (mask : Label → Word n) (t : ℕ) (p : Finset ℕ) (x : ℕ) : ℂ :=
  if (x % 2 ^ l, t) ∈ cells n l ∧ pat G (n - l) (mask (x % 2 ^ l, t)) = p then
    sc (x % 2 ^ l, t) *
      (∏ i ∈ (supp (mask (x % 2 ^ l, t))).filter (fun i => i < G), sqw i x) *
      (∏ i ∈ (supp (mask (x % 2 ^ l, t))).filter (fun i => n - l ≤ i), sqw i (t * 2 ^ (n - l)))
  else 0

lemma prod_sqw_norm (T : Finset ℕ) (f : ℕ → ℕ) : ‖∏ i ∈ T, sqw i (f i)‖ = 1 := by
  rw [norm_prod]; exact prod_eq_one fun i _ => sqw_norm _ _

lemma hfun_norm_le {n l G : ℕ} {sc : Label → ℂ} {mask : Label → Word n}
    (hsc : ∀ z ∈ cells n l, ‖sc z‖ ≤ 1) (t : ℕ) (p : Finset ℕ) (x : ℕ) :
    ‖hfun n l G sc mask t p x‖ ≤ 1 := by
  unfold hfun
  split_ifs with h
  · rw [norm_mul, norm_mul, prod_sqw_norm _ (fun _ => x), prod_sqw_norm _ (fun _ => t * 2 ^ (n - l))]
    simpa using hsc _ h.1
  · simp

lemma cell_identity {n l G : ℕ} (hlG : l ≤ G) (hG : G ≤ n - l) (sc : Label → ℂ)
    (mask : Label → Word n) (P : Finset (Finset ℕ)) {m t : ℕ} (hm : m < 2 ^ n)
    (hmt : m / 2 ^ (n - l) = t) (hP : pat G (n - l) (mask (label n l m)) ∈ P) :
    sc (label n l m) * walshChar (mask (label n l m)) (bits n m) =
      ∑ p ∈ P, hfun n l G sc mask t p (m % 2 ^ G) * ∏ i ∈ p, sqw i m := by
  have hlab : label n l m = (m % 2 ^ l, t) := by unfold label; rw [hmt]
  have hmod : m % 2 ^ G % 2 ^ l = m % 2 ^ l := Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hlG)
  have hcell : (m % 2 ^ l, t) ∈ cells n l := by
    rw [← hlab]; exact mem_image_of_mem _ (mem_range.2 hm)
  rw [hlab] at hP ⊢
  unfold hfun
  simp_rw [hmod]
  simp only [hcell, true_and]
  simp_rw [ite_mul, zero_mul]
  rw [sum_ite_eq P (pat G (n - l) (mask (m % 2 ^ l, t))), if_pos hP]
  rw [walsh_split hG _ hmt]
  unfold pat
  ring

theorem prop_gap_v43_of_minor (hmin : MinorAPBound) (hbox : GapLetter.BoxMajorBound) :
    GapClose.prop_gap_v43 := by
  obtain ⟨c₁, hc₁, K, D, htop⟩ := top_cell hmin hbox
  set c₂ := min c₁ (Real.log 2) with hc₂def
  have hc₂ : 0 < c₂ := lt_min hc₁ (Real.log_pos (by norm_num))
  obtain ⟨M₀, hM₀⟩ := poly_exp_bounded (c₂ / 2) (by linarith) (D + 1)
  set cI : ℕ := ⌈4 / c₂⌉₊ with hcIdef
  have hcI : 4 ≤ ((cI : ℝ) + 1) * c₂ := by
    have h1 : 4 / c₂ ≤ (cI : ℝ) := Nat.le_ceil _
    rw [div_le_iff₀ hc₂] at h1; nlinarith
  obtain ⟨n₀, hn₀⟩ : ∃ n₀ : ℕ, n₀ = 10 ^ 8 := ⟨_, rfl⟩
  set Cmain : ℝ := (|K| + 38) * Real.exp c₂ * M₀
  set Csmall : ℝ := ((n₀ : ℝ) + 2) * Real.exp (2 * n₀)
  set Cn : ℕ := ⌈max Cmain Csmall⌉₊
  have hCn : max Cmain Csmall ≤ (Cn : ℝ) + 1 := by
    have := Nat.le_ceil (max Cmain Csmall); linarith
  refine ⟨1 / 16384, by norm_num, cI, Cn, ?_⟩
  intro n hn k u H l hl h2l sc mask hsc hmask hwt L U j hL hLU hU
  have hl' : 16384 * l ≤ n := by
    have : (16384 : ℝ) * l ≤ n := by linarith
    exact_mod_cast this
  -- the summand, with the twist written as `e((j/2^u) m)`
  have hsum_rw : ∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U),
      ((weightDn m : ℝ) : ℂ) * (sc (label n l m) * walshChar (mask (label n l m)) (bits n m)) *
        eC (((j : ℝ) * (m : ℝ)) / H) =
      ∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U),
      ((weightDn m : ℝ) : ℂ) * (sc (label n l m) * walshChar (mask (label n l m)) (bits n m)) *
        eC ((j : ℝ) / 2 ^ u * m) := by
    refine sum_congr rfl fun m _ => ?_; congr 2; ring
  rw [hsum_rw]
  by_cases hsmall : n < n₀
  · -- trivial bound
    have htriv : ‖(∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U),
        ((weightDn m : ℝ) : ℂ) * (sc (label n l m) * walshChar (mask (label n l m)) (bits n m)) *
          eC ((j : ℝ) / 2 ^ u * m)) / (2 : ℂ) ^ n‖ ≤ (n : ℝ) + 2 := by
      rw [norm_div, norm_pow, Complex.norm_ofNat, div_le_iff₀ (by positivity)]
      calc _ ≤ ∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U), ((n : ℝ) + 2) := by
            refine le_trans (norm_sum_le _ _) (sum_le_sum fun m hm => ?_)
            have hm' := mem_range.1 (mem_filter.1 hm).1
            rw [norm_mul, norm_mul, norm_mul, eC_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
              walshChar_norm', mul_one]
            have := hsc (label n l m) (mem_image_of_mem _ (mem_range.2 hm'))
            calc |weightDn m| * ‖sc (label n l m)‖ ≤ ((n : ℝ) + 2) * 1 :=
                  mul_le_mul (abs_weightDn_le' hm') this (norm_nonneg _) (by positivity)
              _ = _ := mul_one _
        _ ≤ ∑ m ∈ range (2 ^ n), ((n : ℝ) + 2) :=
            sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
        _ = ((n : ℝ) + 2) * 2 ^ n := by rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
    refine le_trans htriv ?_
    have hg : gapY n ≤ 2 * n := by
      unfold gapY
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hlog : (1 / 2 : ℝ) ≤ Real.log (2 * (n : ℝ)) := by
        have : Real.log 2 ≤ Real.log (2 * (n : ℝ)) := Real.log_le_log (by norm_num) (by linarith)
        linarith [log_two_gt]
      have hden : (1 / 2 : ℝ) ≤ Real.log (2 * (n : ℝ)) ^ (3 / 4 : ℝ) := by
        calc (1 / 2 : ℝ) ≤ (1 / 2) ^ (3 / 4 : ℝ) :=
              Real.self_le_rpow_of_le_one (by norm_num) (by norm_num) (by norm_num)
          _ ≤ _ := Real.rpow_le_rpow (by norm_num) hlog (by norm_num)
      have hnum : (n : ℝ) ^ (1 / 4 : ℝ) ≤ n :=
        Real.rpow_le_self_of_one_le (by exact_mod_cast hn) (by norm_num)
      rw [div_le_iff₀ (by linarith)]; nlinarith
    have hnn : (n : ℝ) + 2 ≤ (n₀ : ℝ) + 2 := by
      have : (n : ℝ) ≤ n₀ := by exact_mod_cast hsmall.le
      linarith
    have hE : Real.exp (-(2 * (n₀ : ℝ))) ≤ Real.exp (-(gapY n / ((cI : ℝ) + 1))) := by
      rw [Real.exp_le_exp, neg_le_neg_iff]
      have h1 : gapY n / ((cI : ℝ) + 1) ≤ gapY n := div_le_self (gapY_nonneg n) (by
        have := Nat.cast_nonneg (α := ℝ) cI; linarith)
      have : (n : ℝ) ≤ n₀ := by exact_mod_cast hsmall.le
      linarith
    calc (n : ℝ) + 2 ≤ Csmall * Real.exp (-(2 * (n₀ : ℝ))) := by
          simp only [Csmall]; rw [mul_assoc, ← Real.exp_add]; simp [hnn]
      _ ≤ ((Cn : ℝ) + 1) * Real.exp (-(gapY n / ((cI : ℝ) + 1))) :=
          mul_le_mul (le_trans (le_max_right _ _) hCn) hE (Real.exp_pos _).le (by positivity)
  -- main range
  push Not at hsmall
  set κ := ⌊gapY n⌋₊ with hκdef
  set G := l + 3 * κ + 2 with hGdef
  set w₀ : ℕ := ⌊Z n / (16 * ((cI : ℝ) + 1))⌋₊ with hw₀def
  set s := Nat.sqrt (Nat.sqrt n) with hsdef
  have hn2 : 2 ≤ n := by omega
  have hκ : (κ : ℝ) ≤ gapY n := Nat.floor_le (gapY_nonneg n)
  have hκ1 : gapY n < (κ : ℝ) + 1 := Nat.lt_floor_add_one _
  have hq := rpow_quarter_lt n
  have hκs : κ ≤ s := by
    have : (κ : ℝ) < (s : ℝ) + 1 := lt_of_le_of_lt (le_trans hκ (gapY_le_rpow hn2)) hq
    exact_mod_cast Nat.lt_succ_iff.1 (by exact_mod_cast this)
  have hZ0 : 0 ≤ Z n := by
    unfold Z; exact div_nonneg (by positivity) (Real.rpow_nonneg (log_two_n_pos (by omega)).le _)
  have hw₀ : (w₀ : ℝ) ≤ Z n / (16 * ((cI : ℝ) + 1)) := Nat.floor_le (by positivity)
  have hw₀s : w₀ ≤ s := by
    have h1 : Z n / (16 * ((cI : ℝ) + 1)) ≤ Z n := div_le_self hZ0 (by
      have := Nat.cast_nonneg (α := ℝ) cI; linarith)
    have : (w₀ : ℝ) < (s : ℝ) + 1 := lt_of_le_of_lt (le_trans hw₀ (le_trans h1 (Z_le_rpow hn2))) hq
    exact_mod_cast Nat.lt_succ_iff.1 (by exact_mod_cast this)
  have hs4 : s * s * (s * s) ≤ n := sqrt_sqrt_pow_le n
  have hs100 : 100 ≤ s := by
    by_contra hcon
    push Not at hcon
    have h1 : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := Nat.lt_succ_sqrt n
    have h2 : Nat.sqrt n < (s + 1) * (s + 1) := Nat.lt_succ_sqrt _
    have h3 : (s + 1) * (s + 1) ≤ 100 * 100 := Nat.mul_le_mul (by omega) (by omega)
    have h4 : Nat.sqrt n + 1 ≤ 100 * 100 := by omega
    have h5 : n < 100 * 100 * (100 * 100) := lt_of_lt_of_le h1 (Nat.mul_le_mul h4 h4)
    rw [hn₀] at hsmall
    omega
  set q := s * s with hqdef
  have hq1 : 100 * s ≤ q := Nat.mul_le_mul_right _ hs100
  have hq2 : 10000 * q ≤ n := le_trans (Nat.mul_le_mul_right _ (by nlinarith)) hs4
  have hu : u = 17 * n / 25 := rfl
  -- numerical conditions
  have hT1 : 1000 * (3 * G + 2 * l + κ + 2) ≤ n := by omega
  have hT2 : 2 * G ≤ u := by omega
  have hT3 : u ≤ n - 2 * l - κ - 1 := by omega
  have hT4 : 4 * κ + w₀ ≤ (n - 2 * l - κ - 1 - u) / (w₀ + 1) := by
    rw [Nat.le_div_iff_mul_le (by omega)]
    have h1 : (4 * κ + w₀) * (w₀ + 1) ≤ (5 * s) * (s + 1) := Nat.mul_le_mul (by omega) (by omega)
    have h2 : (5 * s) * (s + 1) = 5 * q + 5 * s := by rw [hqdef]; ring
    omega
  have hGn : G ≤ n - l := by omega
  have hlG : l ≤ G := by omega
  -- decomposition
  rw [decomp_top n l L U hU (by omega)]
  have hcellsum : ∀ t ∈ range (2 ^ l),
      ∑ m ∈ Ico (cA n l L t) (cB n l L U t),
        ((weightDn m : ℝ) : ℂ) * (sc (label n l m) * walshChar (mask (label n l m)) (bits n m)) *
          eC ((j : ℝ) / 2 ^ u * m) =
      ∑ p ∈ pats n w₀ G (n - l), ∑ m ∈ Ico (cA n l L t) (cB n l L U t),
        ((weightDn m : ℝ) : ℂ) * hfun n l G sc mask t p (m % 2 ^ G) * (∏ i ∈ p, sqw i m) *
          eC ((j : ℝ) / 2 ^ u * m) := by
    intro t _
    rw [sum_comm]
    refine sum_congr rfl fun m hm => ?_
    obtain ⟨hmt, hLm, hmU⟩ := mem_cell_div hm
    have hmn : m < 2 ^ n := by omega
    have hP : pat G (n - l) (mask (label n l m)) ∈ pats n w₀ G (n - l) := by
      unfold pat pats
      refine mem_filter.2 ⟨mem_powerset.2 fun i hi => mem_range.2 (supp_lt _ i (mem_filter.1 hi).1), ?_,
        fun i hi => (mem_filter.1 hi).2⟩
      have h1 : ((supp (mask (label n l m))).filter (fun i => G ≤ i ∧ i < n - l)).card ≤
          (supp (mask (label n l m))).card := card_filter_le _ _
      have h2 := hwt (label n l m) (mem_image_of_mem _ (mem_range.2 hmn))
      rw [← supp_card] at h2
      have h3 : (((supp (mask (label n l m))).filter (fun i => G ≤ i ∧ i < n - l)).card : ℝ) ≤
          Z n / (16 * ((cI : ℝ) + 1)) := le_trans (by exact_mod_cast h1) h2
      exact Nat.le_floor h3
    rw [cell_identity hlG hGn sc mask _ hmn hmt hP, mul_sum, sum_mul]
    refine sum_congr rfl fun p _ => ?_; ring
  rw [sum_congr rfl hcellsum]
  -- bound each piece
  have hpiece : ∀ t ∈ range (2 ^ l), ∀ p ∈ pats n w₀ G (n - l),
      ‖∑ m ∈ Ico (cA n l L t) (cB n l L U t),
        ((weightDn m : ℝ) : ℂ) * hfun n l G sc mask t p (m % 2 ^ G) * (∏ i ∈ p, sqw i m) *
          eC ((j : ℝ) / 2 ^ u * m)‖ ≤
      (2 : ℝ) ^ (n - l) * ((8 * ((κ : ℝ) + 1)) ^ w₀ * (|K| * ((n : ℝ) + 1) ^ D *
        Real.exp (-(c₁ * κ))) + ((n : ℝ) + 2) * (w₀ * (19 * ((2 : ℝ) ^ κ)⁻¹))) := by
    intro t ht p hp
    obtain ⟨-, hpw, hpr⟩ := mem_filter.1 hp
    have htl := mem_range.1 ht
    have hcA : 2 ^ (n - 1) ≤ cA n l L t := le_trans hL (le_max_left _ _)
    have hcB : cB n l L U t ≤ 2 ^ n := by
      unfold cB cA
      have : t * 2 ^ (n - l) < 2 ^ n := by
        calc t * 2 ^ (n - l) < 2 ^ l * 2 ^ (n - l) := Nat.mul_lt_mul_of_pos_right htl (by positivity)
          _ = 2 ^ n := by rw [← pow_add]; congr 1; omega
      omega
    have hb := htop n l κ G (cA n l L t) (cB n l L U t) u w₀ (hfun n l G sc mask t p) p j (by omega)
      hκ hT1 (by omega) hT2 hT3 hT4 hcA (cA_le_cB _ _ _ _ _) hcB (cB_sub_cA _ _ _ _ _)
      (hfun_norm_le hsc t p) hpw hpr
    refine le_trans hb ?_
    have hfm : fmass (2 ^ (3 * κ)) ^ p.card ≤ (8 * ((κ : ℝ) + 1)) ^ w₀ := by
      have h1 : 1 ≤ fmass (2 ^ (3 * κ)) := by
        unfold fmass; have := Real.log_nonneg (show (1 : ℝ) ≤ ((2 ^ (3 * κ) : ℕ) : ℝ) + 1 by
          have := Nat.cast_nonneg (α := ℝ) (2 ^ (3 * κ)); linarith); linarith
      calc fmass (2 ^ (3 * κ)) ^ p.card ≤ fmass (2 ^ (3 * κ)) ^ w₀ := pow_le_pow_right₀ h1 hpw
        _ ≤ _ := pow_le_pow_left₀ (fmass_nonneg _) (fmass_le κ) _
    have hpc : (p.card : ℝ) ≤ w₀ := by exact_mod_cast hpw
    have hK : K ≤ |K| := le_abs_self K
    have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ (n - l) := by positivity
    have hE0 : 0 ≤ Real.exp (-(c₁ * κ)) := (Real.exp_pos _).le
    have hfm0 : 0 ≤ fmass (2 ^ (3 * κ)) ^ p.card := pow_nonneg (fmass_nonneg _) _
    have hX : fmass (2 ^ (3 * κ)) ^ p.card * (K * ((n : ℝ) + 1) ^ D * (2 : ℝ) ^ (n - l) *
        Real.exp (-(c₁ * κ))) ≤ (2 : ℝ) ^ (n - l) * ((8 * ((κ : ℝ) + 1)) ^ w₀ *
          (|K| * ((n : ℝ) + 1) ^ D * Real.exp (-(c₁ * κ)))) := by
      have : K * ((n : ℝ) + 1) ^ D * (2 : ℝ) ^ (n - l) * Real.exp (-(c₁ * κ)) ≤
          |K| * ((n : ℝ) + 1) ^ D * (2 : ℝ) ^ (n - l) * Real.exp (-(c₁ * κ)) := by gcongr
      calc _ ≤ fmass (2 ^ (3 * κ)) ^ p.card * (|K| * ((n : ℝ) + 1) ^ D * (2 : ℝ) ^ (n - l) *
            Real.exp (-(c₁ * κ))) := mul_le_mul_of_nonneg_left this hfm0
        _ ≤ (8 * ((κ : ℝ) + 1)) ^ w₀ * (|K| * ((n : ℝ) + 1) ^ D * (2 : ℝ) ^ (n - l) *
            Real.exp (-(c₁ * κ))) := mul_le_mul_of_nonneg_right hfm (by positivity)
        _ = _ := by ring
    have hY : ((n : ℝ) + 2) * (p.card * (19 * (2 : ℝ) ^ (n - l) * ((2 : ℝ) ^ κ)⁻¹)) ≤
        (2 : ℝ) ^ (n - l) * (((n : ℝ) + 2) * (w₀ * (19 * ((2 : ℝ) ^ κ)⁻¹))) := by
      have : (p.card : ℝ) * (19 * (2 : ℝ) ^ (n - l) * ((2 : ℝ) ^ κ)⁻¹) ≤
          (w₀ : ℝ) * (19 * (2 : ℝ) ^ (n - l) * ((2 : ℝ) ^ κ)⁻¹) :=
        mul_le_mul_of_nonneg_right hpc (by positivity)
      nlinarith [(by positivity : (0 : ℝ) ≤ (n : ℝ) + 2)]
    linarith
  -- total
  have hfin := final_ineq (K := K) (M₀ := M₀) (D := D) (cI := cI) (n := n) (κ := κ) (w₀ := w₀)
    hc₁ hn2 hw₀ hcI hκ1 (by omega) (hM₀ n hn)
  set Bp := (8 * ((κ : ℝ) + 1)) ^ w₀ * (|K| * ((n : ℝ) + 1) ^ D * Real.exp (-(c₁ * κ))) +
    ((n : ℝ) + 2) * (w₀ * (19 * ((2 : ℝ) ^ κ)⁻¹)) with hBp
  have hBp0 : 0 ≤ Bp := by positivity
  rw [norm_div, norm_pow, Complex.norm_ofNat, div_le_iff₀ (by positivity)]
  calc ‖∑ t ∈ range (2 ^ l), ∑ p ∈ pats n w₀ G (n - l), ∑ m ∈ Ico (cA n l L t) (cB n l L U t),
        ((weightDn m : ℝ) : ℂ) * hfun n l G sc mask t p (m % 2 ^ G) * (∏ i ∈ p, sqw i m) *
          eC ((j : ℝ) / 2 ^ u * m)‖
      ≤ ∑ t ∈ range (2 ^ l), ∑ p ∈ pats n w₀ G (n - l), (2 : ℝ) ^ (n - l) * Bp := by
        refine le_trans (norm_sum_le _ _) (sum_le_sum fun t ht => ?_)
        exact le_trans (norm_sum_le _ _) (sum_le_sum fun p hp => hpiece t ht p hp)
    _ = (2 : ℝ) ^ l * ((pats n w₀ G (n - l)).card * ((2 : ℝ) ^ (n - l) * Bp)) := by
        rw [sum_const, card_range, nsmul_eq_mul, sum_const, nsmul_eq_mul]; push_cast; ring
    _ ≤ (2 : ℝ) ^ l * (((n : ℝ) + 1) ^ w₀ * ((2 : ℝ) ^ (n - l) * Bp)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact_mod_cast card_pats n w₀ G (n - l)
    _ = (((n : ℝ) + 1) ^ w₀ * Bp) * (2 : ℝ) ^ n := by
        rw [show (2 : ℝ) ^ n = 2 ^ l * 2 ^ (n - l) by rw [← pow_add]; congr 1; omega]; ring
    _ ≤ (Cmain * Real.exp (-(gapY n / ((cI : ℝ) + 1)))) * (2 : ℝ) ^ n :=
        mul_le_mul_of_nonneg_right hfin (by positivity)
    _ ≤ (((Cn : ℝ) + 1) * Real.exp (-(gapY n / ((cI : ℝ) + 1)))) * (2 : ℝ) ^ n := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) hCn) (Real.exp_pos _).le

/-- **`LetterReduction` from the elementary short-interval minor-arc bound.** -/
theorem letterReduction_of_minor (hmin : MinorAPBound) : GapLetter.LetterReduction :=
  fun hbox => prop_gap_v43_of_minor hmin hbox

/-- `thm:main` from the published inputs and `MinorAPBound`. -/
theorem thm_main_of_minor (hin : GapLetter.Inputs) (hmin : MinorAPBound) :
    DigitSums.H1A.Spec.thm_main :=
  GapLetter.thm_main_from_inputs hin (letterReduction_of_minor hmin)

end

end LetterRed

#print axioms LetterRed.prop_gap_v43_of_minor
#print axioms LetterRed.letterReduction_of_minor
#print axioms LetterRed.thm_main_of_minor
