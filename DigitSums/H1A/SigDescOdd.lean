import Mathlib
import DigitSums.H1A.SigDescShell
import DigitSums.H1A.SigDescInterval
import DigitSums.H1A.SignedENodes
/-!
# The signed descent node `SignedE.SignedDescent ν` (`SigDescOdd`)

For a weight `ν` with `|ν| ≤ 1` (in particular `μ`, `λ`), the descent runs with the weight
`ν·1_odd` (`oddW ν`):
* (W-EVEN) the even part of an `oddW ν`-sum is `0`;
* (W-SAMP) the sampler bound for `oddW ν` on odd `m` is `signedSampler ν`;
* the gap node for `oddW ν` is `signedGapNode ν`.
So the weight-generic shell estimate `SigDesc.shell_estimate_w` applies on every shell
`[2^{n'-1}, 2^{n'})` with `n' ≥ descentN0`; the interval `[L, U)` is assembled from shells
(`SigDesc.interval_of_shells`), small `n` trivially.  This proves `SignedE.SignedDescent ν`
for every `ν` with `|ν| ≤ 1`, hence for `μ` and `λ`.
-/

namespace SigDesc

open Finset DigitSums.H1A.Spec DigitSums.H1A.InternalSpecs D40cWalsh H1Descent
open scoped BigOperators Classical

noncomputable section

/-- The weight `ν · 1_odd`. -/
def oddW (ν : ℕ → ℝ) (m : ℕ) : ℝ := if m % 2 = 1 then ν m else 0

lemma oddW_even (ν : ℕ → ℝ) (n L U : ℕ) (f : ℕ → ℂ) (_hf : ∀ m, ‖f m‖ ≤ 1) :
    ‖(∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U ∧ m % 2 = 0),
        ((oddW ν m : ℝ) : ℂ) * f m) / (2 : ℂ) ^ n‖ ≤ (n : ℝ) / (2 : ℝ) ^ n := by
  have h0 : (∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U ∧ m % 2 = 0),
        ((oddW ν m : ℝ) : ℂ) * f m) = 0 := by
    refine sum_eq_zero fun m hm => ?_
    have hev : m % 2 = 0 := (mem_filter.mp hm).2.2.2
    simp [oddW, show m % 2 ≠ 1 by omega]
  rw [h0, zero_div, norm_zero]; positivity

lemma norm_oddW_le {ν : ℕ → ℝ} (hν : ∀ m, |ν m| ≤ 1) (m : ℕ) : ‖((oddW ν m : ℝ) : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs]
  unfold oddW; split_ifs
  · exact hν m
  · simp

/-- **`SignedDescent ν` for every weight bounded by `1`.** -/
theorem signedDescent_of_abs_le {ν : ℕ → ℝ} (hν : ∀ m, |ν m| ≤ 1) : SignedE.SignedDescent ν := by
  intro hbox hmass hsamp hgap
  obtain ⟨K_box, hKb_comp, hbox_spec⟩ := hbox
  obtain ⟨W_samp, K_samp, hWs_comp, hKs_comp, hsamp_spec⟩ := hsamp
  obtain ⟨a_gap, ha_gap, cI, Cn, hgap_spec⟩ := hgap
  obtain ⟨A_gap, hAg⟩ := exists_nat_ge ((2 : ℝ) / a_gap)
  set C_gap_nat : ℕ := Cn + 1 with hCgn
  set c_gap_inv : ℕ := cI + 1 with hcgi
  have hc_gap : (0 : ℝ) < 1 / ((cI : ℝ) + 1) := by positivity
  have hC_gap : (0 : ℝ) < (Cn : ℝ) + 1 := by positivity
  have hCg : (Cn : ℝ) + 1 ≤ (C_gap_nat : ℝ) := by rw [hCgn]; push_cast; exact le_rfl
  have hcg : 1 / (1 / ((cI : ℝ) + 1)) ≤ (c_gap_inv : ℝ) := by
    rw [hcgi, one_div_one_div]; push_cast; exact le_rfl
  have hKw : (0 : ℝ) < (cI : ℝ) + 1 ∧ (cI : ℝ) + 1 ≤ (c_gap_inv : ℝ) :=
    ⟨by positivity, by rw [hcgi]; push_cast; exact le_rfl⟩
  -- (W-SAMP) for `oddW ν`
  have hsampW : ∀ (D mκ b₀ S : ℕ), 2 ≤ D →
      let κ : ℝ := 1 / ((mκ : ℝ) + 5)
      let w : ℝ := 1 / ((W_samp (Nat.pair D mκ) : ℝ) + 1)
      let M_const : ℝ := (K_samp (Nat.pair D (Nat.pair mκ (Nat.pair b₀ S))) : ℝ) + 1
      ∀ (n b l : ℕ) (lo hi : Fin b → ℕ),
        1 ≤ n → b ≤ b₀ → 1 ≤ l → (l : ℝ) ≤ w * (n : ℝ) + 1 → 2 * l ≤ n →
        (∀ j : Fin b, lo j ≤ hi j ∧ hi j ≤ n ∧ ((hi j - lo j : ℕ) : ℝ) ≤ w * (n : ℝ) + 1) →
        (∀ i : Fin n, ∃! j : Fin b, lo j ≤ i.val ∧ i.val < hi j) →
        ∀ (E : ℕ → ℂ) (M₀ M u : ℝ),
          0 ≤ M₀ → 0 ≤ M → 0 ≤ u → u ≤ 1 →
          (∀ m ∈ range (2 ^ n), m % 2 = 1 → ‖E m‖ ≤ M₀) →
          (∀ z ∈ cells n l,
            ∃ (ι : Finset ℕ) (coeff : ℕ → ℂ)
              (distT : ℕ → BlockTable lo hi)
              (numOther : ℕ → ℕ)
              (otherT : ∀ α : ℕ, Fin (numOther α) → BlockTable lo hi),
              (∑ α ∈ ι, ‖coeff α‖ ≤ M) ∧
              (∀ α ∈ ι,
                1 ≤ (distT α).t ∧
                BlockTableValid D (distT α) ∧
                (1 + numOther α ≤ S / 2) ∧
                (∀ r : Fin (distT α).t,
                  let j := (distT α).idx r
                  lo j < hi j ∧
                  κ * (n : ℝ) ≤ (lo j : ℝ) ∧
                  (hi j : ℝ) ≤ (1 - κ) * (n : ℝ)) ∧
                (∀ q : Fin (numOther α),
                  BlockTableValid D (otherT α q) ∧
                  ∃ r : Fin (distT α).t,
                    ∀ r' : Fin (otherT α q).t, (otherT α q).idx r' ≠ (distT α).idx r) ∧
                (∀ s : Fin (distT α).t → ℕ,
                  (∀ r, 2 ≤ s r ∧ s r ≤ S + 2 * D) →
                  cartesianBoxNorm (fun r => hi ((distT α).idx r) - lo ((distT α).idx r))
                    s (distT α).val ≤ u)) ∧
              (∀ m ∈ range (2 ^ n), m % 2 = 1 → label n l m = z →
                E m = ∑ α ∈ ι, coeff α * evalBlockTable (distT α) m *
                  ∏ q : Fin (numOther α), evalBlockTable (otherT α q) m)) →
          ∀ (L U : ℕ), 1 ≤ L → L ≤ U → U ≤ 2 ^ n →
              ‖(∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U ∧ m % 2 = 1),
                  ((oddW ν m : ℝ) : ℂ) * E m) / (2 : ℂ) ^ n‖ ≤
                3 * (M_const * (n : ℝ) ^ M_const *
                  (M * Real.sqrt u + (M + M₀) * (2 : ℝ) ^ (-(n : ℝ) / M_const))) := by
    intro D mκ b₀ S hD κ w M_const n b l lo hi h1 h2 h3 h4 h5 h6 h7 E M₀ M u h8 h9 h10 h11 h12 h13
      L U h14 h15 h16
    have hs := hsamp_spec D mκ b₀ S hD n b l lo hi h1 h2 h3 h4 h5 h6 h7 E M₀ M u h8 h9 h10 h11
      h12 h13 L U h14 h15 h16
    have hcongr : (∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U ∧ m % 2 = 1),
          ((oddW ν m : ℝ) : ℂ) * E m) =
        ∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U ∧ m % 2 = 1),
          ((ν m : ℝ) : ℂ) * E m := by
      refine sum_congr rfl fun m hm => ?_
      have hodd : m % 2 = 1 := (mem_filter.mp hm).2.2.2
      simp [oddW, hodd]
    rw [hcongr]
    have h0 := norm_nonneg ((∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U ∧ m % 2 = 1),
          ((ν m : ℝ) : ℂ) * E m) / (2 : ℂ) ^ n)
    linarith
  -- the gap node for `oddW ν`
  have hgapW : ∀ n : ℕ, 1 ≤ n →
      let k := 8 * n / 25
      let u := 17 * n / 25
      let H : ℝ := (2 : ℝ) ^ u
      ∀ l : ℕ, (l : ℝ) ≤ a_gap * (n : ℝ) → 2 * l ≤ n →
        ∀ (sc : Label → ℂ) (mask : Label → Word n),
          (∀ z ∈ cells n l, ‖sc z‖ ≤ 1) →
          (∀ z ∈ cells n l, ∀ i : Fin n, k ≤ i.val → i.val < u → mask z i = 0) →
          (∀ z ∈ cells n l, ((Finset.univ.filter (fun i : Fin n => mask z i ≠ 0)).card : ℝ) ≤
            Z n / (16 * ((cI : ℝ) + 1))) →
          ∀ (L U : ℕ) (j : ℤ), 2 ^ (n - 1) ≤ L → L ≤ U → U ≤ 2 ^ n →
            ‖(∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U),
                ((oddW ν m : ℝ) : ℂ) *
                  (sc (label n l m) * walshChar (mask (label n l m)) (bits n m)) *
                  eC (((j : ℝ) * (m : ℝ)) / H)) / (2 : ℂ) ^ n‖ ≤
              ((Cn : ℝ) + 1) * Real.exp (-(1 / ((cI : ℝ) + 1)) * gapY n) :=
    fun n hn l hl h2l sc mask hsc hmask hwt L U j hL hLU hU =>
      le_of_le_of_eq (hgap_spec n hn l hl h2l sc mask hsc hmask hwt L U j hL hLU hU)
        (by rw [show -(gapY n / ((cI : ℝ) + 1)) = -(1 / ((cI : ℝ) + 1)) * gapY n by ring])
  let k : ℕ → ℕ := descentK K_box W_samp K_samp A_gap C_gap_nat c_gap_inv
  refine ⟨k, computable_descentK hKb_comp hWs_comp hKs_comp A_gap C_gap_nat c_gap_inv, ?_⟩
  intro d hd n hn P hP L U hL hU
  set N0 := descentN0 K_box W_samp K_samp A_gap C_gap_nat c_gap_inv d with hN0
  set R := descentBase K_box W_samp K_samp A_gap C_gap_nat c_gap_inv d with hR
  have hR_ge : 2 ^ 18 ≤ R := by
    rw [hR]; unfold descentBase
    have h1 : 1 ≤ 4 * c_gap_inv * (massBudget (boxScaleBound K_box W_samp A_gap d)
        (totalTests W_samp A_gap d) + 4 * (blockCountBound W_samp A_gap d *
        threshMult (boxScaleBound K_box W_samp A_gap d) (totalTests W_samp A_gap d)) + 8 + 1) + 4 := by
      omega
    have h2 : 1 ≤ collarRecip W_samp A_gap d d + sampScaleBound W_samp K_samp A_gap d +
        totalTests W_samp A_gap d + boxScaleBound K_box W_samp A_gap d +
        massBudget (boxScaleBound K_box W_samp A_gap d) (totalTests W_samp A_gap d) +
        C_gap_nat + c_gap_inv + 16 := by omega
    calc 2 ^ 18 = 2 ^ 18 * 1 * 1 := by ring
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2
  have hN0_ge : 2 ^ 18 ≤ N0 := le_trans hR_ge (Nat.le_self_pow (by norm_num) _)
  -- the summand
  set f : ℕ → ℂ := fun m => ((oddW ν m : ℝ) : ℂ) * phaseAt P m with hf_def
  have hf : ∀ m, ‖f m‖ ≤ 1 := by
    intro m; simp only [hf_def, norm_mul, phaseAt, norm_phaseVal, mul_one]
    exact norm_oddW_le hν m
  have hsum : (∑ m ∈ (Ico L U).filter (fun m => m % 2 = 1), ((ν m : ℝ) : ℂ) * phaseAt P m) =
      ∑ m ∈ Ico L U, f m := by
    rw [sum_filter]
    refine sum_congr rfl fun m _ => ?_
    simp only [hf_def, oddW]
    split_ifs <;> simp
  rw [hsum]
  have hk_ge : 8 * N0 ≤ k d := le_trans (le_max_right _ _) (le_max_right _ _)
  have hk_ge2 : 8 * (4 * c_gap_inv * (massBudget (boxScaleBound K_box W_samp A_gap d)
        (totalTests W_samp A_gap d) + 4 * (blockCountBound W_samp A_gap d *
        threshMult (boxScaleBound K_box W_samp A_gap d) (totalTests W_samp A_gap d)) + 8 + 1) + 4) *
        c_gap_inv + 8 * C_gap_nat + 32 ≤ k d :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  by_cases hn_big : 2 * N0 ≤ n
  · -- large `n`: dyadic shells
    set E_eta : ℕ := 4 * c_gap_inv * (massBudget (boxScaleBound K_box W_samp A_gap d)
        (totalTests W_samp A_gap d) + 4 * (blockCountBound W_samp A_gap d *
        threshMult (boxScaleBound K_box W_samp A_gap d) (totalTests W_samp A_gap d)) + 8 + 1) + 4
      with hE_eta
    have hE1 : (1 : ℝ) ≤ (E_eta : ℝ) := by
      have : 1 ≤ E_eta := by rw [hE_eta]; omega
      exact_mod_cast this
    have hn4 : 4 ≤ n := by omega
    have hshell : ∀ n' : ℕ, n / 2 < n' → n' ≤ n → ∀ L' U' : ℕ, 2 ^ (n' - 1) ≤ L' → L' ≤ U' →
        U' ≤ 2 ^ n' →
        ‖∑ m ∈ Ico L' U', f m‖ ≤
          (2 : ℝ) ^ n' * (((C_gap_nat : ℝ) + 4) * Real.exp (-(Z n' / (2 * (E_eta : ℝ))))) := by
      intro n' hn'1 hn'2 L' U' hL' hLU' hU'
      have hn'N0 : N0 ≤ n' := by omega
      let P' : Label → Phase n' := fun _ y => P (zeroExtendLin hn'2 y)
      have hP' : ∀ z ∈ cells n' (n' / collarRecip W_samp A_gap d d), degreeLE d (P' z) :=
        fun z _ => by simpa [P'] using degreeLE_affine (zeroExtendLin hn'2) 0 hP
      have hsh := shell_estimate_w (oddW ν) (oddW_even ν) hbox_spec hsampW ha_gap hc_gap hC_gap
        hgapW hmass hAg hCg hcg d hd hKw n' hn'N0 (fun _ => 1) P' (fun _ _ => by simp) hP'
        L' U' hL' hLU' hU'
      simp only at hsh
      have hset : (range (2 ^ n')).filter (fun m => L' ≤ m ∧ m < U') = Ico L' U' := by
        ext m; simp only [mem_filter, mem_range, mem_Ico]; omega
      have hcongr : (∑ m ∈ (range (2 ^ n')).filter (fun m => L' ≤ m ∧ m < U'),
          ((oddW ν m : ℝ) : ℂ) * (fun _ => (1 : ℂ)) (label n' (n' / collarRecip W_samp A_gap d d) m) *
            phaseAt (P' (label n' (n' / collarRecip W_samp A_gap d d) m)) m) =
          ∑ m ∈ Ico L' U', f m := by
        rw [hset]
        refine sum_congr rfl fun m hm => ?_
        have hm' : m < 2 ^ n' := lt_of_lt_of_le (mem_Ico.mp hm).2 hU'
        simp only [hf_def, mul_one, P', phaseAt, phaseVal]
        rw [bits_zeroExtend hn'2 hm']
      rw [hcongr] at hsh
      have h2n' : (0 : ℝ) < (2 : ℝ) ^ n' := by positivity
      rw [norm_div, norm_pow, Complex.norm_ofNat, div_le_iff₀ h2n'] at hsh
      linarith
    have hint := interval_of_shells f hf hn4 (by positivity) hE1 hshell L U hU
    -- compare with `envZ (k d) n`
    unfold envZ
    rw [inv_mul_le_iff₀ h2n]
    refine le_trans hint ?_
    apply mul_le_mul_of_nonneg_left _ h2n.le
    have hK1 : 2 * ((C_gap_nat : ℝ) + 4) + 1 ≤ (k d : ℝ) + 1 := by
      have : 2 * (C_gap_nat + 4) + 1 ≤ k d + 1 := by omega
      exact_mod_cast this
    have hK2 : 4 * (E_eta : ℝ) ≤ (k d : ℝ) + 1 := by
      have hci : 1 ≤ c_gap_inv := by rw [hcgi]; omega
      have : 4 * E_eta ≤ k d + 1 := by
        have hprod : E_eta ≤ E_eta * c_gap_inv := Nat.le_mul_of_pos_right _ hci
        have hk2 : 8 * E_eta * c_gap_inv + 8 * C_gap_nat + 32 ≤ k d :=
          le_trans (le_max_left _ _) (le_max_right _ _)
        rw [mul_assoc] at hk2
        omega
      exact_mod_cast this
    have hZ0 : 0 ≤ Z n := (Z_pos (by omega)).le
    apply mul_le_mul hK1 _ (Real.exp_pos _).le (by positivity)
    apply Real.exp_le_exp.mpr
    have : Z n / ((k d : ℝ) + 1) ≤ Z n / (4 * (E_eta : ℝ)) :=
      div_le_div_of_nonneg_left hZ0 (by positivity) hK2
    linarith
  · -- small `n`: trivial bound
    push_neg at hn_big
    have htriv : ‖∑ m ∈ Ico L U, f m‖ ≤ (2 : ℝ) ^ n := by
      have := norm_sum_filter_lt_le f hf (Ico L U) n
      have hfe : (Ico L U).filter (fun m => m < 2 ^ n) = Ico L U := by
        ext m; simp only [mem_filter, mem_Ico]; omega
      rwa [hfe] at this
    unfold envZ
    rw [inv_mul_le_iff₀ h2n]
    refine le_trans htriv ?_
    rw [le_mul_iff_one_le_right h2n]
    have hZ_le_4n : Z n ≤ 4 * (n : ℝ) := by
      unfold Z
      have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hlog_ge : (1 / 2 : ℝ) ≤ Real.log (2 * (n : ℝ)) := by
        have h1 : Real.log 2 ≤ Real.log (2 * (n : ℝ)) := Real.log_le_log (by norm_num) (by linarith)
        linarith [Real.log_two_gt_d9]
      have hden : (1 / 4 : ℝ) ≤ Real.log (2 * (n : ℝ)) ^ (7 / 4 : ℝ) := by
        have h1 : (1 / 2 : ℝ) ^ (7 / 4 : ℝ) ≤ Real.log (2 * (n : ℝ)) ^ (7 / 4 : ℝ) :=
          Real.rpow_le_rpow (by norm_num) hlog_ge (by norm_num)
        have h2 : (1 / 4 : ℝ) ≤ (1 / 2 : ℝ) ^ (7 / 4 : ℝ) := by
          have : (1 / 2 : ℝ) ^ (2 : ℝ) ≤ (1 / 2 : ℝ) ^ (7 / 4 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
          calc (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ (2 : ℝ) := by norm_num
            _ ≤ (1 / 2 : ℝ) ^ (7 / 4 : ℝ) := this
        linarith
      have hnum : (n : ℝ) ^ (1 / 4 : ℝ) ≤ (n : ℝ) := by
        calc (n : ℝ) ^ (1 / 4 : ℝ) ≤ (n : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hn' (by norm_num)
          _ = (n : ℝ) := Real.rpow_one _
      calc (n : ℝ) ^ (1 / 4 : ℝ) / Real.log (2 * (n : ℝ)) ^ (7 / 4 : ℝ)
          ≤ (n : ℝ) / (1 / 4 : ℝ) := div_le_div₀ (by linarith) hnum (by norm_num) hden
        _ = 4 * (n : ℝ) := by ring
    have hK8 : 8 * (N0 : ℝ) ≤ (k d : ℝ) := by exact_mod_cast hk_ge
    have hnN : (n : ℝ) ≤ 2 * (N0 : ℝ) := by exact_mod_cast hn_big.le
    have hN0r : (2 ^ 18 : ℝ) ≤ (N0 : ℝ) := by exact_mod_cast hN0_ge
    have hK0 : (0 : ℝ) < (k d : ℝ) + 1 := by positivity
    have hZdiv : Z n / ((k d : ℝ) + 1) ≤ 1 := by
      rw [div_le_one hK0]; linarith
    have hexp : (1 / 3 : ℝ) ≤ Real.exp (-(Z n / ((k d : ℝ) + 1))) := by
      have h1 : Real.exp (-1) ≤ Real.exp (-(Z n / ((k d : ℝ) + 1))) :=
        Real.exp_le_exp.mpr (by linarith)
      have h2 : (1 / 3 : ℝ) ≤ Real.exp (-1) := by
        rw [Real.exp_neg, one_div]
        exact inv_anti₀ (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
      linarith
    have h3 : (3 : ℝ) ≤ (k d : ℝ) + 1 := by linarith
    calc (1 : ℝ) = 3 * (1 / 3) := by norm_num
      _ ≤ ((k d : ℝ) + 1) * Real.exp (-(Z n / ((k d : ℝ) + 1))) :=
          mul_le_mul h3 hexp (by norm_num) hK0.le


/-- **`SignedDescent μ`** (proved). -/
theorem signedDescent_mob : SignedE.SignedDescent weightMob :=
  signedDescent_of_abs_le SignedE.abs_weightMob_le

/-- **`SignedDescent λ`** (proved). -/
theorem signedDescent_liou : SignedE.SignedDescent weightLiouville :=
  signedDescent_of_abs_le SignedE.abs_weightLiouville_le

/-- **v4.3 `thm:main`(iii)** from the published inputs, [TZ] Thm 1.11, and the two remaining
signed nodes for `μ` and `λ` (signed sampler, signed letter reduction); the descent is proved. -/
theorem part_iii_of_sampler_reduction (hin : GapLetter.Inputs)
    (htz : SignedLetter.TaoZiegler12_ICG_F2)
    (hsμ : SignedE.signedSampler weightMob) (hrμ : SignedE.SignedLetterReduction weightMob)
    (hsL : SignedE.signedSampler weightLiouville)
    (hrL : SignedE.SignedLetterReduction weightLiouville) : ThmMainV43.part_iii :=
  SignedE.part_iii_of_nodes hin htz signedDescent_mob hsμ hrμ signedDescent_liou hsL hrL

end

end SigDesc

#print axioms SigDesc.signedDescent_of_abs_le
#print axioms SigDesc.signedDescent_mob
#print axioms SigDesc.signedDescent_liou
#print axioms SigDesc.part_iii_of_sampler_reduction
