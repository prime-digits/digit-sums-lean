import Mathlib
import DigitSums.H1A.Descent
/-!
# Section 2 descent with the gap node at weight `≤ Z(n)/(16 Kw)` (`GapCloseDescent`)

Verbatim copy (renamed with suffix `_t`) of `H1Descent.shell_estimate`, `common_interval_estimate` and
`independent_prefixes_large_n` (Descent.lean ll. 3251–7165) with ONE change: the weight premise of
the gap hypothesis is `wt(mask z) ≤ Z(n)/(16·Kw)` with `0 < Kw ≤ c_gap_inv`, in place of
`wt(mask z) ≤ Kw·Z(n)` with `Kw ≥ Wterm`. The descent only feeds the gap node terminal masks of
weight `≤ Wterm·B`, `B = Z(n)/E_eta`, and `E_eta ≥ 16·c_gap_inv·Wterm`, so the new premise is met.
This ties the admissible weight to the decay constant of the gap node itself, exactly as Paper 1
v4.3 does (proof of `cor:base`, ll. 1107–1111: `C_* ε < c_*/4`).
-/

namespace GapCloseDescent

open Finset DigitSums.H1A.Spec DigitSums.H1A.InternalSpecs D40cWalsh H1Descent
open scoped BigOperators Classical

noncomputable section

set_option maxHeartbeats 4000000 in
/-- Core shell estimate (H1 §2, lines 439–525): on `[2^{n-1}, 2^n)` for all `n ≥ descentN0`,
with arbitrary scalar rotations `|v_z| ≤ 1` and degree-`d` phases `P_z` on `E_{d+1}`-cells. -/
lemma shell_estimate_t
    {K_box W_samp K_samp : ℕ → ℕ}
    (hbox_spec : ∀ (j t smax : ℕ), 2 ≤ j → 1 ≤ t → t ≤ j → 2 ≤ smax →
      let M : ℝ := (K_box (Nat.pair j (Nat.pair t smax)) : ℝ) + 1
      ∀ (m s : Fin t → ℕ), (∀ b, 1 ≤ m b) → (∀ b, 2 ≤ s b ∧ s b ≤ smax) →
        ∀ P : Phase (totalLen m), degreeLE j P →
          cartesianBoxNorm m s (fun x => phaseVal P (concatCyclic m x)) ≤
            M * Real.exp (-(Lcost j (anchoredPhase m P) / M)))
    (hsamp_spec : ∀ (D mκ b₀ S : ℕ), 2 ≤ D →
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
            ∀ (W_fn : ℕ → ℝ),
              (W_fn = ArithmeticFunction.vonMangoldt ∨ W_fn = fun _ => (1 : ℝ)) →
              ‖(∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U ∧ m % 2 = 1),
                  ((W_fn m : ℝ) : ℂ) * E m) / (2 : ℂ) ^ n‖ ≤
                M_const * (n : ℝ) ^ M_const *
                  (M * Real.sqrt u + (M + M₀) * (2 : ℝ) ^ (-(n : ℝ) / M_const)))
    {a_gap c_gap C_gap : ℝ} (ha_gap : 0 < a_gap) (hc_gap : 0 < c_gap) (hC_gap : 0 < C_gap) {Kw : ℝ}
    (hgap_spec : ∀ n : ℕ, 1 ≤ n →
      let k := 8 * n / 25
      let u := 17 * n / 25
      let H : ℝ := (2 : ℝ) ^ u
      ∀ l : ℕ, (l : ℝ) ≤ a_gap * (n : ℝ) → 2 * l ≤ n →
        ∀ (sc : Label → ℂ) (mask : Label → Word n),
          (∀ z ∈ cells n l, ‖sc z‖ ≤ 1) →
          (∀ z ∈ cells n l, ∀ i : Fin n, k ≤ i.val → i.val < u → mask z i = 0) →
          (∀ z ∈ cells n l, ((Finset.univ.filter (fun i : Fin n => mask z i ≠ 0)).card : ℝ) ≤ Z n / (16 * Kw)) →
          ∀ (L U : ℕ) (j : ℤ), 2 ^ (n - 1) ≤ L → L ≤ U → U ≤ 2 ^ n →
            ‖(∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U),
                ((weightDn m : ℝ) : ℂ) *
                  (sc (label n l m) * walshChar (mask (label n l m)) (bits n m)) *
                  eC (((j : ℝ) * (m : ℝ)) / H)) / (2 : ℂ) ^ n‖ ≤
              C_gap * Real.exp (-c_gap * gapY n))
    (hmass : DigitSums.H1A.InternalSpecs.lem_mass)
    {A_gap C_gap_nat c_gap_inv : ℕ}
    (hAg : (2 : ℝ) / a_gap ≤ (A_gap : ℝ))
    (hCg : C_gap ≤ (C_gap_nat : ℝ))
    (hcg : 1 / c_gap ≤ (c_gap_inv : ℝ))
    (d : ℕ) (hd : 1 ≤ d)
    (hKw : 0 < Kw ∧ Kw ≤ (c_gap_inv : ℝ))
    (n : ℕ)
    (hn_large : descentN0 K_box W_samp K_samp A_gap C_gap_nat c_gap_inv d ≤ n)
    (v : Label → ℂ) (P : Label → Phase n)
    (hv : ∀ z ∈ cells n (n / collarRecip W_samp A_gap d d), ‖v z‖ ≤ 1)
    (hP : ∀ z ∈ cells n (n / collarRecip W_samp A_gap d d), degreeLE d (P z))
    (L U : ℕ) (hL : 2 ^ (n - 1) ≤ L) (hLU : L ≤ U) (hU : U ≤ 2 ^ n) :
    let E_eta := 4 * c_gap_inv * (massBudget (boxScaleBound K_box W_samp A_gap d)
      (totalTests W_samp A_gap d) + 4 * (blockCountBound W_samp A_gap d *
      threshMult (boxScaleBound K_box W_samp A_gap d) (totalTests W_samp A_gap d)) + 8 + 1) + 4
    let e_init := n / collarRecip W_samp A_gap d d
    ‖(∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U),
        ((weightDn m : ℝ) : ℂ) * v (label n e_init m) * phaseAt (P (label n e_init m)) m) /
      (2 : ℂ) ^ n‖ ≤
      ((C_gap_nat : ℝ) + 4) * Real.exp (-(Z n / (2 * (E_eta : ℝ)))) := by
  intro E_eta e_init
  set Ad1 := collarRecip W_samp A_gap d d
  set b0 := blockCountBound W_samp A_gap d
  set Ttot := totalTests W_samp A_gap d
  set Mbox := boxScaleBound K_box W_samp A_gap d
  set Msamp := sampScaleBound W_samp K_samp A_gap d
  set Mterm := massBudget Mbox Ttot
  set Wterm := b0 * threshMult Mbox Ttot
  set Wmin := maxWidthRecip W_samp A_gap d
  set B : ℝ := Z n / (E_eta : ℝ)
  set R := descentBase K_box W_samp K_samp A_gap C_gap_nat c_gap_inv d
  obtain ⟨hR_le_n16, hB_ge_log⟩ := descent_asymp_B_ge hn_large
  have hR_ge : 2 ^ 18 ≤ R := by
    have hE : 1 ≤ E_eta := by dsimp only [E_eta]; omega
    have hs : 1 ≤ Ad1 + Msamp + Ttot + Mbox + Mterm + C_gap_nat + c_gap_inv + 16 := by omega
    dsimp only [R, descentBase]
    calc 2 ^ 18 = 2 ^ 18 * 1 * 1 := by ring
      _ ≤ 2 ^ 18 * E_eta * (Ad1 + Msamp + Ttot + Mbox + Mterm + C_gap_nat + c_gap_inv + 16) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ hE) hs
  have hn_ge218 : 2 ^ 18 ≤ n := le_trans (le_trans hR_ge (Nat.le_self_pow (by norm_num) R)) hn_large
  have hn1 : 1 ≤ n := by omega
  have hL1 : 1 ≤ L := le_trans (Nat.one_le_pow _ _ (by norm_num)) hL
  have hB_pos : 0 < B := div_pos (Z_pos hn1) (by positivity)
  have hlog_ge1 : 1 ≤ Real.log (2 * (n : ℝ)) := by
    have : Real.exp 1 ≤ 2 * (n : ℝ) := by
      have hn' : (2 ^ 18 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge218
      linarith [Real.exp_one_lt_d9]
    exact (Real.le_log_iff_exp_le (by positivity)).mpr this
  let eCol : Fin (d + 1) → ℕ := fun r => n / collarRecip W_samp A_gap d r.val
  have hcol_mono : ∀ i j, i ≤ j → collarRecip W_samp A_gap d i ≤ collarRecip W_samp A_gap d j := by
    intro i j hij
    induction hij with
    | refl => exact le_rfl
    | @step k _ ih =>
      simp only [collarRecip]
      have hmr := le_max_right (W_samp (Nat.pair (max d 2) (2 * collarRecip W_samp A_gap d k)) + 1)
        (collarRecip W_samp A_gap d k)
      omega
  have hcol_ge10 : ∀ i, 10 ≤ collarRecip W_samp A_gap d i := by
    intro i
    induction i with
    | zero => unfold collarRecip; exact le_max_left _ _
    | succ k ih =>
      simp only [collarRecip]
      have hmr := le_max_right (W_samp (Nat.pair (max d 2) (2 * collarRecip W_samp A_gap d k)) + 1)
        (collarRecip W_samp A_gap d k)
      omega
  have hAd_le_n : 32 * Ad1 ≤ n := by
    have hAd_le_R : Ad1 ≤ R :=
      le_trans (by omega) (le_trans (Nat.le_mul_of_pos_left _ (by omega : 0 < 2 ^ 18 * E_eta)) le_rfl)
    have hR16 : R ^ 16 ≤ n := hn_large
    have : 32 * R ≤ R ^ 16 := by
      calc 32 * R ≤ R * R := Nat.mul_le_mul_right R (by omega)
        _ = R ^ 2 := by ring
        _ ≤ R ^ 16 := Nat.pow_le_pow_right (by omega) (by norm_num)
    omega
  have heCol_ge1 : ∀ r : Fin (d + 1), 1 ≤ eCol r := by
    intro r
    have hle := hcol_mono r.val d (Nat.le_of_lt_succ r.isLt)
    have hpos : 0 < collarRecip W_samp A_gap d r.val := by have := hcol_ge10 r.val; omega
    exact Nat.div_pos (by omega) hpos
  have heCol_half : ∀ r : Fin (d + 1), 2 * eCol r ≤ n := by
    intro r
    have hge10 := hcol_ge10 r.val
    calc 2 * eCol r ≤ 10 * eCol r := Nat.mul_le_mul_right _ (by omega)
      _ ≤ collarRecip W_samp A_gap d r.val * eCol r := Nat.mul_le_mul_right _ hge10
      _ = eCol r * collarRecip W_samp A_gap d r.val := mul_comm _ _
      _ ≤ n := Nat.div_mul_le_self n (collarRecip W_samp A_gap d r.val)
  have hWmin_pos : 1 ≤ Wmin := by
    unfold Wmin maxWidthRecip
    have : ∀ s : Finset ℕ, 1 ≤ s.fold max 1 (fun i =>
        W_samp (Nat.pair (max d 2) (2 * collarRecip W_samp A_gap d i)) + 1) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.fold_insert ha]; exact le_max_of_le_right ih
    exact this _
  obtain ⟨b, lo, hi, hb_le, hblk_props, hpart, hcol_align, hmid_align⟩ :=
    exists_block_partition n d Wmin eCol hn1 hWmin_pos heCol_half
  have hblk_basic : ∀ j : Fin b, lo j ≤ hi j ∧ hi j ≤ n := fun j =>
    ⟨le_of_lt (hblk_props j).1, (hblk_props j).2.1⟩
  let f_orig : ℕ → ℂ := fun m =>
    if m < 2 ^ n then v (label n e_init m) * phaseAt (P (label n e_init m)) m else 0
  have hf_orig_norm : ∀ m, ‖f_orig m‖ ≤ 1 := by
    intro m; dsimp only [f_orig]
    split_ifs with hm
    · have hz : label n e_init m ∈ cells n e_init :=
        Finset.mem_image_of_mem _ (Finset.mem_range.mpr hm)
      rw [norm_mul, phaseAt, norm_phaseVal, mul_one]
      exact hv _ hz
    · simp
  have heven_le' :
      ‖(∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U ∧ m % 2 = 0),
          ((weightDn m : ℝ) : ℂ) * v (label n e_init m) * phaseAt (P (label n e_init m)) m) /
        (2 : ℂ) ^ n‖ ≤ (n : ℝ) / (2 : ℝ) ^ n := by
    have hrew : (∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U ∧ m % 2 = 0),
          ((weightDn m : ℝ) : ℂ) * v (label n e_init m) * phaseAt (P (label n e_init m)) m) =
        (∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U ∧ m % 2 = 0),
          ((weightDn m : ℝ) : ℂ) * f_orig m) := by
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm' : m < 2 ^ n := Finset.mem_range.mp (Finset.mem_filter.mp hm).1
      simp [f_orig, hm', mul_assoc]
    rw [hrew]
    exact even_part_bound L U f_orig hf_orig_norm
  have hodd_from_samp : ∀ (stage : Fin d) (pos : ℕ) (hpos : pos < Ttot)
      (E_hi : ℕ → ℂ),
      let l_st := eCol ⟨stage.val + 1, Nat.succ_lt_succ stage.isLt⟩
      let mκ := 2 * collarRecip W_samp A_gap d stage.val
      let κ : ℝ := 1 / ((mκ : ℝ) + 5)
      let D := max d 2
      let S := samplerS W_samp A_gap d
      let M : ℝ := Real.exp ((massBudget Mbox pos : ℝ) * B)
      let u : ℝ := min 1 ((Mbox : ℝ) * Real.exp (-((threshMult Mbox pos : ℝ) * B / (Mbox : ℝ))))
      (∀ m ∈ range (2 ^ n), m % 2 = 1 → ‖E_hi m‖ ≤ M) →
      (∀ z ∈ cells n l_st,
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
          (∀ m ∈ range (2 ^ n), m % 2 = 1 → label n l_st m = z →
            E_hi m = ∑ α ∈ ι, coeff α * evalBlockTable (distT α) m *
              ∏ q : Fin (numOther α), evalBlockTable (otherT α q) m)) →
      ‖(∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U ∧ m % 2 = 1),
          ((weightDn m : ℝ) : ℂ) * E_hi m) / (2 : ℂ) ^ n‖ ≤
        Real.exp (-B) / ((Ttot : ℝ) + 1) := by
    intro stage pos hpos E_hi l_st mκ κ D S M u hE_bound hE_rep
    have hD2 : 2 ≤ D := le_max_right _ _
    set w : ℝ := 1 / ((W_samp (Nat.pair D mκ) : ℝ) + 1)
    set M_const : ℝ := (K_samp (Nat.pair D (Nat.pair mκ (Nat.pair b0 S))) : ℝ) + 1
    have hwi_le_Wmin : W_samp (Nat.pair D mκ) + 1 ≤ Wmin := by
      unfold Wmin maxWidthRecip
      have hmem : stage.val ∈ range d := Finset.mem_range.mpr stage.isLt
      have hfold : ∀ (s : Finset ℕ) (a : ℕ), a ∈ s →
          W_samp (Nat.pair (max d 2) (2 * collarRecip W_samp A_gap d a)) + 1 ≤
          s.fold max 1 (fun i => W_samp (Nat.pair (max d 2) (2 * collarRecip W_samp A_gap d i)) + 1) := by
        intro s a ha
        induction s using Finset.induction_on with
        | empty => exact absurd ha (Finset.notMem_empty _)
        | insert x s hx ih =>
          rw [Finset.fold_insert hx]
          rcases Finset.mem_insert.mp ha with rfl | ha'
          · exact le_max_left _ _
          · exact le_max_of_le_right (ih ha')
      exact hfold (range d) stage.val hmem
    have hMconst_le : M_const ≤ (Msamp : ℝ) := by
      have hnat : K_samp (Nat.pair D (Nat.pair mκ (Nat.pair b0 S))) + 1 ≤ Msamp := by
        unfold Msamp sampScaleBound
        have hmem : stage.val ∈ range d := Finset.mem_range.mpr stage.isLt
        have hfold : ∀ (s : Finset ℕ) (a : ℕ), a ∈ s →
            K_samp (Nat.pair (max d 2) (Nat.pair (2 * collarRecip W_samp A_gap d a) (Nat.pair b0 S))) + 1 ≤
            s.fold max 1 (fun i =>
              K_samp (Nat.pair (max d 2) (Nat.pair (2 * collarRecip W_samp A_gap d i) (Nat.pair b0 S))) + 1) := by
          intro s a ha
          induction s using Finset.induction_on with
          | empty => exact absurd ha (Finset.notMem_empty _)
          | insert x s hx ih =>
            rw [Finset.fold_insert hx]
            rcases Finset.mem_insert.mp ha with rfl | ha'
            · exact le_max_left _ _
            · exact le_max_of_le_right (ih ha')
        exact hfold (range d) stage.val hmem
      dsimp only [M_const]; exact_mod_cast hnat
    have hl_le_w : (l_st : ℝ) ≤ w * (n : ℝ) + 1 := by
      have hcol_step : W_samp (Nat.pair D mκ) + 1 ≤ collarRecip W_samp A_gap d (stage.val + 1) := by
        dsimp only [D, mκ]
        simp only [collarRecip]
        have hmr := le_max_left (W_samp (Nat.pair (max d 2) (2 * collarRecip W_samp A_gap d stage.val)) + 1)
          (collarRecip W_samp A_gap d stage.val)
        omega
      have hdiv : (l_st : ℝ) ≤ (n : ℝ) / (collarRecip W_samp A_gap d (stage.val + 1) : ℝ) := by
        dsimp only [l_st, eCol]; exact Nat.cast_div_le
      have hdiv2 : (n : ℝ) / (collarRecip W_samp A_gap d (stage.val + 1) : ℝ) ≤ w * (n : ℝ) := by
        dsimp only [w]; rw [one_div_mul_eq_div]
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast hcol_step)
      linarith
    have hblk_w : ∀ j : Fin b, lo j ≤ hi j ∧ hi j ≤ n ∧ ((hi j - lo j : ℕ) : ℝ) ≤ w * (n : ℝ) + 1 := by
      intro j
      refine ⟨le_of_lt (hblk_props j).1, (hblk_props j).2.1, ?_⟩
      have hcast : ((hi j - lo j : ℕ) : ℝ) ≤ ((n / Wmin + 1 : ℕ) : ℝ) := by exact_mod_cast (hblk_props j).2.2
      push_cast at hcast
      have hdiv : ((n / Wmin : ℕ) : ℝ) ≤ (n : ℝ) / (Wmin : ℝ) := Nat.cast_div_le (m := n) (n := Wmin)
      have hdiv2 : (n : ℝ) / (Wmin : ℝ) ≤ w * (n : ℝ) := by
        dsimp only [w]; rw [one_div_mul_eq_div]
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast hwi_le_Wmin)
      linarith
    have hlam := hsamp_spec D mκ b0 S hD2 n b l_st lo hi hn1 hb_le
      (heCol_ge1 ⟨stage.val + 1, Nat.succ_lt_succ stage.isLt⟩) hl_le_w
      (heCol_half ⟨stage.val + 1, Nat.succ_lt_succ stage.isLt⟩) hblk_w hpart
      E_hi M M u (le_of_lt (Real.exp_pos _)) (le_of_lt (Real.exp_pos _))
      (le_min (by norm_num) (by positivity)) (min_le_left _ _)
      hE_bound hE_rep L U hL1 hLU hU ArithmeticFunction.vonMangoldt (Or.inl rfl)
    have hone := hsamp_spec D mκ b0 S hD2 n b l_st lo hi hn1 hb_le
      (heCol_ge1 ⟨stage.val + 1, Nat.succ_lt_succ stage.isLt⟩) hl_le_w
      (heCol_half ⟨stage.val + 1, Nat.succ_lt_succ stage.isLt⟩) hblk_w hpart
      E_hi M M u (le_of_lt (Real.exp_pos _)) (le_of_lt (Real.exp_pos _))
      (le_min (by norm_num) (by positivity)) (min_le_left _ _)
      hE_bound hE_rep L U hL1 hLU hU (fun _ => 1) (Or.inr rfl)
    have hsplit_w :
        (∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U ∧ m % 2 = 1),
          ((weightDn m : ℝ) : ℂ) * E_hi m) / (2 : ℂ) ^ n =
        (∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U ∧ m % 2 = 1),
          ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * E_hi m) / (2 : ℂ) ^ n -
        2 * ((∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U ∧ m % 2 = 1),
          (((1 : ℝ) : ℂ)) * E_hi m) / (2 : ℂ) ^ n) := by
      rw [← mul_div_assoc, ← sub_div, Finset.mul_sum, ← Finset.sum_sub_distrib]
      congr 1; refine Finset.sum_congr rfl fun m hm => ?_
      have hodd : m % 2 = 1 := (Finset.mem_filter.mp hm).2.2.2
      unfold weightDn; rw [if_pos hodd]; push_cast; ring
    rw [hsplit_w]
    have htri : ‖(∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U ∧ m % 2 = 1),
          ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * E_hi m) / (2 : ℂ) ^ n -
        2 * ((∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U ∧ m % 2 = 1),
          (((1 : ℝ) : ℂ)) * E_hi m) / (2 : ℂ) ^ n)‖ ≤
        3 * (M_const * (n : ℝ) ^ M_const *
          (M * Real.sqrt u + (M + M) * (2 : ℝ) ^ (-(n : ℝ) / M_const))) := by
      calc ‖(∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U ∧ m % 2 = 1),
              ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * E_hi m) / (2 : ℂ) ^ n -
            2 * ((∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U ∧ m % 2 = 1),
              (((1 : ℝ) : ℂ)) * E_hi m) / (2 : ℂ) ^ n)‖
          ≤ ‖(∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U ∧ m % 2 = 1),
              ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * E_hi m) / (2 : ℂ) ^ n‖ +
            ‖2 * ((∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U ∧ m % 2 = 1),
              (((1 : ℝ) : ℂ)) * E_hi m) / (2 : ℂ) ^ n)‖ := norm_sub_le _ _
        _ = ‖(∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U ∧ m % 2 = 1),
              ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * E_hi m) / (2 : ℂ) ^ n‖ +
            2 * ‖(∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U ∧ m % 2 = 1),
              (((1 : ℝ) : ℂ)) * E_hi m) / (2 : ℂ) ^ n‖ := by rw [norm_mul, Complex.norm_ofNat]
        _ ≤ M_const * (n : ℝ) ^ M_const *
              (M * Real.sqrt u + (M + M) * (2 : ℝ) ^ (-(n : ℝ) / M_const)) +
            2 * (M_const * (n : ℝ) ^ M_const *
              (M * Real.sqrt u + (M + M) * (2 : ℝ) ^ (-(n : ℝ) / M_const))) :=
            add_le_add hlam (mul_le_mul_of_nonneg_left hone (by norm_num))
        _ = 3 * (M_const * (n : ℝ) ^ M_const *
              (M * Real.sqrt u + (M + M) * (2 : ℝ) ^ (-(n : ℝ) / M_const))) := by ring
    have hmono : M_const * (n : ℝ) ^ M_const *
          (M * Real.sqrt u + (M + M) * (2 : ℝ) ^ (-(n : ℝ) / M_const)) ≤
        (Msamp : ℝ) * (n : ℝ) ^ (Msamp : ℝ) *
          (M * Real.sqrt u + (M + M) * (2 : ℝ) ^ (-(n : ℝ) / (Msamp : ℝ))) := by
      have hMc_pos : 0 < M_const := by positivity
      have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      have hpow_le : (n : ℝ) ^ M_const ≤ (n : ℝ) ^ (Msamp : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hn_ge1 hMconst_le
      have h2_le : (2 : ℝ) ^ (-(n : ℝ) / M_const) ≤ (2 : ℝ) ^ (-(n : ℝ) / (Msamp : ℝ)) := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        have hdiv : (n : ℝ) / (Msamp : ℝ) ≤ (n : ℝ) / M_const :=
          div_le_div_of_nonneg_left (by positivity) hMc_pos hMconst_le
        linarith [show -(n : ℝ) / M_const = -((n : ℝ) / M_const) by ring,
                  show -(n : ℝ) / (Msamp : ℝ) = -((n : ℝ) / (Msamp : ℝ)) by ring]
      gcongr
    have hts : 3 * (M_const * (n : ℝ) ^ M_const *
          (M * Real.sqrt u + (M + M) * (2 : ℝ) ^ (-(n : ℝ) / M_const))) ≤
        3 * (Msamp : ℝ) * (n : ℝ) ^ (Msamp : ℝ) *
          (M * Real.sqrt u + (M + M) * (2 : ℝ) ^ (-(n : ℝ) / (Msamp : ℝ))) := by
      have h3 := mul_le_mul_of_nonneg_left hmono (by norm_num : (0 : ℝ) ≤ 3)
      linarith
    have hbd := high_sampler_numeric_bound hn_large hpos
    linarith
  let isInteriorBlock (r_col : Fin (d + 1)) (j : Fin b) : Prop :=
    lo j < hi j ∧ eCol r_col ≤ lo j ∧ hi j ≤ n - eCol r_col
  have hkappa_of_interior : ∀ (stage : Fin d) (j : Fin b),
      isInteriorBlock ⟨stage.val, Nat.lt_succ_of_lt stage.isLt⟩ j →
      let mκ := 2 * collarRecip W_samp A_gap d stage.val
      let κ : ℝ := 1 / ((mκ : ℝ) + 5)
      lo j < hi j ∧ κ * (n : ℝ) ≤ (lo j : ℝ) ∧ (hi j : ℝ) ≤ (1 - κ) * (n : ℝ) := by
    intro stage j ⟨hlt, hlo, hhi⟩ mκ κ
    have h1 : (n : ℝ) / ((mκ : ℝ) + 5) ≤ (eCol ⟨stage.val, Nat.lt_succ_of_lt stage.isLt⟩ : ℝ) := by
      dsimp only [eCol, mκ]
      set A := collarRecip W_samp A_gap d stage.val
      have hA : 10 ≤ A := hcol_ge10 stage.val
      have hq : (n : ℝ) / (A : ℝ) - 1 ≤ ((n / A : ℕ) : ℝ) := by
        have := Nat.lt_div_mul_add (show 0 < A by omega) (a := n)
        have hcast : (n : ℝ) < ((n / A : ℕ) : ℝ) * (A : ℝ) + (A : ℝ) := by exact_mod_cast this
        rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]; linarith
      have hgap : (n : ℝ) / (2 * (A : ℝ) + 5) ≤ (n : ℝ) / (A : ℝ) - 1 := by
        rw [le_sub_iff_add_le, le_div_iff₀ (by positivity)]
        have h2A : (2 * (A : ℝ) + 5) > 0 := by positivity
        have hAd_n : (32 : ℝ) * (A : ℝ) ≤ (n : ℝ) := by
          have := hcol_mono stage.val d (le_of_lt stage.isLt)
          exact_mod_cast (show 32 * A ≤ n by omega)
        have hA10 : (10 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
        have h1' : (A : ℝ) * (2 * (A : ℝ) + 5) ≤ (32 * (A : ℝ)) * ((A : ℝ) + 5) := by
          have : 2 * (A : ℝ) + 5 ≤ 32 * ((A : ℝ) + 5) := by linarith
          calc (A : ℝ) * (2 * (A : ℝ) + 5) ≤ (A : ℝ) * (32 * ((A : ℝ) + 5)) :=
                mul_le_mul_of_nonneg_left this (by positivity)
            _ = (32 * (A : ℝ)) * ((A : ℝ) + 5) := by ring
        have h2' : (32 * (A : ℝ)) * ((A : ℝ) + 5) ≤ (n : ℝ) * ((A : ℝ) + 5) :=
          mul_le_mul_of_nonneg_right hAd_n (by positivity)
        calc ((n : ℝ) / (2 * (A : ℝ) + 5) + 1) * (A : ℝ)
            = ((n : ℝ) * (A : ℝ) + (A : ℝ) * (2 * (A : ℝ) + 5)) / (2 * (A : ℝ) + 5) := by field_simp
          _ ≤ ((n : ℝ) * (2 * (A : ℝ) + 5)) / (2 * (A : ℝ) + 5) := by
              apply div_le_div_of_nonneg_right _ (le_of_lt h2A); linarith
          _ = (n : ℝ) := by field_simp
      have hgap' : (n : ℝ) / ((mκ : ℝ) + 5) ≤ (n : ℝ) / (A : ℝ) - 1 := by
        dsimp only [mκ]; push_cast; exact hgap
      exact le_trans hgap' hq
    refine ⟨hlt, ?_, ?_⟩
    · have hlo' : (eCol ⟨stage.val, Nat.lt_succ_of_lt stage.isLt⟩ : ℝ) ≤ (lo j : ℝ) := by exact_mod_cast hlo
      dsimp only [κ]; rw [one_div_mul_eq_div]; exact le_trans h1 hlo'
    · have hhi' : (hi j : ℝ) ≤ (n : ℝ) - (eCol ⟨stage.val, Nat.lt_succ_of_lt stage.isLt⟩ : ℝ) := by
        have hle_n : eCol ⟨stage.val, Nat.lt_succ_of_lt stage.isLt⟩ ≤ n := by
          have := heCol_half ⟨stage.val, Nat.lt_succ_of_lt stage.isLt⟩; omega
        rw [← Nat.cast_sub hle_n]; exact_mod_cast hhi
      have : (1 - κ) * (n : ℝ) = (n : ℝ) - (n : ℝ) / ((mκ : ℝ) + 5) := by dsimp only [κ]; ring
      rw [this]; linarith
  let projLabel (l₁ l₂ : ℕ) (z : Label) : Label :=
    (z.1 % 2 ^ l₁, z.2 / 2 ^ (l₂ - l₁))
  have hprojLabel_eq : ∀ {l₁ l₂ m : ℕ}, l₁ ≤ l₂ → l₂ ≤ n →
      projLabel l₁ l₂ (label n l₂ m) = label n l₁ m := by
    intro l₁ l₂ m h12 h2n
    unfold projLabel label
    ext
    · exact Nat.mod_mod_of_dvd m (Nat.pow_dvd_pow 2 h12)
    · rw [Nat.div_div_eq_div_mul, ← pow_add, show (n - l₂) + (l₂ - l₁) = n - l₁ by omega]
  have hprojLabel_mem : ∀ {l₁ l₂ : ℕ} {z : Label}, l₁ ≤ l₂ → l₂ ≤ n →
      z ∈ cells n l₂ → projLabel l₁ l₂ z ∈ cells n l₁ := by
    intro l₁ l₂ z h12 h2n hz
    rcases Finset.mem_image.mp hz with ⟨m, hm, rfl⟩
    rw [hprojLabel_eq h12 h2n]
    exact Finset.mem_image_of_mem _ hm
  let collarWord (l_col : ℕ) (z : Label) : Word n := fun i =>
    if i.val < l_col then (if z.1.testBit i.val then 1 else 0)
    else if n - l_col ≤ i.val then (if z.2.testBit (i.val - (n - l_col)) then 1 else 0)
    else 0
  have hcollar_bits : ∀ {l_col m : ℕ}, 2 * l_col ≤ n → m < 2 ^ n →
      ∀ i : Fin n, (i.val < l_col ∨ n - l_col ≤ i.val) →
        bits n m i = collarWord l_col (label n l_col m) i := by
    intro l_col m h2l hm i hi
    unfold bits collarWord label
    rcases hi with hlo | hhi
    · rw [if_pos hlo, Nat.testBit_mod_two_pow, decide_eq_true hlo, Bool.true_and]
    · have hnot : ¬ (i.val < l_col) := by omega
      rw [if_neg hnot, if_pos hhi, Nat.testBit_div_two_pow, Nat.sub_add_cancel hhi]
  -- Descending induction over `k = d, ..., 0`:
  have hdescent_stage : ∀ (k : ℕ) (hk : k ≤ d),
      ∃ (pos : ℕ) (E_rem : ℕ → ℂ),
        pos ≤ (d - k) * (d + 1) * 2 ^ b ∧
        ‖(∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U ∧ m % 2 = 1),
            ((weightDn m : ℝ) : ℂ) * (f_orig m - E_rem m)) / (2 : ℂ) ^ n‖ ≤
          (pos : ℝ) * (Real.exp (-B) / ((Ttot : ℝ) + 1)) ∧
        (∀ z ∈ cells n (eCol ⟨k, Nat.lt_succ_of_le hk⟩),
          ∃ (terms : Finset ℕ) (T : ℕ → ProdTerm n b),
            (∑ α ∈ terms, ‖(T α).coeff‖ ≤ Real.exp ((massBudget Mbox pos : ℝ) * B)) ∧
            (∀ α ∈ terms, ProdTermValid lo hi d (max k 1) (T α) ∧
              (k = 0 → ∃ (c_α : ℂ) (endMask : Word n) (S' : Finset ℕ),
                ‖c_α‖ = ‖(T α).coeff‖ ∧
                (∀ i : Fin n, 8 * n / 25 ≤ i.val → i.val < 17 * n / 25 → endMask i = 0) ∧
                S' ⊆ Finset.Ico (8 * n / 25) (17 * n / 25) ∧
                (S'.card : ℝ) ≤ (Wterm : ℝ) * B ∧
                ((Finset.univ.filter (fun i : Fin n => endMask i ≠ 0)).card : ℝ) ≤ (Wterm : ℝ) * B ∧
                ∀ m < 2 ^ n, evalProdTerm (T α) (bits n m) =
                  c_α * walshChar endMask (bits n m) * midWalsh S' m)) ∧
            (∀ m ∈ range (2 ^ n), m % 2 = 1 → label n (eCol ⟨k, Nat.lt_succ_of_le hk⟩) m = z →
              E_rem m = ∑ α ∈ terms, evalProdTerm (T α) (bits n m))) := by
    suffices hstep : ∀ s ≤ d,
        let k := d - s
        ∃ (pos : ℕ) (E_rem : ℕ → ℂ),
          pos ≤ s * (d + 1) * 2 ^ b ∧
          ‖(∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U ∧ m % 2 = 1),
              ((weightDn m : ℝ) : ℂ) * (f_orig m - E_rem m)) / (2 : ℂ) ^ n‖ ≤
            (pos : ℝ) * (Real.exp (-B) / ((Ttot : ℝ) + 1)) ∧
          (∀ z ∈ cells n (eCol ⟨k, by omega⟩),
            ∃ (terms : Finset ℕ) (T : ℕ → ProdTerm n b),
              (∑ α ∈ terms, ‖(T α).coeff‖ ≤ Real.exp ((massBudget Mbox pos : ℝ) * B)) ∧
              (∀ α ∈ terms, ProdTermValid lo hi d (max k 1) (T α) ∧
                (k = 0 → ∃ (c_α : ℂ) (endMask : Word n) (S' : Finset ℕ),
                  ‖c_α‖ = ‖(T α).coeff‖ ∧
                  (∀ i : Fin n, 8 * n / 25 ≤ i.val → i.val < 17 * n / 25 → endMask i = 0) ∧
                  S' ⊆ Finset.Ico (8 * n / 25) (17 * n / 25) ∧
                  (S'.card : ℝ) ≤ (Wterm : ℝ) * B ∧
                  ((Finset.univ.filter (fun i : Fin n => endMask i ≠ 0)).card : ℝ) ≤ (Wterm : ℝ) * B ∧
                  ∀ m < 2 ^ n, evalProdTerm (T α) (bits n m) =
                    c_α * walshChar endMask (bits n m) * midWalsh S' m)) ∧
              (∀ m ∈ range (2 ^ n), m % 2 = 1 → label n (eCol ⟨k, by omega⟩) m = z →
                E_rem m = ∑ α ∈ terms, evalProdTerm (T α) (bits n m))) by
      intro k hk
      have := hstep (d - k) (Nat.sub_le d k)
      simpa [Nat.sub_sub_self hk] using this
    intro s hs
    induction s with
    | zero =>
      refine ⟨0, f_orig, by simp, by simp, ?_⟩
      intro z hz
      let T0 : ProdTerm n b :=
        { coeff := v z * phaseVal (blockComp lo hi ∅ (P z)) 0
          phase := fun V => if 1 ≤ V.card ∧ V.card ≤ d then blockComp lo hi V (P z) else 0 }
      refine ⟨{0}, fun _ => T0, ?_, ?_, ?_⟩
      · simp only [Finset.sum_singleton, T0, norm_mul, norm_phaseVal, mul_one,
          massBudget, Nat.cast_zero, zero_mul, Real.exp_zero]
        exact hv z hz
      · intro α hα
        simp only [Finset.mem_singleton] at hα; subst hα
        refine ⟨⟨?_, ?_, ?_, ?_⟩, fun h0 => absurd h0 (by omega)⟩
        · intro V; dsimp only [T0]; split_ifs
          · exact blockComp_degreeLE lo hi V (hP z hz)
          · exact degreeLE_le (Nat.zero_le d) (degreeLE_zero_of_const 0)
        · intro V x; dsimp only [T0]; split_ifs
          · unfold blockComp; refine Finset.sum_congr rfl fun W hW => ?_
            have hWV := Finset.mem_powerset.mp hW
            have hkk : keepBlockSet lo hi W (keepBlockSet lo hi V x) = keepBlockSet lo hi W x := by
              ext i; simp only [keepBlockSet]
              by_cases h1 : ∃ j ∈ W, lo j ≤ i.val ∧ i.val < hi j
              · obtain ⟨j, hjW, h1', h2'⟩ := h1
                simp [show ∃ j ∈ W, lo j ≤ i.val ∧ i.val < hi j from ⟨j, hjW, h1', h2'⟩,
                      show ∃ j ∈ V, lo j ≤ i.val ∧ i.val < hi j from ⟨j, hWV hjW, h1', h2'⟩]
              · simp [h1]
            simp [hkk]
          · rfl
        · intro V j hjV x hx0; dsimp only [T0]; split_ifs
          · exact blockComp_vanish_zero_block lo hi V (P z) x j hjV hx0
          · rfl
        · intro V hV; dsimp only [T0]
          have hnot : ¬ (1 ≤ V.card ∧ V.card ≤ d) := by
            rcases hV with h0 | hgt
            · rw [h0]; simp
            · omega
          rw [if_neg hnot]; intro; rfl
      · intro m hm _ hlab
        have hm' : m < 2 ^ n := Finset.mem_range.mp hm
        have hlab' : label n e_init m = z := hlab
        simp only [Finset.sum_singleton, f_orig, if_pos hm', hlab']
        unfold evalProdTerm phaseAt T0
        have hsumP := blockComp_sum lo hi hpart (P z) (bits n m)
        have hempty : blockComp lo hi ∅ (P z) (bits n m) = blockComp lo hi ∅ (P z) 0 := by
          unfold blockComp; simp; congr 1; ext i; unfold keepBlockSet; simp
        have hprod_eq : (∏ V : Finset (Fin b),
            phaseVal (if 1 ≤ V.card ∧ V.card ≤ d then blockComp lo hi V (P z) else 0) (bits n m)) =
            phaseVal (∑ V ∈ Finset.univ.filter (fun V : Finset (Fin b) => 1 ≤ V.card ∧ V.card ≤ d),
              blockComp lo hi V (P z)) (bits n m) := by
          have h1 : ∀ V : Finset (Fin b),
              phaseVal (if 1 ≤ V.card ∧ V.card ≤ d then blockComp lo hi V (P z) else 0) (bits n m) =
              if 1 ≤ V.card ∧ V.card ≤ d then phaseVal (blockComp lo hi V (P z)) (bits n m) else 1 := by
            intro V; split_ifs <;> simp [phaseVal]
          simp_rw [h1, ← Finset.prod_filter]
          have hprod_phase : ∀ (F : Finset (Finset (Fin b))) (f : Finset (Fin b) → Phase n),
              ∏ V ∈ F, phaseVal (f V) (bits n m) = phaseVal (∑ V ∈ F, f V) (bits n m) := by
            intro F f
            induction F using Finset.induction_on with
            | empty => simp [phaseVal]
            | insert a F ha ih =>
              rw [Finset.prod_insert ha, Finset.sum_insert ha, ih]
              unfold phaseVal; simp only [Pi.add_apply, AddCircle.toCircle_add, Circle.coe_mul]
          exact hprod_phase _ _
        rw [hprod_eq, mul_assoc]; congr 1
        unfold phaseVal; rw [← Circle.coe_mul, ← AddCircle.toCircle_add]; congr 2
        simp only [Finset.sum_apply]; rw [← hsumP, ← hempty]
        have hsplit : (∑ V : Finset (Fin b), blockComp lo hi V (P z) (bits n m)) =
            blockComp lo hi ∅ (P z) (bits n m) +
            ∑ V ∈ Finset.univ.filter (fun V : Finset (Fin b) => 1 ≤ V.card ∧ V.card ≤ d),
              blockComp lo hi V (P z) (bits n m) := by
          rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (∅ : Finset (Fin b))), add_comm]; congr 1
          symm
          refine Finset.sum_subset (fun V hV => ?_) (fun V hV hnot => ?_)
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hV
            exact Finset.mem_erase.mpr ⟨by intro h0; rw [h0] at hV; simp at hV, Finset.mem_univ _⟩
          · have hne_empty : V ≠ ∅ := (Finset.mem_erase.mp hV).1
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
            have hcard_pos : 1 ≤ V.card := Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp hne_empty)
            exact blockComp_vanish_of_gt_deg lo hi hpart V (P z) (hP z hz) (by omega) (bits n m)
        exact hsplit
    | succ s ih =>
      obtain ⟨pos₀, E₀, hpos₀_le, hE₀_err, hE₀_rep⟩ := ih (Nat.le_of_succ_le hs)
      set k := d - s
      have hk1 : 1 ≤ k := by omega
      have hmaxk : max k 1 = k := Nat.max_eq_left hk1
      let stage : Fin d := ⟨k - 1, by omega⟩
      let intK : Finset (Finset (Fin b)) :=
        Finset.univ.powerset.filter (fun U =>
          U.card = k ∧ ∀ r ∈ U, isInteriorBlock ⟨k - 1, by omega⟩ r)
      have hintK_card : intK.card ≤ 2 ^ b := by
        calc intK.card ≤ (Finset.univ : Finset (Fin b)).powerset.card := Finset.card_filter_le _ _
          _ = 2 ^ b := by simp
      have hinner_U : ∀ (L_U : List (Finset (Fin b))),
          L_U.Nodup → (∀ U ∈ L_U, U ∈ intK) →
          ∃ (pos₁ : ℕ) (E₁ : ℕ → ℂ),
            pos₁ ≤ pos₀ + L_U.length * (d + 1) ∧
            ‖(∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U ∧ m % 2 = 1),
                ((weightDn m : ℝ) : ℂ) * (f_orig m - E₁ m)) / (2 : ℂ) ^ n‖ ≤
              (pos₁ : ℝ) * (Real.exp (-B) / ((Ttot : ℝ) + 1)) ∧
            (∀ z ∈ cells n (eCol ⟨k, by omega⟩),
              ∃ (terms : Finset ℕ) (T : ℕ → ProdTerm n b),
                (∑ α ∈ terms, ‖(T α).coeff‖ ≤ Real.exp ((massBudget Mbox pos₁ : ℝ) * B)) ∧
                (∀ α ∈ terms, ProdTermValid lo hi d k (T α) ∧
                  (∀ U ∈ L_U,
                    (2 ≤ k → (T α).phase U = 0) ∧
                    (k = 1 → degreeLE 1 ((T α).phase U) ∧
                      ∃ (c : ℂ) (w : Word n), ‖c‖ = 1 ∧
                        (∀ x, phaseVal ((T α).phase U) x = c * walshChar w x) ∧
                        (∀ i : Fin n, (¬ ∃ r ∈ U, lo r ≤ i.val ∧ i.val < hi r) → w i = 0) ∧
                        ((Finset.univ.filter (fun i : Fin n => w i ≠ 0)).card : ℝ) ≤
                          (threshMult Mbox Ttot : ℝ) * B))) ∧
                (∀ m ∈ range (2 ^ n), m % 2 = 1 → label n (eCol ⟨k, by omega⟩) m = z →
                  E₁ m = ∑ α ∈ terms, evalProdTerm (T α) (bits n m))) := by
        intro L_U hnodup hmem_intK
        induction L_U with
        | nil =>
          refine ⟨pos₀, E₀, by simp, hE₀_err, ?_⟩
          intro z hz
          obtain ⟨terms, T, hmass_le, hvalid, heval⟩ := hE₀_rep z hz
          exact ⟨terms, T, hmass_le, fun α hα => ⟨hmaxk ▸ (hvalid α hα).1, fun U hU => by simp at hU⟩, heval⟩
        | cons U₀ rest ihU =>
          rw [List.nodup_cons] at hnodup
          obtain ⟨hU₀_not, hrest_nodup⟩ := hnodup
          obtain ⟨pos_r, E_r, hpos_r_le, hE_r_err, hE_r_rep⟩ :=
            ihU hrest_nodup (fun U hU => hmem_intK U (List.mem_cons_of_mem _ hU))
          have hU₀_int : U₀ ∈ intK := hmem_intK U₀ (by simp)
          have hU₀_card : U₀.card = k := (Finset.mem_filter.mp hU₀_int).2.1
          have hU₀_iblk : ∀ r ∈ U₀, isInteriorBlock ⟨k - 1, by omega⟩ r := (Finset.mem_filter.mp hU₀_int).2.2
          have hpos_r_lt : pos_r + (d + 1) ≤ Ttot := by
            have hlen_le : rest.length + 1 ≤ 2 ^ b := by
              have hcard_le : (U₀ :: rest).toFinset.card ≤ intK.card := by
                apply Finset.card_le_card; intro V hV; exact hmem_intK V (List.mem_toFinset.mp hV)
              rw [List.toFinset_card_of_nodup (List.nodup_cons.mpr ⟨hU₀_not, hrest_nodup⟩)] at hcard_le
              exact le_trans hcard_le hintK_card
            have hTtot_ge : s * (d + 1) * 2 ^ b + 2 ^ b * (d + 1) ≤ Ttot := by
              unfold Ttot totalTests
              have h2b : 2 ^ b ≤ 2 ^ b0 := Nat.pow_le_pow_right (by norm_num) hb_le
              have hs1 : s + 1 ≤ d + 2 := by omega
              calc s * (d + 1) * 2 ^ b + 2 ^ b * (d + 1)
                  = (s + 1) * (d + 1) * 2 ^ b := by ring
                _ ≤ (d + 2) * (d + 1) * 2 ^ b0 := by gcongr
                _ = (d + 1) * (d + 2) * 2 ^ b0 := by ring
            have : (rest.length + 1) * (d + 1) ≤ 2 ^ b * (d + 1) := Nat.mul_le_mul_right _ hlen_le
            have hlen_mul : rest.length * (d + 1) + (d + 1) = (rest.length + 1) * (d + 1) := by ring
            omega
          have hdeg_desc : ∀ t ≤ d - 1,
              ∃ (pos_t : ℕ) (E_t : ℕ → ℂ),
                pos_t ≤ pos_r + t ∧
                ‖(∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U ∧ m % 2 = 1),
                    ((weightDn m : ℝ) : ℂ) * (f_orig m - E_t m)) / (2 : ℂ) ^ n‖ ≤
                  (pos_t : ℝ) * (Real.exp (-B) / ((Ttot : ℝ) + 1)) ∧
                (∀ z ∈ cells n (eCol ⟨k, by omega⟩),
                  ∃ (terms : Finset ℕ) (T : ℕ → ProdTerm n b),
                    (∑ α ∈ terms, ‖(T α).coeff‖ ≤ Real.exp ((massBudget Mbox pos_t : ℝ) * B)) ∧
                    (∀ α ∈ terms, ProdTermValid lo hi d k (T α) ∧
                      degreeLE (d - t) ((T α).phase U₀) ∧
                      (∀ U ∈ rest,
                        (2 ≤ k → (T α).phase U = 0) ∧
                        (k = 1 → degreeLE 1 ((T α).phase U) ∧
                          ∃ (c : ℂ) (w : Word n), ‖c‖ = 1 ∧
                            (∀ x, phaseVal ((T α).phase U) x = c * walshChar w x) ∧
                            (∀ i : Fin n, (¬ ∃ r ∈ U, lo r ≤ i.val ∧ i.val < hi r) → w i = 0) ∧
                            ((Finset.univ.filter (fun i : Fin n => w i ≠ 0)).card : ℝ) ≤
                              (threshMult Mbox Ttot : ℝ) * B))) ∧
                    (∀ m ∈ range (2 ^ n), m % 2 = 1 → label n (eCol ⟨k, by omega⟩) m = z →
                      E_t m = ∑ α ∈ terms, evalProdTerm (T α) (bits n m))) := by
            intro t ht
            induction t with
            | zero =>
              refine ⟨pos_r, E_r, by simp, hE_r_err, ?_⟩
              intro z hz
              obtain ⟨terms, T, hm_le, hval, hev⟩ := hE_r_rep z hz
              exact ⟨terms, T, hm_le, fun α hα => ⟨(hval α hα).1, (hval α hα).1.1 U₀, (hval α hα).2⟩, hev⟩
            | succ t iht =>
              obtain ⟨pos_t, E_t, hpos_t_le, hE_t_err, hE_t_rep⟩ := iht (Nat.le_of_succ_le ht)
              set j := d - t
              have hj2 : 2 ≤ j := by
                have ht2 : t + 2 ≤ d := by
                  have hd2 : 2 ≤ d := Nat.succ_le_of_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ t) ht) |> fun h => by
                    clear hE_t_rep hE_r_rep hE₀_rep hP hE₀_err; omega
                  clear hE_t_rep hE_r_rep hE₀_rep hP hE₀_err; omega
                dsimp only [j]
                exact (Nat.le_sub_iff_add_le (le_trans (by norm_num) ht2)).mpr (by omega)
              by_cases hjk : j < k
              · refine ⟨pos_t, E_t, by omega, hE_t_err, ?_⟩
                intro z hz
                obtain ⟨terms, T, hm_le, hval, hev⟩ := hE_t_rep z hz
                refine ⟨terms, T, hm_le, fun α hα => ?_, hev⟩
                have hvan0 : (T α).phase U₀ = 0 := by
                  have hbc : blockComp lo hi U₀ ((T α).phase U₀) = 0 := funext fun w =>
                    blockComp_vanish_of_gt_deg lo hi hpart U₀ ((T α).phase U₀) (hval α hα).2.1
                      (by rw [hU₀_card]; exact hjk) w
                  have heq_bc : blockComp lo hi U₀ ((T α).phase U₀) = (T α).phase U₀ := by
                    ext x; unfold blockComp
                    rw [Finset.sum_eq_single U₀]
                    · simp [(hval α hα).1.2.1 U₀ x]
                    · intro W hW hWne
                      obtain ⟨r, hrU, hrW⟩ := Finset.exists_of_ssubset
                        (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.mem_powerset.mp hW, hWne⟩)
                      have hzero : (T α).phase U₀ (keepBlockSet lo hi W x) = 0 := by
                        apply (hval α hα).1.2.2.1 U₀ r hrU
                        intro i hlo hhi; unfold keepBlockSet; rw [if_neg]
                        rintro ⟨r', hr'W, hlo', hhi'⟩
                        exact hrW ((hpart i).unique ⟨hlo', hhi'⟩ ⟨hlo, hhi⟩ ▸ hr'W)
                      simp [hzero]
                    · intro h; exact absurd (Finset.mem_powerset_self U₀) h
                  rw [← heq_bc]; exact hbc
                refine ⟨(hval α hα).1, ?_, (hval α hα).2.2⟩
                rw [hvan0]; exact degreeLE_le (Nat.zero_le _) (degreeLE_zero_of_const 0)
              · push_neg at hjk
                have hpos_t_lt : pos_t < Ttot := by omega
                let K_t := threshMult Mbox pos_t
                let isHigh (P_u : Phase n) : Prop := (K_t : ℝ) * B < Lcost j P_u
                let E_hi : ℕ → ℂ := fun m =>
                  if hm : m < 2 ^ n ∧ m % 2 = 1 then
                    let z := label n (eCol ⟨k, by omega⟩) m
                    if hz : z ∈ cells n (eCol ⟨k, by omega⟩) then
                      let terms := Classical.choose (hE_t_rep z hz)
                      let T := Classical.choose (Classical.choose_spec (hE_t_rep z hz))
                      ∑ α ∈ terms.filter (fun α => isHigh ((T α).phase U₀)),
                        evalProdTerm (T α) (bits n m)
                    else 0
                  else 0
                let E_lo : ℕ → ℂ := fun m => E_t m - E_hi m
                have hE_hi_norm : ∀ m ∈ range (2 ^ n), m % 2 = 1 →
                    ‖E_hi m‖ ≤ Real.exp ((massBudget Mbox pos_t : ℝ) * B) := by
                  intro m hm hodd
                  have hm' : m < 2 ^ n := Finset.mem_range.mp hm
                  set z := label n (eCol ⟨k, by omega⟩) m
                  have hz : z ∈ cells n (eCol ⟨k, by omega⟩) :=
                    Finset.mem_image_of_mem _ hm
                  dsimp only [E_hi]; rw [dif_pos ⟨hm', hodd⟩, dif_pos hz]
                  set terms := Classical.choose (hE_t_rep z hz)
                  set T := Classical.choose (Classical.choose_spec (hE_t_rep z hz))
                  have hspec := Classical.choose_spec (Classical.choose_spec (hE_t_rep z hz))
                  calc ‖∑ α ∈ terms.filter (fun α => isHigh ((T α).phase U₀)), evalProdTerm (T α) (bits n m)‖
                      ≤ ∑ α ∈ terms.filter (fun α => isHigh ((T α).phase U₀)), ‖(T α).coeff‖ := by
                        refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun α _ => ?_)
                        unfold evalProdTerm; rw [norm_mul, norm_prod]; simp [norm_phaseVal]
                    _ ≤ Real.exp ((massBudget Mbox pos_t : ℝ) * B) :=
                        le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                          (fun _ _ _ => norm_nonneg _)) hspec.1
                have hE_hi_bound :
                    ‖(∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U ∧ m % 2 = 1),
                        ((weightDn m : ℝ) : ℂ) * E_hi m) / (2 : ℂ) ^ n‖ ≤
                      Real.exp (-B) / ((Ttot : ℝ) + 1) := by
                  apply hodd_from_samp stage pos_t hpos_t_lt E_hi hE_hi_norm
                  intro z hz_st
                  have hz : z ∈ cells n (eCol ⟨k, by omega⟩) := by
                    simpa [stage, Nat.sub_add_cancel hk1] using hz_st
                  set terms := Classical.choose (hE_t_rep z hz)
                  set T := Classical.choose (Classical.choose_spec (hE_t_rep z hz))
                  have hspec := Classical.choose_spec (Classical.choose_spec (hE_t_rep z hz))
                  let otherV : Finset (Finset (Fin b)) :=
                    (Finset.univ.powerset.filter (fun V => 1 ≤ V.card ∧ V.card ≤ k)).erase U₀
                  let eOther := otherV.equivFin
                  refine ⟨terms.filter (fun α => isHigh ((T α).phase U₀)),
                    fun α => (T α).coeff,
                    fun α => mkBlockTable lo hi U₀ hblk_basic hpart ((T α).phase U₀),
                    fun _ => otherV.card,
                    fun α q => mkBlockTable lo hi (eOther.symm q).val hblk_basic hpart ((T α).phase (eOther.symm q).val),
                    le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                      (fun _ _ _ => norm_nonneg _)) hspec.1, ?_, ?_⟩
                  · intro α hα
                    have hα_mem : α ∈ terms := (Finset.mem_filter.mp hα).1
                    have hα_hi : isHigh ((T α).phase U₀) := (Finset.mem_filter.mp hα).2
                    have hTval := (hspec.2.1 α hα_mem).1
                    have hTdeg := (hspec.2.1 α hα_mem).2.1
                    refine ⟨by show 1 ≤ U₀.card; omega,
                      blockTableValid_mkBlockTable lo hi U₀ hblk_basic hpart ((T α).phase U₀)
                        (by rw [hU₀_card]; exact le_trans (by omega) (le_max_left d 2)), ?_, ?_, ?_, ?_⟩
                    · have hcard : 1 + otherV.card ≤ 2 ^ b := by
                        have hsub : insert U₀ otherV ⊆ (Finset.univ : Finset (Fin b)).powerset :=
                          Finset.subset_iff.mpr fun _ _ => Finset.mem_powerset.mpr (Finset.subset_univ _)
                        have := Finset.card_le_card hsub
                        have hne : U₀ ∉ otherV := by simp [otherV]
                        rw [Finset.card_insert_eq_ite, if_neg hne,
                          Finset.card_powerset, Finset.card_fin] at this
                        omega
                      have h2b : 2 ^ b ≤ samplerS W_samp A_gap d / 2 := by
                        unfold samplerS; rw [pow_succ, Nat.mul_div_cancel _ (by norm_num)]
                        exact Nat.pow_le_pow_right (by norm_num) hb_le
                      exact le_trans hcard h2b
                    · intro r; set eU := U₀.orderIsoOfFin rfl
                      exact hkappa_of_interior stage (eU r).val (hU₀_iblk (eU r).val (eU r).property)
                    · intro q; set Vq := (eOther.symm q).val
                      have hVq_mem : Vq ∈ otherV := (eOther.symm q).property
                      refine ⟨blockTableValid_mkBlockTable lo hi Vq hblk_basic hpart ((T α).phase Vq)
                        (by have := (Finset.mem_filter.mp (Finset.mem_erase.mp hVq_mem).2).2.2; exact le_trans (by omega) (le_max_left d 2)), ?_⟩
                      have hVq_ne : Vq ≠ U₀ := (Finset.mem_erase.mp hVq_mem).1
                      have hVq_card : Vq.card ≤ k := (Finset.mem_filter.mp (Finset.mem_erase.mp hVq_mem).2).2.2
                      have hnot_sub : ¬ (U₀ ⊆ Vq) := fun hsub =>
                        hVq_ne (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
                      obtain ⟨r_blk, hrU, hrVq⟩ := Finset.not_subset.mp hnot_sub
                      set eU := U₀.orderIsoOfFin rfl
                      refine ⟨eU.symm ⟨r_blk, hrU⟩, fun r' heq => ?_⟩
                      have h1 : ((U₀.orderIsoOfFin rfl) (eU.symm ⟨r_blk, hrU⟩)).val = r_blk := by simp [eU]
                      dsimp only [mkBlockTable] at heq; rw [h1] at heq; exact hrVq (heq ▸ (Vq.orderIsoOfFin rfl r').property)
                    · intro s_ord hs_ord
                      set smax := samplerS W_samp A_gap d + 2 * max d 2
                      have hsmax2 : 2 ≤ smax := by omega
                      have hM_le_Mbox : ((K_box (Nat.pair j (Nat.pair U₀.card smax)) : ℝ) + 1) ≤ (Mbox : ℝ) := by
                        have hnat : K_box (Nat.pair j (Nat.pair U₀.card smax)) + 1 ≤ Mbox := by
                          unfold Mbox boxScaleBound
                          refine le_trans ?_ (le_max_left _ _)
                          refine le_trans ?_ (le_max_left _ _)
                          have hfold_mem : ∀ (s : Finset ℕ) (f : ℕ → ℕ) (a : ℕ), a ∈ s →
                              f a ≤ s.fold max 1 f := by
                            intro s f a ha
                            induction s using Finset.induction_on with
                            | empty => exact absurd ha (Finset.notMem_empty _)
                            | insert x s hx ih =>
                              rw [Finset.fold_insert hx]
                              rcases Finset.mem_insert.mp ha with rfl | ha'
                              · exact le_max_left _ _
                              · exact le_max_of_le_right (ih ha')
                          exact le_trans
                            (hfold_mem (range (d + 1)) (fun t => K_box (Nat.pair j (Nat.pair t smax)) + 1)
                              U₀.card (Finset.mem_range.mpr (by omega)))
                            (hfold_mem (range (d + 1))
                              (fun jj => (range (d + 1)).fold max 1 (fun t => K_box (Nat.pair jj (Nat.pair t smax)) + 1))
                              j (Finset.mem_range.mpr (by omega)))
                        exact_mod_cast hnat
                      set eU := U₀.orderIsoOfFin rfl
                      set idxU := fun r : Fin U₀.card => (eU r).val
                      have hidxU_inj : Function.Injective idxU := fun r₁ r₂ h => eU.injective (Subtype.ext h)
                      set mU := fun r : Fin U₀.card => hi (idxU r) - lo (idxU r)
                      have hmU_pos : ∀ r, 1 ≤ mU r := fun r => by
                        dsimp only [mU]
                        have := (hU₀_iblk (idxU r) (eU r).property).1; omega
                      set P_emb : Phase (totalLen mU) :=
                        fun y => (T α).phase U₀ (embedBlockTupleLin lo hi idxU hidxU_inj hblk_basic hpart y)
                      have hP_emb_deg : degreeLE j P_emb := by
                        simpa using degreeLE_affine (embedBlockTupleLin lo hi idxU hidxU_inj hblk_basic hpart) 0 hTdeg
                      have hbox := hbox_spec j U₀.card smax hj2 (by omega) (by omega) hsmax2
                        mU s_ord hmU_pos hs_ord P_emb hP_emb_deg
                      have hanch : anchoredPhase mU P_emb = P_emb :=
                        anchoredPhase_embed_eq_self lo hi U₀ hblk_basic hpart ((T α).phase U₀) (hTval.2.2.1 U₀)
                      have hLcost : Lcost j P_emb = Lcost j ((T α).phase U₀) :=
                        Lcost_embed_eq hj2 hmass lo hi U₀ hblk_basic hpart ((T α).phase U₀) hTdeg (fun x => (hTval.2.1 U₀ x).symm)
                      rw [hanch, hLcost] at hbox
                      have hbox_le : ((K_box (Nat.pair j (Nat.pair U₀.card smax)) : ℝ) + 1) *
                            Real.exp (-(Lcost j ((T α).phase U₀) /
                              ((K_box (Nat.pair j (Nat.pair U₀.card smax)) : ℝ) + 1))) ≤
                          (Mbox : ℝ) * Real.exp (-((K_t : ℝ) * B / (Mbox : ℝ))) := by
                        have hLnonneg : 0 ≤ Lcost j ((T α).phase U₀) := by
                          have : 0 ≤ (K_t : ℝ) * B := by positivity
                          linarith [hα_hi]
                        have hexp_le : Real.exp (-(Lcost j ((T α).phase U₀) /
                              ((K_box (Nat.pair j (Nat.pair U₀.card smax)) : ℝ) + 1))) ≤
                            Real.exp (-((K_t : ℝ) * B / (Mbox : ℝ))) := by
                          apply Real.exp_le_exp.mpr
                          have h1 := div_le_div_of_nonneg_right (le_of_lt hα_hi) (by positivity : (0 : ℝ) ≤ (Mbox : ℝ))
                          have h2 := div_le_div_of_nonneg_left hLnonneg (by positivity) hM_le_Mbox
                          linarith
                        exact mul_le_mul hM_le_Mbox hexp_le (le_of_lt (Real.exp_pos _)) (by positivity)
                      have hbox_le1 : cartesianBoxNorm mU s_ord (mkBlockTable lo hi U₀ hblk_basic hpart ((T α).phase U₀)).val ≤ 1 := by
                        unfold cartesianBoxNorm mkBlockTable; dsimp only
                        have hnorm_sum : ‖∑ x : ∀ b, ZMod (2 ^ mU b), ∑ h : ∀ b, Fin (s_ord b) → ZMod (2 ^ mU b),
                            ∏ ω : ∀ b, Fin (s_ord b) → Bool,
                              conjBy (∑ b, (Finset.univ.filter fun l : Fin (s_ord b) => ω b l = true).card)
                                (phaseVal ((T α).phase U₀) (embedBlockTupleLin lo hi idxU hidxU_inj hblk_basic hpart
                                  (concatCyclic mU (fun b => x b + ∑ l, if ω b l then h b l else 0))))‖ ≤
                            (2 : ℝ) ^ (∑ b : Fin U₀.card, mU b * (s_ord b + 1)) := by
                          calc ‖∑ x, ∑ h, ∏ ω, _‖
                              ≤ ∑ x : ∀ b, ZMod (2 ^ mU b), ∑ h : ∀ b, Fin (s_ord b) → ZMod (2 ^ mU b),
                                  ‖∏ ω : ∀ b, Fin (s_ord b) → Bool, _‖ :=
                                le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
                            _ ≤ ∑ _x : ∀ b, ZMod (2 ^ mU b), ∑ _h : ∀ b, Fin (s_ord b) → ZMod (2 ^ mU b), (1 : ℝ) := by
                                refine Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => ?_
                                rw [norm_prod]
                                exact le_of_eq (Finset.prod_eq_one fun _ _ => by unfold conjBy; split_ifs <;> simp [norm_phaseVal])
                            _ = (2 : ℝ) ^ (∑ b : Fin U₀.card, mU b * (s_ord b + 1)) := by
                                simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
                                  Fintype.card_pi, Fintype.card_fun, Fintype.card_fin,
                                  ZMod.card, Nat.cast_prod, Nat.cast_pow, Nat.cast_ofNat, Finset.prod_const]
                                change (∏ x : Fin U₀.card, (2 : ℝ) ^ mU x) *
                                    ∏ x : Fin U₀.card, ((2 : ℝ) ^ mU x) ^ s_ord x =
                                  (2 : ℝ) ^ (∑ b : Fin U₀.card, mU b * (s_ord b + 1))
                                rw [← Finset.prod_mul_distrib, ← Finset.prod_pow_eq_pow_sum]
                                refine Finset.prod_congr rfl fun b _ => ?_
                                rw [← pow_mul, ← pow_add]; congr 1; ring
                        have hden_pos : (0 : ℝ) < (2 : ℝ) ^ (∑ b : Fin U₀.card, mU b * (s_ord b + 1)) := by positivity
                        rw [norm_div, norm_pow, Complex.norm_ofNat]
                        exact Real.rpow_le_one (div_nonneg (norm_nonneg _) (le_of_lt hden_pos))
                          ((div_le_one hden_pos).mpr hnorm_sum) (by positivity)
                      exact le_min hbox_le1 (le_trans hbox hbox_le)
                  · intro m hm hodd hlab
                    have hm' : m < 2 ^ n := Finset.mem_range.mp hm
                    have hlab' : label n (eCol ⟨k, by omega⟩) m = z := by
                      simpa [stage, Nat.sub_add_cancel hk1] using hlab
                    dsimp only [E_hi]; rw [dif_pos ⟨hm', hodd⟩, hlab', dif_pos hz]
                    refine Finset.sum_congr rfl fun α hα => ?_
                    have hTval := (hspec.2.1 α (Finset.mem_filter.mp hα).1).1
                    unfold evalProdTerm
                    rw [evalBlockTable_mkBlockTable lo hi U₀ hblk_basic hpart ((T α).phase U₀) (fun x => (hTval.2.1 U₀ x).symm) m]
                    have hprod_other : (∏ q : Fin otherV.card,
                        evalBlockTable (mkBlockTable lo hi (eOther.symm q).val hblk_basic hpart
                          ((T α).phase (eOther.symm q).val)) m) =
                        ∏ V ∈ otherV, phaseVal ((T α).phase V) (bits n m) := by
                      have h1 : ∀ q : Fin otherV.card,
                          evalBlockTable (mkBlockTable lo hi (eOther.symm q).val hblk_basic hpart
                            ((T α).phase (eOther.symm q).val)) m =
                          phaseVal ((T α).phase (eOther.symm q).val) (bits n m) := fun q =>
                        evalBlockTable_mkBlockTable lo hi _ hblk_basic hpart _ (fun x => (hTval.2.1 _ x).symm) m
                      simp_rw [h1]; rw [← Finset.prod_attach otherV]
                      exact Fintype.prod_equiv eOther.symm _ _ (fun _ => rfl)
                    rw [hprod_other, mul_assoc]; congr 1
                    have hU₀_in : U₀ ∈ Finset.univ.powerset.filter (fun V => 1 ≤ V.card ∧ V.card ≤ k) := by
                      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
                      exact ⟨by rw [hU₀_card]; exact hk1, by rw [hU₀_card]⟩
                    dsimp only [otherV]
                    change (∏ V, phaseVal ((T α).phase V) (bits n m)) = _
                    rw [Finset.mul_prod_erase (Finset.univ.powerset.filter (fun V => 1 ≤ V.card ∧ V.card ≤ k))
                      (fun V => phaseVal ((T α).phase V) (bits n m)) hU₀_in]
                    symm; refine Finset.prod_subset (Finset.subset_univ _) fun V _ hVnot => ?_
                    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and] at hVnot
                    by_cases hV0 : V.card = 0
                    · have hph0 := hTval.2.2.2 ∅ (by simp) (bits n m)
                      rw [Finset.card_eq_zero.mp hV0]; unfold phaseVal; rw [hph0]; simp
                    · have hph0 := hTval.2.2.2 V (Or.inr (by omega)) (bits n m)
                      unfold phaseVal; rw [hph0]; simp
                refine ⟨pos_t + 1, E_lo, by omega, ?_, ?_⟩
                · have hsplit_err :
                      (∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U ∧ m % 2 = 1),
                        ((weightDn m : ℝ) : ℂ) * (f_orig m - E_lo m)) / (2 : ℂ) ^ n =
                      (∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U ∧ m % 2 = 1),
                        ((weightDn m : ℝ) : ℂ) * (f_orig m - E_t m)) / (2 : ℂ) ^ n +
                      (∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U ∧ m % 2 = 1),
                        ((weightDn m : ℝ) : ℂ) * E_hi m) / (2 : ℂ) ^ n := by
                    rw [← add_div, ← Finset.sum_add_distrib]
                    congr 1; refine Finset.sum_congr rfl fun m _ => ?_; dsimp only [E_lo]; ring
                  rw [hsplit_err]
                  calc ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
                    _ ≤ (pos_t : ℝ) * (Real.exp (-B) / ((Ttot : ℝ) + 1)) +
                          Real.exp (-B) / ((Ttot : ℝ) + 1) := add_le_add hE_t_err hE_hi_bound
                    _ = ((pos_t + 1 : ℕ) : ℝ) * (Real.exp (-B) / ((Ttot : ℝ) + 1)) := by push_cast; ring
                · intro z hz
                  set terms := Classical.choose (hE_t_rep z hz)
                  set T := Classical.choose (Classical.choose_spec (hE_t_rep z hz))
                  have hspec := Classical.choose_spec (Classical.choose_spec (hE_t_rep z hz))
                  let lowTerms := terms.filter (fun α => ¬ isHigh ((T α).phase U₀))
                  have hexp_α : ∀ α ∈ lowTerms,
                      ∃ (ι_α : Finset ℕ) (c_α : ℕ → ℂ) (A_α : ℕ → Phase n),
                        (∀ β ∈ ι_α, degreeLE (j - 1) (A_α β)) ∧
                        (∀ x, phaseVal ((T α).phase U₀) x = ∑ β ∈ ι_α, c_α β * phaseVal (A_α β) x) ∧
                        (∑ β ∈ ι_α, ‖c_α β‖ ≤ Real.exp ((K_t : ℝ) * B)) := by
                    intro α hα
                    have hα_mem := (Finset.mem_filter.mp hα).1
                    have hα_lo : Lcost j ((T α).phase U₀) ≤ (K_t : ℝ) * B :=
                      not_lt.mp (Finset.mem_filter.mp hα).2
                    obtain ⟨ι_α, c_α, A_α, hdegA, hsumA, hmassA⟩ :=
                      (hmass.1 n j hj2 ((T α).phase U₀) (hspec.2.1 α hα_mem).2.1).2
                    exact ⟨ι_α, c_α, A_α, hdegA, hsumA, hmassA.symm ▸ Real.exp_le_exp.mpr hα_lo⟩
                  let expI (α : ℕ) : Finset ℕ :=
                    if hα : α ∈ lowTerms then Classical.choose (hexp_α α hα) else ∅
                  let expC (α : ℕ) : ℕ → ℂ :=
                    if hα : α ∈ lowTerms then Classical.choose (Classical.choose_spec (hexp_α α hα)) else fun _ => 0
                  let expA (α : ℕ) : ℕ → Phase n :=
                    if hα : α ∈ lowTerms then Classical.choose (Classical.choose_spec (Classical.choose_spec (hexp_α α hα)))
                    else fun _ _ => 0
                  let A_supp (α β : ℕ) : Phase n := fun x => expA α β (keepBlockSet lo hi U₀ x)
                  let newTerms : Finset ℕ :=
                    lowTerms.biUnion (fun α => (expI α).image (fun β => Nat.pair α β))
                  let newT : ℕ → ProdTerm n b := fun p =>
                    let α := (Nat.unpair p).1
                    let β := (Nat.unpair p).2
                    if α ∈ lowTerms then
                      { coeff := (T α).coeff * expC α β * phaseVal (blockComp lo hi ∅ (A_supp α β)) 0
                        phase := fun V =>
                          if V = U₀ then blockComp lo hi U₀ (A_supp α β)
                          else if V ⊂ U₀ ∧ 1 ≤ V.card then (T α).phase V + blockComp lo hi V (A_supp α β)
                          else (T α).phase V }
                    else ⟨0, fun _ => 0⟩
                  refine ⟨newTerms, newT, ?_, ?_, ?_⟩
                  · have hsum_le : ∑ p ∈ newTerms, ‖(newT p).coeff‖ ≤
                        ∑ α ∈ lowTerms, ‖(T α).coeff‖ * Real.exp ((K_t : ℝ) * B) := by
                      calc ∑ p ∈ newTerms, ‖(newT p).coeff‖
                          = ∑ α ∈ lowTerms, ∑ p ∈ (expI α).image (fun β => Nat.pair α β),
                              ‖(newT p).coeff‖ := by
                            refine Finset.sum_biUnion fun α₁ hα₁ α₂ hα₂ hne => ?_
                            rw [Function.onFun, Finset.disjoint_left]
                            intro p hp1 hp2
                            rcases Finset.mem_image.mp hp1 with ⟨β₁, _, rfl⟩
                            rcases Finset.mem_image.mp hp2 with ⟨β₂, _, heq⟩
                            exact hne (by simpa [Nat.unpair_pair] using congr_arg (fun q => (Nat.unpair q).1) heq.symm)
                        _ = ∑ α ∈ lowTerms, ∑ β ∈ expI α, ‖(newT (Nat.pair α β)).coeff‖ := by
                            refine Finset.sum_congr rfl fun α _ => Finset.sum_image fun β₁ _ β₂ _ heq => ?_
                            simpa [Nat.unpair_pair] using congr_arg (fun q => (Nat.unpair q).2) heq
                        _ ≤ ∑ α ∈ lowTerms, ‖(T α).coeff‖ * Real.exp ((K_t : ℝ) * B) := by
                            refine Finset.sum_le_sum fun α hα => ?_
                            have hexpI_eq : expI α = Classical.choose (hexp_α α hα) := dif_pos hα
                            have hexpC_eq : expC α = Classical.choose (Classical.choose_spec (hexp_α α hα)) := dif_pos hα
                            have hsp := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hexp_α α hα)))
                            have hrew : ∑ β ∈ expI α, ‖(newT (Nat.pair α β)).coeff‖ =
                                ‖(T α).coeff‖ * ∑ β ∈ expI α, ‖expC α β‖ := by
                              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun β _ => ?_
                              dsimp only [newT]; rw [Nat.unpair_pair]; dsimp only
                              rw [if_pos hα, norm_mul, norm_mul, norm_phaseVal, mul_one]
                            rw [hrew, hexpI_eq, hexpC_eq]; exact mul_le_mul_of_nonneg_left hsp.2.2 (norm_nonneg _)
                    calc ∑ p ∈ newTerms, ‖(newT p).coeff‖
                        ≤ (∑ α ∈ lowTerms, ‖(T α).coeff‖) * Real.exp ((K_t : ℝ) * B) := by
                          rw [Finset.sum_mul]; exact hsum_le
                      _ ≤ Real.exp ((massBudget Mbox pos_t : ℝ) * B) * Real.exp ((K_t : ℝ) * B) :=
                          mul_le_mul_of_nonneg_right
                            (le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                              (fun _ _ _ => norm_nonneg _)) hspec.1) (le_of_lt (Real.exp_pos _))
                      _ = Real.exp ((massBudget Mbox (pos_t + 1) : ℝ) * B) := by
                          rw [← Real.exp_add]; congr 1
                          have : massBudget Mbox (pos_t + 1) = massBudget Mbox pos_t + K_t := rfl
                          rw [this]; push_cast; ring
                  · intro p hp
                    rcases Finset.mem_biUnion.mp hp with ⟨α, hα, hpα⟩
                    rcases Finset.mem_image.mp hpα with ⟨β, hβ, rfl⟩
                    have hα_mem := (Finset.mem_filter.mp hα).1
                    have hTval := (hspec.2.1 α hα_mem).1
                    have hexpI_eq : expI α = Classical.choose (hexp_α α hα) := dif_pos hα
                    have hexpA_eq : expA α = Classical.choose (Classical.choose_spec (Classical.choose_spec (hexp_α α hα))) := dif_pos hα
                    have hsp := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hexp_α α hα)))
                    have hβ' : β ∈ Classical.choose (hexp_α α hα) := by rwa [← hexpI_eq]
                    have hA_deg : degreeLE (j - 1) (A_supp α β) := by
                      have h1 : degreeLE (j - 1) (fun x => expA α β (keepBlockSet lo hi U₀ x)) := by
                        rw [hexpA_eq]
                        simpa [keepBlockSetLin] using degreeLE_affine (keepBlockSetLin lo hi U₀) 0 (hsp.1 β hβ')
                      exact h1
                    have hA_deg_d : degreeLE d (A_supp α β) := degreeLE_le (by omega) hA_deg
                    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
                    · intro V; dsimp only [newT]; rw [Nat.unpair_pair]; dsimp only; rw [if_pos hα]; dsimp only
                      by_cases hV1 : V = U₀
                      · rw [if_pos hV1]
                        exact blockComp_degreeLE lo hi U₀ hA_deg_d
                      · by_cases hV2 : V ⊂ U₀ ∧ 1 ≤ V.card
                        · rw [if_neg hV1, if_pos hV2]
                          exact degreeLE_add (hTval.1 V) (blockComp_degreeLE lo hi V hA_deg_d)
                        · rw [if_neg hV1, if_neg hV2]; exact hTval.1 V
                    · intro V x; dsimp only [newT]; rw [Nat.unpair_pair]; dsimp only; rw [if_pos hα]; dsimp only
                      have hbc_supp : ∀ (W : Finset (Fin b)),
                          blockComp lo hi W (A_supp α β) (keepBlockSet lo hi W x) = blockComp lo hi W (A_supp α β) x := by
                        intro W; unfold blockComp
                        refine Finset.sum_congr rfl fun W' hW' => ?_
                        have hsub := Finset.mem_powerset.mp hW'
                        have hkk : keepBlockSet lo hi W' (keepBlockSet lo hi W x) = keepBlockSet lo hi W' x := by
                          ext i; simp only [keepBlockSet]
                          by_cases h1 : ∃ r ∈ W', lo r ≤ i.val ∧ i.val < hi r
                          · obtain ⟨r, hr, h1, h2⟩ := h1
                            simp [show ∃ r ∈ W', lo r ≤ i.val ∧ i.val < hi r from ⟨r, hr, h1, h2⟩,
                                  show ∃ r ∈ W, lo r ≤ i.val ∧ i.val < hi r from ⟨r, hsub hr, h1, h2⟩]
                          · simp [h1]
                        simp [hkk]
                      by_cases hV1 : V = U₀
                      · rw [if_pos hV1, hV1]; exact (hbc_supp U₀).symm
                      · by_cases hV2 : V ⊂ U₀ ∧ 1 ≤ V.card
                        · rw [if_neg hV1, if_pos hV2]
                          simp only [Pi.add_apply]
                          rw [← hTval.2.1 V x, hbc_supp V]
                        · rw [if_neg hV1, if_neg hV2]; exact hTval.2.1 V x
                    · intro V r hrV x hx0; dsimp only [newT]; rw [Nat.unpair_pair]; dsimp only; rw [if_pos hα]; dsimp only
                      by_cases hV1 : V = U₀
                      · subst hV1; rw [if_pos rfl]
                        exact blockComp_vanish_zero_block lo hi V (A_supp α β) x r hrV hx0
                      · by_cases hV2 : V ⊂ U₀ ∧ 1 ≤ V.card
                        · rw [if_neg hV1, if_pos hV2]
                          simp only [Pi.add_apply]
                          rw [hTval.2.2.1 V r hrV x hx0,
                            blockComp_vanish_zero_block lo hi V (A_supp α β) x r hrV hx0, add_zero]
                        · rw [if_neg hV1, if_neg hV2]; exact hTval.2.2.1 V r hrV x hx0
                    · intro V hV; dsimp only [newT]; rw [Nat.unpair_pair]; dsimp only; rw [if_pos hα]; dsimp only
                      have hne : V ≠ U₀ := by
                        intro heq
                        rcases hV with h0 | hgt
                        · rw [h0] at heq; rw [← heq] at hU₀_card; simp at hU₀_card; omega
                        · rw [heq, hU₀_card] at hgt; omega
                      have hnotss : ¬ (V ⊂ U₀ ∧ 1 ≤ V.card) := by
                        rintro ⟨hss, h1⟩; rcases hV with h0 | hgt
                        · rw [h0] at h1; simp at h1
                        · have := Finset.card_lt_card hss; omega
                      rw [if_neg hne, if_neg hnotss]; exact hTval.2.2.2 V hV
                    · dsimp only [newT]; rw [Nat.unpair_pair]; dsimp only; rw [if_pos hα]; dsimp only; rw [if_pos rfl]
                      have hdt : d - (t + 1) = j - 1 := by dsimp only [j]; omega
                      rw [hdt]
                      exact blockComp_degreeLE lo hi U₀ hA_deg
                    · intro U hU
                      have hUne : U ≠ U₀ := fun heq => hU₀_not (heq ▸ hU)
                      have hUcard : U.card = k := (Finset.mem_filter.mp (hmem_intK U (List.mem_cons_of_mem _ hU))).2.1
                      have hUnotss : ¬ (U ⊂ U₀ ∧ 1 ≤ U.card) := by
                        rintro ⟨hss, _⟩; have := Finset.card_lt_card hss; omega
                      have hphase_eq : (newT (Nat.pair α β)).phase U = (T α).phase U := by
                        dsimp only [newT]; rw [Nat.unpair_pair]; dsimp only
                        rw [if_pos hα]; dsimp only; rw [if_neg hUne, if_neg hUnotss]
                      rw [hphase_eq]; exact (hspec.2.1 α hα_mem).2.2 U hU
                  · intro m hm hodd hlab
                    have hm' : m < 2 ^ n := Finset.mem_range.mp hm
                    have hEt := hspec.2.2 m hm hodd hlab
                    have hEhi : E_hi m = ∑ α ∈ terms.filter (fun α => isHigh ((T α).phase U₀)),
                        evalProdTerm (T α) (bits n m) := by
                      dsimp only [E_hi]; rw [dif_pos ⟨hm', hodd⟩, hlab, dif_pos hz]
                    have hElo_eq : E_lo m = ∑ α ∈ lowTerms, evalProdTerm (T α) (bits n m) := by
                      dsimp only [E_lo]; rw [hEt, hEhi, sub_eq_iff_eq_add]
                      exact (Finset.sum_filter_add_sum_filter_not terms (fun α => isHigh ((T α).phase U₀)) _).symm.trans
                        (add_comm _ _)
                    rw [hElo_eq]
                    have hbiU : ∑ p ∈ newTerms, evalProdTerm (newT p) (bits n m) =
                        ∑ α ∈ lowTerms, ∑ β ∈ expI α, evalProdTerm (newT (Nat.pair α β)) (bits n m) := by
                      rw [Finset.sum_biUnion]
                      · refine Finset.sum_congr rfl fun α _ => Finset.sum_image fun β₁ _ β₂ _ heq => ?_
                        simpa [Nat.unpair_pair] using congr_arg (fun q => (Nat.unpair q).2) heq
                      · intro α₁ _ α₂ _ hne
                        rw [Function.onFun, Finset.disjoint_left]; intro p hp1 hp2
                        rcases Finset.mem_image.mp hp1 with ⟨β₁, _, rfl⟩
                        rcases Finset.mem_image.mp hp2 with ⟨β₂, _, heq⟩
                        exact hne (by simpa [Nat.unpair_pair] using congr_arg (fun q => (Nat.unpair q).1) heq.symm)
                    rw [hbiU]; refine Finset.sum_congr rfl fun α hα => ?_
                    have hexpI_eq : expI α = Classical.choose (hexp_α α hα) := dif_pos hα
                    have hexpC_eq : expC α = Classical.choose (Classical.choose_spec (hexp_α α hα)) := dif_pos hα
                    have hexpA_eq : expA α = Classical.choose (Classical.choose_spec (Classical.choose_spec (hexp_α α hα))) := dif_pos hα
                    have hsp := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hexp_α α hα)))
                    have hTval := (hspec.2.1 α (Finset.mem_filter.mp hα).1).1
                    have hfactor : ∀ β ∈ expI α,
                        evalProdTerm (newT (Nat.pair α β)) (bits n m) =
                        (T α).coeff * expC α β * phaseVal (expA α β) (keepBlockSet lo hi U₀ (bits n m)) *
                          ∏ V ∈ Finset.univ.erase U₀, phaseVal ((T α).phase V) (bits n m) := by
                      intro β _
                      unfold evalProdTerm; dsimp only [newT]; rw [Nat.unpair_pair]; dsimp only
                      rw [if_pos hα]; dsimp only; rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ U₀), if_pos rfl]
                      let subU := (Finset.univ.erase U₀).filter (fun V => V ⊂ U₀ ∧ 1 ≤ V.card)
                      let restU := (Finset.univ.erase U₀).filter (fun V => ¬ (V ⊂ U₀ ∧ 1 ≤ V.card))
                      have hprod_split :
                          (∏ V ∈ Finset.univ.erase U₀,
                            phaseVal (if V = U₀ then blockComp lo hi U₀ (A_supp α β)
                              else if V ⊂ U₀ ∧ 1 ≤ V.card then (T α).phase V + blockComp lo hi V (A_supp α β)
                              else (T α).phase V) (bits n m)) =
                          (∏ V ∈ subU, phaseVal (blockComp lo hi V (A_supp α β)) (bits n m)) *
                          (∏ V ∈ Finset.univ.erase U₀, phaseVal ((T α).phase V) (bits n m)) := by
                        rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ.erase U₀) (fun V => V ⊂ U₀ ∧ 1 ≤ V.card)]
                        have hsub_eq : (∏ V ∈ subU,
                            phaseVal (if V = U₀ then blockComp lo hi U₀ (A_supp α β)
                              else if V ⊂ U₀ ∧ 1 ≤ V.card then (T α).phase V + blockComp lo hi V (A_supp α β)
                              else (T α).phase V) (bits n m)) =
                            (∏ V ∈ subU, phaseVal (blockComp lo hi V (A_supp α β)) (bits n m)) *
                            (∏ V ∈ subU, phaseVal ((T α).phase V) (bits n m)) := by
                          rw [← Finset.prod_mul_distrib]
                          refine Finset.prod_congr rfl fun V hV => ?_
                          have hVne : V ≠ U₀ := (Finset.mem_erase.mp (Finset.mem_filter.mp hV).1).1
                          rw [if_neg hVne, if_pos (Finset.mem_filter.mp hV).2]
                          unfold phaseVal; simp only [Pi.add_apply, AddCircle.toCircle_add, Circle.coe_mul, mul_comm]
                        have hrest_eq : (∏ V ∈ restU,
                            phaseVal (if V = U₀ then blockComp lo hi U₀ (A_supp α β)
                              else if V ⊂ U₀ ∧ 1 ≤ V.card then (T α).phase V + blockComp lo hi V (A_supp α β)
                              else (T α).phase V) (bits n m)) =
                            (∏ V ∈ restU, phaseVal ((T α).phase V) (bits n m)) := by
                          refine Finset.prod_congr rfl fun V hV => ?_
                          rw [if_neg (Finset.mem_erase.mp (Finset.mem_filter.mp hV).1).1,
                              if_neg (Finset.mem_filter.mp hV).2]
                        rw [hsub_eq, hrest_eq, mul_assoc]; congr 1
                        exact Finset.prod_filter_mul_prod_filter_not _ _ _
                      rw [hprod_split]
                      have hbc_all : phaseVal (blockComp lo hi ∅ (A_supp α β)) 0 *
                          (phaseVal (blockComp lo hi U₀ (A_supp α β)) (bits n m) *
                            ∏ V ∈ subU, phaseVal (blockComp lo hi V (A_supp α β)) (bits n m)) =
                          phaseVal (A_supp α β) (bits n m) := by
                        have hsumA := blockComp_sum lo hi hpart (A_supp α β) (bits n m)
                        have hkk0 : ∀ w : Word n, keepBlockSet lo hi ∅ w = 0 := fun w => by ext i; unfold keepBlockSet; simp
                        have h0_eq : blockComp lo hi ∅ (A_supp α β) 0 = blockComp lo hi ∅ (A_supp α β) (bits n m) := by
                          unfold blockComp; simp [hkk0]
                        have h0_eq' : phaseVal (blockComp lo hi ∅ (A_supp α β)) 0 =
                            phaseVal (blockComp lo hi ∅ (A_supp α β)) (bits n m) :=
                          congrArg (fun a => (AddCircle.toCircle a : ℂ)) h0_eq
                        rw [h0_eq']
                        have hprod_phase : ∀ (F : Finset (Finset (Fin b))) (f : Finset (Fin b) → Phase n),
                            ∏ V ∈ F, phaseVal (f V) (bits n m) = phaseVal (∑ V ∈ F, f V) (bits n m) := by
                          intro F f
                          induction F using Finset.induction_on with
                          | empty => simp [phaseVal]
                          | insert a F ha ih =>
                            rw [Finset.prod_insert ha, Finset.sum_insert ha, ih]
                            unfold phaseVal; simp only [Pi.add_apply, AddCircle.toCircle_add, Circle.coe_mul]
                        have hvan_outside : ∀ V : Finset (Fin b), ¬ (V ⊆ U₀) →
                            blockComp lo hi V (A_supp α β) (bits n m) = 0 := by
                          intro V hVnot
                          obtain ⟨r, hrV, hrU⟩ := Finset.not_subset.mp hVnot
                          let F0 := V.powerset.filter (fun W => r ∉ W)
                          let F1 := V.powerset.filter (fun W => r ∈ W)
                          have hunion : V.powerset = F0 ∪ F1 := by
                            ext W; simp only [F0, F1, Finset.mem_union, Finset.mem_filter]
                            constructor
                            · intro h; by_cases hrW : r ∈ W; exact Or.inr ⟨h, hrW⟩; exact Or.inl ⟨h, hrW⟩
                            · rintro (h | h) <;> exact h.1
                          have hdisj : Disjoint F0 F1 := by
                            rw [Finset.disjoint_left]; intro W h0 h1
                            exact (Finset.mem_filter.mp h0).2 (Finset.mem_filter.mp h1).2
                          unfold blockComp; rw [hunion, Finset.sum_union hdisj]
                          have hbij : ∑ W ∈ F1, ((-1 : ℤ) ^ (V.card - W.card)) • (A_supp α β) (keepBlockSet lo hi W (bits n m)) =
                              ∑ W ∈ F0, ((-1 : ℤ) ^ (V.card - (insert r W).card)) • (A_supp α β) (keepBlockSet lo hi (insert r W) (bits n m)) := by
                            refine Finset.sum_bij (fun W _ => W.erase r) ?_ ?_ ?_ ?_
                            · intro W hW; simp only [F0, F1, Finset.mem_filter, Finset.mem_powerset] at hW ⊢
                              exact ⟨Finset.Subset.trans (Finset.erase_subset _ _) hW.1, Finset.notMem_erase _ _⟩
                            · intro W₁ hW₁ W₂ hW₂ heq
                              rw [← Finset.insert_erase (Finset.mem_filter.mp hW₁).2,
                                  ← Finset.insert_erase (Finset.mem_filter.mp hW₂).2, heq]
                            · intro W hW; simp only [F0, F1, Finset.mem_filter, Finset.mem_powerset] at hW ⊢
                              exact ⟨insert r W, ⟨Finset.insert_subset hrV hW.1, Finset.mem_insert_self _ _⟩,
                                Finset.erase_insert hW.2⟩
                            · intro W hW; rw [Finset.insert_erase (Finset.mem_filter.mp hW).2]
                          rw [hbij, ← Finset.sum_add_distrib]
                          refine Finset.sum_eq_zero fun W hW => ?_
                          have hrW := (Finset.mem_filter.mp hW).2
                          have hWV := Finset.mem_powerset.mp (Finset.mem_filter.mp hW).1
                          have hA_eq : A_supp α β (keepBlockSet lo hi (insert r W) (bits n m)) =
                              A_supp α β (keepBlockSet lo hi W (bits n m)) := by
                            dsimp only [A_supp]; congr 1; ext i; unfold keepBlockSet
                            by_cases hU : ∃ r' ∈ U₀, lo r' ≤ i.val ∧ i.val < hi r'
                            · rw [if_pos hU, if_pos hU]
                              obtain ⟨r', hr'U, hlo', hhi'⟩ := hU
                              have hr'ne : r' ≠ r := fun heq => hrU (heq ▸ hr'U)
                              have hiff : (∃ j ∈ insert r W, lo j ≤ i.val ∧ i.val < hi j) ↔
                                  (∃ j ∈ W, lo j ≤ i.val ∧ i.val < hi j) := by
                                constructor
                                · rintro ⟨j, hj, hlo, hhi⟩
                                  have hjeq : j = r' := (hpart i).unique ⟨hlo, hhi⟩ ⟨hlo', hhi'⟩
                                  rcases Finset.mem_insert.mp hj with rfl | hjW
                                  · exact absurd hjeq.symm hr'ne
                                  · exact ⟨j, hjW, hlo, hhi⟩
                                · rintro ⟨j, hjW, hlo, hhi⟩; exact ⟨j, Finset.mem_insert_of_mem hjW, hlo, hhi⟩
                              by_cases hW' : ∃ j ∈ W, lo j ≤ i.val ∧ i.val < hi j
                              · rw [if_pos (hiff.mpr hW'), if_pos hW']
                              · rw [if_neg (mt hiff.mp hW'), if_neg hW']
                            · rw [if_neg hU, if_neg hU]
                          rw [hA_eq, Finset.card_insert_eq_ite, if_neg hrW]
                          have hlt : W.card < V.card := Finset.card_lt_card
                            (Finset.ssubset_iff_subset_ne.mpr ⟨hWV, fun heq => hrW (heq ▸ hrV)⟩)
                          have hpow : (-1 : ℤ) ^ (V.card - W.card) = -((-1 : ℤ) ^ (V.card - (W.card + 1))) := by
                            rw [show V.card - W.card = (V.card - (W.card + 1)) + 1 by omega, pow_succ]; ring
                          rw [hpow, neg_zsmul, neg_add_cancel]
                        rw [hprod_phase]; unfold phaseVal
                        rw [← Circle.coe_mul, ← AddCircle.toCircle_add, ← Circle.coe_mul, ← AddCircle.toCircle_add]
                        congr 1; congr 1
                        conv_rhs => rw [← hsumA]
                        rw [← Finset.sum_subset (s₁ := insert ∅ (insert U₀ subU)) (Finset.subset_univ _)]
                        · have h0_not : (∅ : Finset (Fin b)) ∉ insert U₀ subU := by
                            simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_erase, subU]
                            rintro (h | h)
                            · have := congr_arg Finset.card h; simp [hU₀_card] at this; omega
                            · simp at h
                          rw [Finset.sum_insert h0_not, Finset.sum_insert (by simp [subU]), Finset.sum_apply]
                        · intro V _ hVnot; apply hvan_outside V; intro hVU; apply hVnot
                          by_cases hV0 : V = ∅
                          · simp [hV0]
                          · by_cases hVU' : V = U₀
                            · simp [hVU']
                            · refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ?_)
                              simp only [subU, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
                              exact ⟨hVU', Finset.ssubset_iff_subset_ne.mpr ⟨hVU, hVU'⟩,
                                Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hV0)⟩
                      calc ((T α).coeff * expC α β * phaseVal (blockComp lo hi ∅ (A_supp α β)) 0) *
                            (phaseVal (blockComp lo hi U₀ (A_supp α β)) (bits n m) *
                              ((∏ V ∈ subU, phaseVal (blockComp lo hi V (A_supp α β)) (bits n m)) *
                               ∏ V ∈ Finset.univ.erase U₀, phaseVal ((T α).phase V) (bits n m)))
                          = (T α).coeff * expC α β *
                              (phaseVal (blockComp lo hi ∅ (A_supp α β)) 0 *
                                (phaseVal (blockComp lo hi U₀ (A_supp α β)) (bits n m) *
                                  ∏ V ∈ subU, phaseVal (blockComp lo hi V (A_supp α β)) (bits n m))) *
                              ∏ V ∈ Finset.univ.erase U₀, phaseVal ((T α).phase V) (bits n m) := by ring
                        _ = (T α).coeff * expC α β * phaseVal (expA α β) (keepBlockSet lo hi U₀ (bits n m)) *
                              ∏ V ∈ Finset.univ.erase U₀, phaseVal ((T α).phase V) (bits n m) := by
                            rw [hbc_all]; rfl
                    rw [Finset.sum_congr rfl hfactor]
                    unfold evalProdTerm; rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ U₀)]
                    have hsum_A' : phaseVal ((T α).phase U₀) (bits n m) =
                        ∑ β ∈ expI α, expC α β * phaseVal (expA α β) (keepBlockSet lo hi U₀ (bits n m)) := by
                      unfold phaseVal; rw [hTval.2.1 U₀]
                      rw [hexpI_eq, hexpC_eq, hexpA_eq]; exact hsp.2.1 (keepBlockSet lo hi U₀ (bits n m))
                    rw [hsum_A', Finset.sum_mul, Finset.mul_sum]
                    refine Finset.sum_congr rfl fun β _ => by ring
          obtain ⟨pos_1, E_1, hpos_1_le, hE_1_err, hE_1_rep⟩ := hdeg_desc (d - 1) le_rfl
          have hd_sub : d - (d - 1) = 1 := by omega
          by_cases hk2 : 2 ≤ k
          · refine ⟨pos_1, E_1, by simp only [List.length_cons, Nat.add_mul, one_mul]; omega, hE_1_err, ?_⟩
            intro z hz
            obtain ⟨terms, T, hm_le, hval, hev⟩ := hE_1_rep z hz
            refine ⟨terms, T, hm_le, fun α hα => ⟨(hval α hα).1, fun U hU => ?_⟩, hev⟩
            rcases List.mem_cons.mp hU with hUU | hUrest
            · subst U
              refine ⟨fun _ => ?_, fun hk1' => absurd hk1' (by omega)⟩
              have hdeg1 : degreeLE 1 ((T α).phase U₀) := hd_sub ▸ (hval α hα).2.1
              have hbc : blockComp lo hi U₀ ((T α).phase U₀) = 0 := funext fun w => blockComp_vanish_of_gt_deg lo hi hpart U₀ ((T α).phase U₀) hdeg1 (by omega) w
              have heq_bc : blockComp lo hi U₀ ((T α).phase U₀) = (T α).phase U₀ := by
                ext x; unfold blockComp; rw [Finset.sum_eq_single U₀]
                · simp [(hval α hα).1.2.1 U₀ x]
                · intro W hW hWne
                  obtain ⟨r, hrU, hrW⟩ := Finset.exists_of_ssubset
                    (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.mem_powerset.mp hW, hWne⟩)
                  have hzero : (T α).phase U₀ (keepBlockSet lo hi W x) = 0 := by
                    apply (hval α hα).1.2.2.1 U₀ r hrU
                    intro i hlo hhi; unfold keepBlockSet; rw [if_neg]
                    rintro ⟨r', hr'W, hlo', hhi'⟩
                    exact hrW ((hpart i).unique ⟨hlo', hhi'⟩ ⟨hlo, hhi⟩ ▸ hr'W)
                  simp [hzero]
                · intro h; exact absurd (Finset.mem_powerset_self U₀) h
              rw [← heq_bc]; exact hbc
            · exact (hval α hα).2.2 U hUrest
          · have hk_eq1 : k = 1 := by omega
            have hpos_1_lt : pos_1 < Ttot := by omega
            let K_w := threshMult Mbox pos_1
            let walshMaskOf (P : Phase n) : Word n :=
              if h : degreeLE 1 P then
                fun i => if ∃ r ∈ U₀, lo r ≤ i.val ∧ i.val < hi r then
                  (Classical.choose (degreeLE_one_eq_const_mul_walsh P h)) i
                else 0
              else 0
            let walshWtOf (P : Phase n) : ℕ :=
              (Finset.univ.filter (fun i : Fin n => walshMaskOf P i ≠ 0)).card
            let isHighW (P : Phase n) : Prop := (K_w : ℝ) * B < (walshWtOf P : ℝ)
            let E_hi : ℕ → ℂ := fun m =>
              if hm : m < 2 ^ n ∧ m % 2 = 1 then
                let z := label n (eCol ⟨k, by omega⟩) m
                if hz : z ∈ cells n (eCol ⟨k, by omega⟩) then
                  let terms := Classical.choose (hE_1_rep z hz)
                  let T := Classical.choose (Classical.choose_spec (hE_1_rep z hz))
                  ∑ α ∈ terms.filter (fun α => isHighW ((T α).phase U₀)),
                    evalProdTerm (T α) (bits n m)
                else 0
              else 0
            let E_lo : ℕ → ℂ := fun m => E_1 m - E_hi m
            have hE_hi_norm : ∀ m ∈ range (2 ^ n), m % 2 = 1 →
                ‖E_hi m‖ ≤ Real.exp ((massBudget Mbox pos_1 : ℝ) * B) := by
              intro m hm hodd
              have hm' : m < 2 ^ n := Finset.mem_range.mp hm
              set z := label n (eCol ⟨k, by omega⟩) m
              have hz : z ∈ cells n (eCol ⟨k, by omega⟩) :=
                Finset.mem_image_of_mem _ hm
              dsimp only [E_hi]; rw [dif_pos ⟨hm', hodd⟩, dif_pos hz]
              set terms := Classical.choose (hE_1_rep z hz)
              set T := Classical.choose (Classical.choose_spec (hE_1_rep z hz))
              have hspec := Classical.choose_spec (Classical.choose_spec (hE_1_rep z hz))
              calc ‖∑ α ∈ terms.filter (fun α => isHighW ((T α).phase U₀)), evalProdTerm (T α) (bits n m)‖
                  ≤ ∑ α ∈ terms.filter (fun α => isHighW ((T α).phase U₀)), ‖(T α).coeff‖ := by
                    refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun α _ => ?_)
                    unfold evalProdTerm; rw [norm_mul, norm_prod]; simp [norm_phaseVal]
                _ ≤ Real.exp ((massBudget Mbox pos_1 : ℝ) * B) :=
                    le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                      (fun _ _ _ => norm_nonneg _)) hspec.1
            have hE_hi_bound :
                ‖(∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U ∧ m % 2 = 1),
                    ((weightDn m : ℝ) : ℂ) * E_hi m) / (2 : ℂ) ^ n‖ ≤
                  Real.exp (-B) / ((Ttot : ℝ) + 1) := by
              apply hodd_from_samp stage pos_1 hpos_1_lt E_hi hE_hi_norm
              intro z hz_z
              have hk_stage' : (⟨k, by omega⟩ : Fin (d + 1)) = ⟨stage.val + 1, by dsimp only [stage]; omega⟩ :=
                Fin.ext (by dsimp only [stage]; omega)
              have hz : z ∈ cells n (eCol ⟨k, by omega⟩) := by simpa [hk_stage'] using hz_z
              set terms := Classical.choose (hE_1_rep z hz)
              set T := Classical.choose (Classical.choose_spec (hE_1_rep z hz))
              have hspec := Classical.choose_spec (Classical.choose_spec (hE_1_rep z hz))
              let otherV : Finset (Finset (Fin b)) :=
                (Finset.univ.powerset.filter (fun V => 1 ≤ V.card ∧ V.card ≤ k)).erase U₀
              let eOther := otherV.equivFin
              refine ⟨terms.filter (fun α => isHighW ((T α).phase U₀)),
                fun α => (T α).coeff,
                fun α => mkBlockTable lo hi U₀ hblk_basic hpart ((T α).phase U₀),
                fun _ => otherV.card,
                fun α q => mkBlockTable lo hi (eOther.symm q).val hblk_basic hpart ((T α).phase (eOther.symm q).val),
                le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                  (fun _ _ _ => norm_nonneg _)) hspec.1, ?_, ?_⟩
              · intro α hα
                have hα_mem := (Finset.mem_filter.mp hα).1
                have hα_hi : isHighW ((T α).phase U₀) := (Finset.mem_filter.mp hα).2
                have hTval := (hspec.2.1 α hα_mem).1
                have hTdeg1 : degreeLE 1 ((T α).phase U₀) := hd_sub ▸ (hspec.2.1 α hα_mem).2.1
                refine ⟨by show 1 ≤ U₀.card; omega,
                  blockTableValid_mkBlockTable lo hi U₀ hblk_basic hpart ((T α).phase U₀)
                    (by rw [hU₀_card]; exact le_trans (by omega) (le_max_left d 2)), ?_, ?_, ?_, ?_⟩
                · have hcard : 1 + otherV.card ≤ 2 ^ b := by
                    have hsub : insert U₀ otherV ⊆ (Finset.univ : Finset (Fin b)).powerset :=
                      Finset.subset_iff.mpr fun _ _ => Finset.mem_powerset.mpr (Finset.subset_univ _)
                    have := Finset.card_le_card hsub
                    have hne : U₀ ∉ otherV := by simp [otherV]
                    rw [Finset.card_insert_eq_ite, if_neg hne,
                      Finset.card_powerset, Finset.card_fin] at this
                    omega
                  have h2b : 2 ^ b ≤ samplerS W_samp A_gap d / 2 := by
                    unfold samplerS; rw [pow_succ, Nat.mul_div_cancel _ (by norm_num)]
                    exact Nat.pow_le_pow_right (by norm_num) hb_le
                  exact le_trans hcard h2b
                · intro r; set eU := U₀.orderIsoOfFin rfl
                  exact hkappa_of_interior stage (eU r).val (hU₀_iblk (eU r).val (eU r).property)
                · intro q; set Vq := (eOther.symm q).val
                  have hVq_mem := (eOther.symm q).property
                  have hVq_le_d : Vq.card ≤ d :=
                    le_trans (Finset.mem_filter.mp (Finset.mem_erase.mp hVq_mem).2).2.2 (Nat.sub_le d s)
                  refine ⟨blockTableValid_mkBlockTable lo hi Vq hblk_basic hpart ((T α).phase Vq)
                    (le_trans hVq_le_d (le_max_left d 2)), ?_⟩
                  have hVq_ne : Vq ≠ U₀ := (Finset.mem_erase.mp hVq_mem).1
                  have hVq_card : Vq.card ≤ k := (Finset.mem_filter.mp (Finset.mem_erase.mp hVq_mem).2).2.2
                  have hnot_sub : ¬ (U₀ ⊆ Vq) := fun hsub =>
                    hVq_ne (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
                  obtain ⟨r_blk, hrU, hrVq⟩ := Finset.not_subset.mp hnot_sub
                  set eU := U₀.orderIsoOfFin rfl
                  refine ⟨eU.symm ⟨r_blk, hrU⟩, fun r' heq => ?_⟩
                  dsimp only [mkBlockTable] at heq
                  have h1 : (eU (eU.symm ⟨r_blk, hrU⟩)).val = r_blk := by simp [eU]
                  rw [h1] at heq; exact hrVq (heq ▸ (Vq.orderIsoOfFin rfl r').property)
                · intro s_ord hs_ord
                  set eU := U₀.orderIsoOfFin rfl
                  set idxU := fun r : Fin U₀.card => (eU r).val
                  have hidxU_inj : Function.Injective idxU := fun r₁ r₂ h => eU.injective (Subtype.ext h)
                  set mU := fun r : Fin U₀.card => hi (idxU r) - lo (idxU r)
                  have hcard1 : U₀.card = 1 := by omega
                  let r0 : Fin U₀.card := ⟨0, by omega⟩
                  let j_blk : Fin b := idxU r0
                  have hj_mem : j_blk ∈ U₀ := (eU r0).property
                  have hU₀_eq_sing : U₀ = {j_blk} :=
                    Finset.eq_singleton_iff_unique_mem.mpr ⟨hj_mem, fun r hr => by
                      have h1 : (eU.symm ⟨r, hr⟩).val = 0 := by omega
                      have h2 : eU.symm ⟨r, hr⟩ = r0 := Fin.ext h1
                      simpa [j_blk, idxU, h2] using congr_arg (fun q : U₀ => q.val) (eU.apply_symm_apply ⟨r, hr⟩).symm⟩
                  set c := phaseVal ((T α).phase U₀) 0
                  have hc_norm : ‖c‖ = 1 := norm_phaseVal _ _
                  have hcw := Classical.choose_spec (degreeLE_one_eq_const_mul_walsh ((T α).phase U₀) hTdeg1)
                  set w := walshMaskOf ((T α).phase U₀)
                  have hw_eval : ∀ x, phaseVal ((T α).phase U₀) x = c * walshChar w x := by
                    intro x
                    have hpx : phaseVal ((T α).phase U₀) x = phaseVal ((T α).phase U₀) (keepBlockSet lo hi U₀ x) := by
                      unfold phaseVal; exact congrArg (fun a => (AddCircle.toCircle a : ℂ)) (hTval.2.1 U₀ x)
                    rw [hpx, hcw]; congr 1; unfold walshChar; congr 1; unfold dotF2; congr 1
                    refine Finset.sum_congr rfl fun i _ => ?_
                    dsimp only [w, walshMaskOf]; rw [dif_pos hTdeg1]; unfold keepBlockSet
                    by_cases hmem : ∃ r ∈ U₀, lo r ≤ i.val ∧ i.val < hi r
                    · rw [if_pos hmem, if_pos hmem]; try rfl
                    · rw [if_neg hmem, if_neg hmem, mul_zero, zero_mul]
                  set m0 := mU r0
                  have ht_lt_diff : ∀ t : Fin m0, t.val < hi j_blk - lo j_blk := fun t => t.isLt
                  let w_blk : Word m0 := fun t =>
                    w ⟨lo j_blk + t.val, by have := (hblk_basic j_blk).2; have ht := ht_lt_diff t; omega⟩
                  have hw_cnt : (Finset.univ.filter (fun t : Fin m0 => w_blk t ≠ 0)).card = walshWtOf ((T α).phase U₀) := by
                    refine Finset.card_bij (fun t _ => ⟨lo j_blk + t.val, by
                        have := (hblk_basic j_blk).2; have ht := ht_lt_diff t; omega⟩) ?_ ?_ ?_
                    · intro t ht; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢; exact ht
                    · intro t₁ _ t₂ _ heq; apply Fin.ext; have := congr_arg Fin.val heq; dsimp only at this; omega
                    · intro i hi_mem
                      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi_mem
                      have hrange : lo j_blk ≤ i.val ∧ i.val < hi j_blk := by
                        by_contra hnot
                        have h0 : w i = 0 := by
                          dsimp only [w, walshMaskOf]; rw [dif_pos hTdeg1, if_neg]
                          rintro ⟨r, hr, h1, h2⟩; rw [hU₀_eq_sing, Finset.mem_singleton] at hr; subst hr; exact hnot ⟨h1, h2⟩
                        exact hi_mem h0
                      refine ⟨⟨i.val - lo j_blk, show i.val - lo j_blk < m0 from by
                          change i.val - lo j_blk < hi j_blk - lo j_blk; omega⟩, ?_, Fin.ext (by dsimp only; omega)⟩
                      simp only [Finset.mem_filter, Finset.mem_univ, true_and, w_blk]
                      convert hi_mem using 2; apply Fin.ext; dsimp only; omega
                  set s0 := s_ord r0
                  have hs0_ge2 : 2 ≤ s0 := (hs_ord r0).1
                  have hs0_le : s0 ≤ samplerS W_samp A_gap d + 2 * max d 2 := (hs_ord r0).2
                  have hm0_pos : 1 ≤ m0 := by
                    have hle : (Finset.univ.filter (fun t : Fin m0 => w_blk t ≠ 0)).card ≤ m0 := by
                      simpa using Finset.card_le_univ (Finset.univ.filter (fun t : Fin m0 => w_blk t ≠ 0))
                    have hkw_nonneg : (0 : ℝ) ≤ (K_w : ℝ) * B := by positivity
                    have hwt_pos : 0 < (walshWtOf ((T α).phase U₀) : ℝ) := lt_of_le_of_lt hkw_nonneg hα_hi
                    have hwt_nat : 1 ≤ walshWtOf ((T α).phase U₀) := by
                      by_contra h0; push_neg at h0
                      have : walshWtOf ((T α).phase U₀) = 0 := by omega
                      rw [this] at hwt_pos; norm_num at hwt_pos
                    omega
                  have hwalsh := D40cWalsh.lem_walsh_effective (s := s0) (n := m0) hs0_ge2 hm0_pos w_blk
                  dsimp only at hwalsh
                  have hbox_eq_cg :
                      cartesianBoxNorm mU s_ord (mkBlockTable lo hi U₀ hblk_basic hpart ((T α).phase U₀)).val =
                      cyclicGowersNorm m0 s0 (fun x => walshChar w_blk (bits m0 x.val)) := by
                    have hcb := cartesianBoxNorm_card_one_eq_cyclicGowersNorm hcard1 mU
                      s_ord (mkBlockTable lo hi U₀ hblk_basic hpart ((T α).phase U₀)).val
                    rw [hcb]
                    change cyclicGowersNorm m0 s0 (fun x : ZMod (2 ^ m0) =>
                        (mkBlockTable lo hi U₀ hblk_basic hpart ((T α).phase U₀)).val
                          (fun b => cast (congrArg (fun b => ZMod (2 ^ (mU b)))
                            (Fin.ext (by omega) : r0 = b)) x)) =
                      cyclicGowersNorm m0 s0 (fun x => walshChar w_blk (bits m0 x.val))
                    have hfn_eq : (fun x : ZMod (2 ^ m0) =>
                        (mkBlockTable lo hi U₀ hblk_basic hpart ((T α).phase U₀)).val
                          (fun b => cast (congrArg (fun b => ZMod (2 ^ (mU b)))
                            (Fin.ext (by omega) : r0 = b)) x)) =
                        (fun x : ZMod (2 ^ m0) => c * walshChar w_blk (bits m0 x.val)) := by
                      ext x; unfold mkBlockTable; dsimp only; rw [hw_eval]; congr 1
                      unfold walshChar dotF2
                      have hsum_eq : ∑ i : Fin n, w i *
                          embedBlockTupleLin lo hi idxU hidxU_inj hblk_basic hpart
                            (concatCyclic mU (fun b => cast (congrArg (fun b => ZMod (2 ^ (mU b)))
                              (Fin.ext (by omega) : r0 = b)) x)) i =
                          ∑ t : Fin m0, w_blk t * bits m0 x.val t := by
                        rw [← Finset.sum_subset (s₁ := Finset.univ.filter (fun i : Fin n => lo j_blk ≤ i.val ∧ i.val < hi j_blk))
                          (Finset.subset_univ _)]
                        · symm
                          refine Finset.sum_bij (fun t _ => ⟨lo j_blk + t.val, by
                              have := (hblk_basic j_blk).2; have ht := ht_lt_diff t; omega⟩) ?_ ?_ ?_ ?_
                          · intro t _; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; have ht := ht_lt_diff t; omega
                          · intro t₁ _ t₂ _ heq; apply Fin.ext; have := congr_arg Fin.val heq; dsimp only at this; omega
                          · intro i hi_mem
                            have hrg := (Finset.mem_filter.mp hi_mem).2
                            exact ⟨⟨i.val - lo j_blk, show i.val - lo j_blk < m0 from by
                                change i.val - lo j_blk < hi j_blk - lo j_blk; omega⟩, Finset.mem_univ _, Fin.ext (by dsimp only; have := hrg.1; omega)⟩
                          · intro t _; congr 1
                            unfold embedBlockTupleLin concatCyclic bits
                            simp only [LinearMap.coe_mk, AddHom.coe_mk]
                            have hex1 : ∃ r : Fin U₀.card, lo (idxU r) ≤ lo j_blk + t.val ∧ lo j_blk + t.val < hi (idxU r) :=
                              ⟨r0, by have ht := ht_lt_diff t; have := (hblk_basic j_blk).1; refine ⟨Nat.le_add_right _ _, ?_⟩; show lo j_blk + t.val < hi j_blk; omega⟩
                            rw [dif_pos hex1]
                            have hch1 : Classical.choose hex1 = r0 := Fin.ext (by omega)
                            have hbo : blockOffset mU r0 = 0 := by
                              unfold blockOffset; simp [r0]
                            simp only [hch1, hbo, zero_add, Nat.add_sub_cancel_left]
                            have hsub : ∀ b : Fin U₀.card, b = r0 := fun b => Fin.ext (by have := b.isLt; simp only [r0]; omega)
                            rw [Fintype.sum_eq_single r0 (fun b hb => absurd (hsub b) hb)]
                            simp [hbo, j_blk]
                            rw [show blockOffset (fun r => hi (idxU r) - lo (idxU r)) r0 = 0 from hbo, zero_add, if_pos t.isLt]
                        · intro i _ hnot
                          have h0 : w i = 0 := by
                            dsimp only [w, walshMaskOf]; rw [dif_pos hTdeg1, if_neg]
                            rintro ⟨r, hr, h1, h2⟩; rw [hU₀_eq_sing, Finset.mem_singleton] at hr; subst hr
                            exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩)
                          simp [h0]
                      rw [hsum_eq]
                    rw [hfn_eq, cyclicGowersNorm_const_mul (by omega) c hc_norm]
                  have h_box_lhs :
                      cartesianBoxNorm
                        (fun r => hi ((mkBlockTable lo hi U₀ hblk_basic hpart ((T α).phase U₀)).idx r) -
                          lo ((mkBlockTable lo hi U₀ hblk_basic hpart ((T α).phase U₀)).idx r))
                        s_ord (mkBlockTable lo hi U₀ hblk_basic hpart ((T α).phase U₀)).val =
                      cartesianBoxNorm mU s_ord (mkBlockTable lo hi U₀ hblk_basic hpart ((T α).phase U₀)).val := rfl
                  rw [h_box_lhs, hbox_eq_cg]
                  set smax := samplerS W_samp A_gap d + 2 * max d 2
                  have hdenom_le : 2 * (D40cWalsh.walshB s0 * 2 ^ (D40cWalsh.walshB s0 * (s0 + 1) + s0)) ≤ Mbox := by
                    have h1 : D40cWalsh.walshB s0 ≤ D40cWalsh.walshB smax := by unfold D40cWalsh.walshB; omega
                    have h2 : D40cWalsh.walshB s0 * (s0 + 1) + s0 ≤ D40cWalsh.walshB smax * (smax + 1) + smax := by
                      exact Nat.add_le_add (Nat.mul_le_mul h1 (Nat.add_le_add_right hs0_le 1)) hs0_le
                    have hp := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) h2
                    have hmul_le : 2 * (D40cWalsh.walshB s0 * 2 ^ (D40cWalsh.walshB s0 * (s0 + 1) + s0)) ≤
                        2 * (D40cWalsh.walshB smax * 2 ^ (D40cWalsh.walshB smax * (smax + 1) + smax)) :=
                      Nat.mul_le_mul_left 2 (Nat.mul_le_mul h1 hp)
                    have hinv_le : 2 * (D40cWalsh.walshB smax * 2 ^ (D40cWalsh.walshB smax * (smax + 1) + smax)) ≤ Mbox := by
                      dsimp only [Mbox, boxScaleBound]
                      rw [← mul_assoc]
                      exact le_trans (le_max_right _ _) (le_max_left _ _)
                    exact le_trans hmul_le hinv_le
                  have hcg_le1 : cyclicGowersNorm m0 s0 (fun x => walshChar w_blk (bits m0 x.val)) ≤ 1 :=
                    cyclicGowersNorm_le_one _ fun x => by unfold walshChar; split_ifs <;> simp
                  have hwalsh_exp : D40cWalsh.walshC s0 * Real.exp (-D40cWalsh.walshDecay s0 *
                      ((Finset.univ.filter (fun i : Fin m0 => w_blk i ≠ 0)).card : ℝ)) ≤
                      (Mbox : ℝ) * Real.exp (-((K_w : ℝ) * B / (Mbox : ℝ))) := by
                    rw [hw_cnt]
                    set D0 : ℝ := ((D40cWalsh.walshB s0 * 2 ^ (D40cWalsh.walshB s0 * (s0 + 1) + s0) : ℕ) : ℝ)
                    have hD0_pos : 0 < D0 := by dsimp only [D0, D40cWalsh.walshB]; positivity
                    have h2D0_le : 2 * D0 ≤ (Mbox : ℝ) := by dsimp only [D0]; exact_mod_cast hdenom_le
                    have hC_le : D40cWalsh.walshC s0 ≤ (Mbox : ℝ) := by
                      unfold D40cWalsh.walshC D40cWalsh.walshProb
                      have hpow1 : (2 : ℝ) ≤ (2 : ℝ) ^ (D40cWalsh.walshB s0 * (s0 + 1)) := by
                        have hge1 : 1 ≤ D40cWalsh.walshB s0 * (s0 + 1) :=
                          Nat.mul_pos (by unfold D40cWalsh.walshB; omega) (Nat.succ_pos s0)
                        simpa using (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hge1)
                      have hp_le1 : (2 : ℝ) / (2 : ℝ) ^ (D40cWalsh.walshB s0 * (s0 + 1)) ≤ 1 :=
                        (div_le_one (by positivity)).mpr hpow1
                      have hdiv_le1 : (2 : ℝ) / (2 : ℝ) ^ (D40cWalsh.walshB s0 * (s0 + 1)) / (2 : ℝ) ^ s0 ≤ 1 :=
                        le_trans (div_le_self (by positivity) (one_le_pow₀ (by norm_num))) hp_le1
                      have hexp_le3 : Real.exp ((2 : ℝ) / (2 : ℝ) ^ (D40cWalsh.walshB s0 * (s0 + 1)) / (2 : ℝ) ^ s0) ≤ 3 :=
                        le_trans (Real.exp_le_exp.mpr hdiv_le1) (by linarith [Real.exp_one_lt_d9])
                      have hwb2 : 2 ≤ D40cWalsh.walshB s0 := by unfold D40cWalsh.walshB; omega
                      have hM3 : (3 : ℝ) ≤ (Mbox : ℝ) := by
                        have hD0_ge : 2 ≤ D40cWalsh.walshB s0 * 2 ^ (D40cWalsh.walshB s0 * (s0 + 1) + s0) :=
                          Nat.mul_le_mul hwb2 (Nat.one_le_pow (D40cWalsh.walshB s0 * (s0 + 1) + s0) 2 (by norm_num))
                        exact_mod_cast (show 3 ≤ Mbox by omega)
                      exact le_trans hexp_le3 hM3
                    have hdecay_eq : D40cWalsh.walshDecay s0 = 2 / D0 := by
                      unfold D40cWalsh.walshDecay D40cWalsh.walshProb
                      dsimp only [D0]
                      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_add]
                      have h1 : (D40cWalsh.walshB s0 : ℝ) ≠ 0 := by unfold D40cWalsh.walshB; positivity
                      have h2 : (2 : ℝ) ^ (D40cWalsh.walshB s0 * (s0 + 1)) ≠ 0 := by positivity
                      have h3 : (2 : ℝ) ^ s0 ≠ 0 := by positivity
                      field_simp [h1, h2, h3]
                    have hexp_le : Real.exp (-D40cWalsh.walshDecay s0 * (walshWtOf ((T α).phase U₀) : ℝ)) ≤
                        Real.exp (-((K_w : ℝ) * B / (Mbox : ℝ))) := by
                      apply Real.exp_le_exp.mpr
                      rw [hdecay_eq]
                      have h1 : (K_w : ℝ) * B / (Mbox : ℝ) ≤ (walshWtOf ((T α).phase U₀) : ℝ) / (2 * D0) :=
                        le_trans (div_le_div_of_nonneg_right (le_of_lt hα_hi) (Nat.cast_nonneg Mbox))
                          (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (mul_pos (by norm_num) hD0_pos) h2D0_le)
                      have h2 : (walshWtOf ((T α).phase U₀) : ℝ) / (2 * D0) ≤
                          (2 / D0) * (walshWtOf ((T α).phase U₀) : ℝ) := by
                        have hdiv : (walshWtOf ((T α).phase U₀) : ℝ) / (2 * D0) =
                            (1 / (2 * D0)) * (walshWtOf ((T α).phase U₀) : ℝ) := by ring
                        have hle12 : (1 : ℝ) / (2 * D0) ≤ 2 / D0 := by
                          rw [div_le_div_iff₀ (mul_pos (by norm_num) hD0_pos) hD0_pos]
                          calc (1 : ℝ) * D0 = D0 := one_mul D0
                            _ ≤ 4 * D0 := by linarith
                            _ = 2 * (2 * D0) := by ring
                        rw [hdiv]
                        exact mul_le_mul_of_nonneg_right hle12 (Nat.cast_nonneg _)
                      have h3 : (K_w : ℝ) * B / (Mbox : ℝ) ≤ (2 / D0) * (walshWtOf ((T α).phase U₀) : ℝ) :=
                        le_trans h1 h2
                      linarith [h3]
                    exact mul_le_mul hC_le hexp_le (le_of_lt (Real.exp_pos _)) (Nat.cast_nonneg Mbox)
                  exact le_min hcg_le1 (le_trans hwalsh hwalsh_exp)
              · intro m hm hodd hlab
                have hm' : m < 2 ^ n := Finset.mem_range.mp hm
                have hk_stage : (⟨k, by omega⟩ : Fin (d + 1)) = ⟨stage.val + 1, by dsimp only [stage]; omega⟩ :=
                  Fin.ext (by dsimp only [stage]; omega)
                have hlab' : label n (eCol ⟨k, by omega⟩) m = z := by simpa [hk_stage] using hlab
                dsimp only [E_hi]; rw [dif_pos ⟨hm', hodd⟩, hlab', dif_pos hz]
                refine Finset.sum_congr rfl fun α hα => ?_
                have hTval := (hspec.2.1 α (Finset.mem_filter.mp hα).1).1
                unfold evalProdTerm
                rw [evalBlockTable_mkBlockTable lo hi U₀ hblk_basic hpart ((T α).phase U₀) (fun x => (hTval.2.1 U₀ x).symm) m]
                have hprod_other : (∏ q : Fin otherV.card,
                    evalBlockTable (mkBlockTable lo hi (eOther.symm q).val hblk_basic hpart
                      ((T α).phase (eOther.symm q).val)) m) =
                    ∏ V ∈ otherV, phaseVal ((T α).phase V) (bits n m) := by
                  have h1 : ∀ q : Fin otherV.card,
                      evalBlockTable (mkBlockTable lo hi (eOther.symm q).val hblk_basic hpart
                        ((T α).phase (eOther.symm q).val)) m =
                      phaseVal ((T α).phase (eOther.symm q).val) (bits n m) := fun q =>
                    evalBlockTable_mkBlockTable lo hi _ hblk_basic hpart _ (fun x => (hTval.2.1 _ x).symm) m
                  simp_rw [h1]; rw [← Finset.prod_attach otherV]
                  exact Fintype.prod_equiv eOther.symm _ _ (fun _ => rfl)
                rw [hprod_other, mul_assoc]; congr 1
                have hU₀_in : U₀ ∈ Finset.univ.powerset.filter (fun V => 1 ≤ V.card ∧ V.card ≤ k) := by
                  simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
                  exact ⟨by rw [hU₀_card]; exact hk1, by rw [hU₀_card]⟩
                dsimp only [otherV]
                rw [Finset.mul_prod_erase (Finset.univ.powerset.filter (fun V => 1 ≤ V.card ∧ V.card ≤ k))
                  (fun V => phaseVal ((T α).phase V) (bits n m)) hU₀_in]
                symm; refine Finset.prod_subset (Finset.subset_univ _) fun V _ hVnot => ?_
                simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and] at hVnot
                by_cases hV0 : V.card = 0
                · have hph0 := hTval.2.2.2 ∅ (by simp) (bits n m)
                  rw [Finset.card_eq_zero.mp hV0]; unfold phaseVal; rw [hph0]; simp
                · have hph0 := hTval.2.2.2 V (Or.inr (by omega)) (bits n m)
                  unfold phaseVal; rw [hph0]; simp
            refine ⟨pos_1 + 1, E_lo, by simp only [List.length_cons, Nat.add_mul, one_mul]; omega, ?_, ?_⟩
            · have hsplit_err :
                  (∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U ∧ m % 2 = 1),
                    ((weightDn m : ℝ) : ℂ) * (f_orig m - E_lo m)) / (2 : ℂ) ^ n =
                  (∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U ∧ m % 2 = 1),
                    ((weightDn m : ℝ) : ℂ) * (f_orig m - E_1 m)) / (2 : ℂ) ^ n +
                  (∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U ∧ m % 2 = 1),
                    ((weightDn m : ℝ) : ℂ) * E_hi m) / (2 : ℂ) ^ n := by
                rw [← add_div, ← Finset.sum_add_distrib]
                congr 1; refine Finset.sum_congr rfl fun m _ => ?_; dsimp only [E_lo]; ring
              rw [hsplit_err]
              calc ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
                _ ≤ (pos_1 : ℝ) * (Real.exp (-B) / ((Ttot : ℝ) + 1)) +
                      Real.exp (-B) / ((Ttot : ℝ) + 1) := add_le_add hE_1_err hE_hi_bound
                _ = ((pos_1 + 1 : ℕ) : ℝ) * (Real.exp (-B) / ((Ttot : ℝ) + 1)) := by push_cast; ring
            · intro z hz
              set terms := Classical.choose (hE_1_rep z hz)
              set T := Classical.choose (Classical.choose_spec (hE_1_rep z hz))
              have hspec := Classical.choose_spec (Classical.choose_spec (hE_1_rep z hz))
              refine ⟨terms.filter (fun α => ¬ isHighW ((T α).phase U₀)), T, ?_, ?_, ?_⟩
              · have hm_inc : massBudget Mbox pos_1 ≤ massBudget Mbox (pos_1 + 1) := by
                  simp only [massBudget]; omega
                exact le_trans (le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                  (fun _ _ _ => norm_nonneg _)) hspec.1)
                  (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast hm_inc) (le_of_lt hB_pos)))
              · intro α hα
                have hα_mem := (Finset.mem_filter.mp hα).1
                have hα_lo : (walshWtOf ((T α).phase U₀) : ℝ) ≤ (K_w : ℝ) * B :=
                  not_lt.mp (Finset.mem_filter.mp hα).2
                refine ⟨(hspec.2.1 α hα_mem).1, fun U hU => ?_⟩
                rcases List.mem_cons.mp hU with hUU | hUrest
                · subst U
                  refine ⟨fun h2 => absurd h2 (by omega), fun _ => ?_⟩
                  have hTdeg1 : degreeLE 1 ((T α).phase U₀) := hd_sub ▸ (hspec.2.1 α hα_mem).2.1
                  set c := phaseVal ((T α).phase U₀) 0
                  have hcw := Classical.choose_spec (degreeLE_one_eq_const_mul_walsh ((T α).phase U₀) hTdeg1)
                  refine ⟨hTdeg1, c, walshMaskOf ((T α).phase U₀), norm_phaseVal _ _, ?_, ?_, ?_⟩
                  · intro x
                    have hpx : phaseVal ((T α).phase U₀) x = phaseVal ((T α).phase U₀) (keepBlockSet lo hi U₀ x) := by
                      unfold phaseVal; exact congrArg (fun a => (AddCircle.toCircle a : ℂ)) ((hspec.2.1 α hα_mem).1.2.1 U₀ x)
                    rw [hpx, hcw]
                    congr 1; unfold walshChar dotF2; congr 1; congr 1
                    refine Finset.sum_congr rfl fun i _ => ?_
                    dsimp only [walshMaskOf]; rw [dif_pos hTdeg1]; unfold keepBlockSet
                    by_cases hmem : ∃ r ∈ U₀, lo r ≤ i.val ∧ i.val < hi r <;> simp [hmem] <;> (try exact Or.inl rfl)
                  · intro i hi; dsimp only [walshMaskOf]; rw [dif_pos hTdeg1, if_neg hi]
                  · have hK_le : K_w ≤ threshMult Mbox Ttot := by
                      dsimp only [K_w, threshMult]
                      have hm_mono : ∀ a b, a ≤ b → massBudget Mbox a ≤ massBudget Mbox b := by
                        intro a b hab; induction hab with
                        | refl => exact le_rfl
                        | @step m _ ih =>
                          have hm_step : massBudget Mbox m ≤ massBudget Mbox (m + 1) := by
                            simp only [massBudget]; omega
                          exact le_trans ih hm_step
                      have hmb := hm_mono pos_1 Ttot (le_of_lt hpos_1_lt)
                      gcongr
                    exact le_trans hα_lo (mul_le_mul_of_nonneg_right
                      (Nat.cast_le.mpr hK_le : (K_w : ℝ) ≤ (threshMult Mbox Ttot : ℝ)) (le_of_lt hB_pos))
                · exact (hspec.2.1 α hα_mem).2.2 U hUrest
              · intro m hm hodd hlab
                have hm' : m < 2 ^ n := Finset.mem_range.mp hm
                have hE1 := hspec.2.2 m hm hodd hlab
                have hk_stage : (⟨k, by omega⟩ : Fin (d + 1)) = ⟨stage.val + 1, by dsimp only [stage]; omega⟩ :=
                  Fin.ext (by dsimp only [stage]; omega)
                have hlab' : label n (eCol ⟨k, by omega⟩) m = z := by simpa [hk_stage] using hlab
                have hEhi : E_hi m = ∑ α ∈ terms.filter (fun α => isHighW ((T α).phase U₀)),
                    evalProdTerm (T α) (bits n m) := by
                  dsimp only [E_hi]; rw [dif_pos ⟨hm', hodd⟩, hlab', dif_pos hz]
                dsimp only [E_lo]; rw [hE1, hEhi, sub_eq_iff_eq_add]
                exact (Finset.sum_filter_add_sum_filter_not terms (fun α => isHighW ((T α).phase U₀)) _).symm.trans
                  (add_comm _ _)
      obtain ⟨pos₁, E₁, hpos₁_le, hE₁_err, hE₁_rep⟩ :=
        hinner_U intK.toList (Finset.nodup_toList intK) (fun U hU => Finset.mem_toList.mp hU)
      have hpos₁_bound : pos₁ ≤ (s + 1) * (d + 1) * 2 ^ b := by
        have hlen : intK.toList.length ≤ 2 ^ b := by rw [Finset.length_toList]; exact hintK_card
        have hmul : intK.toList.length * (d + 1) ≤ 2 ^ b * (d + 1) := Nat.mul_le_mul_right (d + 1) hlen
        have hadd : (s + 1) * (d + 1) * 2 ^ b = s * (d + 1) * 2 ^ b + 2 ^ b * (d + 1) := by ring
        rw [hadd]; omega
      refine ⟨pos₁, E₁, hpos₁_bound, hE₁_err, ?_⟩
      intro z_fine hz_fine
      have hl_le : eCol ⟨k, by omega⟩ ≤ eCol ⟨k - 1, by omega⟩ := by
        dsimp only [eCol]
        exact Nat.div_le_div_left (hcol_mono (k - 1) k (by omega)) (by have := hcol_ge10 (k - 1); omega)
      have hln : eCol ⟨k - 1, by omega⟩ ≤ n := by have := heCol_half ⟨k - 1, by omega⟩; omega
      set z_coarse := projLabel (eCol ⟨k, by omega⟩) (eCol ⟨k - 1, by omega⟩) z_fine
      have hz_coarse : z_coarse ∈ cells n (eCol ⟨k, by omega⟩) := hprojLabel_mem hl_le hln hz_fine
      obtain ⟨terms, T, hmass₁, hval₁, heval₁⟩ := hE₁_rep z_coarse hz_coarse
      let colBlocks : Finset (Fin b) := Finset.univ.filter (fun r => ¬ isInteriorBlock ⟨k - 1, by omega⟩ r)
      let intBlocks : Finset (Fin b) := Finset.univ.filter (fun r => isInteriorBlock ⟨k - 1, by omega⟩ r)
      let cw : Word n := collarWord (eCol ⟨k - 1, by omega⟩) z_fine
      have hbits_split : ∀ m < 2 ^ n, label n (eCol ⟨k - 1, by omega⟩) m = z_fine →
          bits n m = keepBlockSet lo hi intBlocks (bits n m) + keepBlockSet lo hi colBlocks cw := by
        intro m hm hlab; ext i
        obtain ⟨r, ⟨hlo, hhi⟩, huniq⟩ := hpart i
        have hr_lt : lo r < hi r := by omega
        by_cases hint : isInteriorBlock ⟨k - 1, by omega⟩ r
        · have h1 : ∃ j ∈ intBlocks, lo j ≤ i.val ∧ i.val < hi j :=
            ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hint⟩, hlo, hhi⟩
          have h2 : ¬ ∃ j ∈ colBlocks, lo j ≤ i.val ∧ i.val < hi j := by
            rintro ⟨j, hj, h1', h2'⟩; exact (Finset.mem_filter.mp hj).2 ((huniq j ⟨h1', h2'⟩) ▸ hint)
          simp [keepBlockSet, h1, h2]
        · have h1 : ¬ ∃ j ∈ intBlocks, lo j ≤ i.val ∧ i.val < hi j := by
            rintro ⟨j, hj, h1', h2'⟩; exact hint ((huniq j ⟨h1', h2'⟩) ▸ (Finset.mem_filter.mp hj).2)
          have h2 : ∃ j ∈ colBlocks, lo j ≤ i.val ∧ i.val < hi j :=
            ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hint⟩, hlo, hhi⟩
          simp only [Pi.add_apply, keepBlockSet, if_neg h1, if_pos h2, zero_add]
          have halign := hcol_align ⟨k - 1, by omega⟩ r
          have hi_in_col : i.val < eCol ⟨k - 1, by omega⟩ ∨ n - eCol ⟨k - 1, by omega⟩ ≤ i.val := by
            rcases halign.1 with hhi_le | he_le
            · exact Or.inl (by omega)
            · rcases halign.2 with hhi_le2 | hne_le
              · exfalso; exact hint ⟨hr_lt, he_le, hhi_le2⟩
              · exact Or.inr (by omega)
          dsimp only [cw]; rw [← hlab]; exact hcollar_bits (heCol_half ⟨k - 1, by omega⟩) hm i hi_in_col
      by_cases hk2 : 2 ≤ k
      · have hmax_km1 : max (k - 1) 1 = k - 1 := Nat.max_eq_left (by omega)
        let frozenPhase (α : ℕ) : Phase n :=
          ∑ V ∈ Finset.univ.filter (fun V : Finset (Fin b) => V.card = k ∧ ¬ (V ⊆ intBlocks)),
            fun x => (T α).phase V (keepBlockSet lo hi intBlocks x + keepBlockSet lo hi colBlocks cw)
        have hfrozen_deg : ∀ α ∈ terms, degreeLE d (frozenPhase α) := by
          intro α hα; dsimp only [frozenPhase]
          rw [show (∑ V ∈ Finset.univ.filter (fun V : Finset (Fin b) => V.card = k ∧ ¬ (V ⊆ intBlocks)),
              fun x => (T α).phase V (keepBlockSet lo hi intBlocks x + keepBlockSet lo hi colBlocks cw)) =
              fun x => ∑ V ∈ Finset.univ.filter (fun V : Finset (Fin b) => V.card = k ∧ ¬ (V ⊆ intBlocks)),
                (T α).phase V (keepBlockSet lo hi intBlocks x + keepBlockSet lo hi colBlocks cw) from
            funext fun x => Finset.sum_apply x _ _]
          apply degreeLE_sum; intro V _
          exact degreeLE_affine (keepBlockSetLin lo hi intBlocks)
            (keepBlockSet lo hi colBlocks cw) ((hval₁ α hα).1.1 V)
        let T_new : ℕ → ProdTerm n b := fun α =>
          { coeff := (T α).coeff * phaseVal (blockComp lo hi ∅ (frozenPhase α)) 0
            phase := fun V =>
              if 1 ≤ V.card ∧ V.card ≤ k - 1 then (T α).phase V + blockComp lo hi V (frozenPhase α)
              else 0 }
        refine ⟨terms, T_new, ?_, ?_, ?_⟩
        · calc ∑ α ∈ terms, ‖(T_new α).coeff‖ = ∑ α ∈ terms, ‖(T α).coeff‖ :=
                Finset.sum_congr rfl fun α _ => by simp [T_new, norm_mul, norm_phaseVal]
            _ ≤ Real.exp ((massBudget Mbox pos₁ : ℝ) * B) := hmass₁
        · intro α hα; have hTval := (hval₁ α hα).1
          rw [show d - (s + 1) = k - 1 by omega, hmax_km1]
          refine ⟨⟨?_, ?_, ?_, ?_⟩, fun h0 => absurd h0 (by omega)⟩
          · intro V; dsimp only [T_new]; split_ifs
            · exact degreeLE_add (hTval.1 V) (blockComp_degreeLE lo hi V (hfrozen_deg α hα))
            · exact degreeLE_le (Nat.zero_le _) (degreeLE_zero_of_const 0)
          · intro V x; dsimp only [T_new]; split_ifs
            · have hbc : blockComp lo hi V (frozenPhase α) (keepBlockSet lo hi V x) =
                  blockComp lo hi V (frozenPhase α) x := by
                unfold blockComp; refine Finset.sum_congr rfl fun W hW => ?_
                have hsub := Finset.mem_powerset.mp hW
                have hkk : keepBlockSet lo hi W (keepBlockSet lo hi V x) = keepBlockSet lo hi W x := by
                  ext i; unfold keepBlockSet
                  by_cases h1 : ∃ r ∈ W, lo r ≤ i.val ∧ i.val < hi r
                  · obtain ⟨r, hr, h1, h2⟩ := h1
                    simp [show ∃ r ∈ W, lo r ≤ i.val ∧ i.val < hi r from ⟨r, hr, h1, h2⟩,
                          show ∃ r ∈ V, lo r ≤ i.val ∧ i.val < hi r from ⟨r, hsub hr, h1, h2⟩]
                  · simp [h1]
                simp [hkk]
              simp [Pi.add_apply, ← hTval.2.1 V x, hbc]
            · rfl
          · intro V r hrV x hx0; dsimp only [T_new]; split_ifs
            · simp [Pi.add_apply, hTval.2.2.1 V r hrV x hx0,
                blockComp_vanish_zero_block lo hi V (frozenPhase α) x r hrV hx0]
            · rfl
          · intro V hV; dsimp only [T_new]
            have hnot : ¬ (1 ≤ V.card ∧ V.card ≤ k - 1) := by
              rcases hV with h0 | hgt
              · rw [h0]; simp
              · omega
            rw [if_neg hnot]; intro; rfl
        · intro m hm hodd hlab
          have hm' : m < 2 ^ n := Finset.mem_range.mp hm
          have hk_idx : (⟨d - (s + 1), by omega⟩ : Fin (d + 1)) =
              ⟨k - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
          have hlab' : label n (eCol ⟨k - 1, by omega⟩) m = z_fine := by first | exact hlab | (rw [← hk_idx]; exact hlab) | rw [← hk_idx]
          have hlab_c : label n (eCol ⟨k, by omega⟩) m = z_coarse := by
            rw [← hprojLabel_eq (m := m) hl_le hln, hlab']; try rfl
          rw [heval₁ m hm hodd hlab_c]
          refine Finset.sum_congr rfl fun α hα => ?_
          have hTval := (hval₁ α hα).1
          unfold evalProdTerm T_new
          have hvan_ge : ∀ W : Finset (Fin b), k ≤ W.card → blockComp lo hi W (frozenPhase α) (bits n m) = 0 := by
            intro W hWk; unfold blockComp frozenPhase
            have hlin : ∑ S ∈ W.powerset, ((-1 : ℤ) ^ (W.card - S.card)) •
                (∑ V ∈ Finset.univ.filter (fun V : Finset (Fin b) => V.card = k ∧ ¬ (V ⊆ intBlocks)),
                  (T α).phase V (keepBlockSet lo hi intBlocks (keepBlockSet lo hi S (bits n m)) +
                    keepBlockSet lo hi colBlocks cw)) =
                ∑ V ∈ Finset.univ.filter (fun V : Finset (Fin b) => V.card = k ∧ ¬ (V ⊆ intBlocks)),
                  ∑ S ∈ W.powerset, ((-1 : ℤ) ^ (W.card - S.card)) •
                    (T α).phase V (keepBlockSet lo hi intBlocks (keepBlockSet lo hi S (bits n m)) +
                      keepBlockSet lo hi colBlocks cw) := by
              simp_rw [Finset.smul_sum]; exact Finset.sum_comm
            simpa [Finset.sum_apply] using hlin.trans (Finset.sum_eq_zero fun V hV => by
              have hVcard := (Finset.mem_filter.mp hV).2.1
              have hVnot := (Finset.mem_filter.mp hV).2.2
              have hlt : (V ∩ intBlocks).card < k := by
                have hss : V ∩ intBlocks ⊂ V := Finset.ssubset_iff_subset_ne.mpr
                  ⟨Finset.inter_subset_left, fun heq => hVnot (heq ▸ Finset.inter_subset_right)⟩
                have := Finset.card_lt_card hss; omega
              have hnot_sub : ¬ (W ⊆ V ∩ intBlocks) := fun hsub => by
                have := Finset.card_le_card hsub; omega
              obtain ⟨r, hrW, hrnot⟩ := Finset.not_subset.mp hnot_sub
              let F0 := W.powerset.filter (fun S => r ∉ S)
              let F1 := W.powerset.filter (fun S => r ∈ S)
              have hunion : W.powerset = F0 ∪ F1 := by
                ext S; simp only [F0, F1, Finset.mem_union, Finset.mem_filter]
                constructor
                · intro h; by_cases hrS : r ∈ S; exact Or.inr ⟨h, hrS⟩; exact Or.inl ⟨h, hrS⟩
                · rintro (h | h) <;> exact h.1
              have hdisj : Disjoint F0 F1 := by
                rw [Finset.disjoint_left]; intro S h0 h1
                exact (Finset.mem_filter.mp h0).2 (Finset.mem_filter.mp h1).2
              rw [hunion, Finset.sum_union hdisj]
              have hbij : ∑ S ∈ F1, ((-1 : ℤ) ^ (W.card - S.card)) •
                    (T α).phase V (keepBlockSet lo hi intBlocks (keepBlockSet lo hi S (bits n m)) +
                      keepBlockSet lo hi colBlocks cw) =
                  ∑ S ∈ F0, ((-1 : ℤ) ^ (W.card - (insert r S).card)) •
                    (T α).phase V (keepBlockSet lo hi intBlocks (keepBlockSet lo hi (insert r S) (bits n m)) +
                      keepBlockSet lo hi colBlocks cw) := by
                refine Finset.sum_bij (fun S _ => S.erase r) ?_ ?_ ?_ ?_
                · intro S hS; simp only [F0, F1, Finset.mem_filter, Finset.mem_powerset] at hS ⊢
                  exact ⟨Finset.Subset.trans (Finset.erase_subset _ _) hS.1, Finset.notMem_erase _ _⟩
                · intro S₁ hS₁ S₂ hS₂ heq
                  rw [← Finset.insert_erase (Finset.mem_filter.mp hS₁).2,
                      ← Finset.insert_erase (Finset.mem_filter.mp hS₂).2, heq]
                · intro S hS; simp only [F0, F1, Finset.mem_filter, Finset.mem_powerset] at hS ⊢
                  exact ⟨insert r S, ⟨Finset.insert_subset hrW hS.1, Finset.mem_insert_self _ _⟩,
                    Finset.erase_insert hS.2⟩
                · intro S hS; rw [Finset.insert_erase (Finset.mem_filter.mp hS).2]
              rw [hbij, ← Finset.sum_add_distrib]
              refine Finset.sum_eq_zero fun S hS => ?_
              have hrS := (Finset.mem_filter.mp hS).2
              have hSW := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
              have harg_eq : keepBlockSet lo hi V (keepBlockSet lo hi intBlocks
                    (keepBlockSet lo hi (insert r S) (bits n m)) + keepBlockSet lo hi colBlocks cw) =
                  keepBlockSet lo hi V (keepBlockSet lo hi intBlocks
                    (keepBlockSet lo hi S (bits n m)) + keepBlockSet lo hi colBlocks cw) := by
                ext i; unfold keepBlockSet; simp only [Pi.add_apply]
                by_cases hVi : ∃ j ∈ V, lo j ≤ i.val ∧ i.val < hi j
                · rw [if_pos hVi, if_pos hVi]
                  by_cases hIi : ∃ j ∈ intBlocks, lo j ≤ i.val ∧ i.val < hi j
                  · rw [if_pos hIi, if_pos hIi]
                    obtain ⟨j1, hj1V, hlo1, hhi1⟩ := hVi
                    obtain ⟨j2, hj2I, hlo2, hhi2⟩ := hIi
                    have hj12 : j1 = j2 := (hpart i).unique ⟨hlo1, hhi1⟩ ⟨hlo2, hhi2⟩
                    have hj1_ne_r : j1 ≠ r := fun heq =>
                      hrnot (Finset.mem_inter.mpr ⟨heq ▸ hj1V, heq ▸ hj12 ▸ hj2I⟩)
                    have hiff : (∃ j ∈ insert r S, lo j ≤ i.val ∧ i.val < hi j) ↔
                        (∃ j ∈ S, lo j ≤ i.val ∧ i.val < hi j) := by
                      constructor
                      · rintro ⟨j, hj, h1, h2⟩
                        have hjeq : j = j1 := (hpart i).unique ⟨h1, h2⟩ ⟨hlo1, hhi1⟩
                        rcases Finset.mem_insert.mp hj with rfl | hjS
                        · exact absurd hjeq.symm hj1_ne_r
                        · exact ⟨j, hjS, h1, h2⟩
                      · rintro ⟨j, hjS, h1, h2⟩; exact ⟨j, Finset.mem_insert_of_mem hjS, h1, h2⟩
                    by_cases hSi : ∃ j ∈ S, lo j ≤ i.val ∧ i.val < hi j
                    · rw [if_pos (hiff.mpr hSi), if_pos hSi]
                    · rw [if_neg (mt hiff.mp hSi), if_neg hSi]
                  · rw [if_neg hIi, if_neg hIi]
                · rw [if_neg hVi, if_neg hVi]
              have hPeq : (T α).phase V (keepBlockSet lo hi intBlocks
                    (keepBlockSet lo hi (insert r S) (bits n m)) + keepBlockSet lo hi colBlocks cw) =
                  (T α).phase V (keepBlockSet lo hi intBlocks
                    (keepBlockSet lo hi S (bits n m)) + keepBlockSet lo hi colBlocks cw) := by
                rw [hTval.2.1 V, harg_eq, ← hTval.2.1 V]
              rw [hPeq, Finset.card_insert_eq_ite, if_neg hrS]
              have hltS : S.card < W.card := Finset.card_lt_card
                (Finset.ssubset_iff_subset_ne.mpr ⟨hSW, fun heq => hrS (heq ▸ hrW)⟩)
              have hpow : (-1 : ℤ) ^ (W.card - S.card) = -((-1 : ℤ) ^ (W.card - (S.card + 1))) := by
                rw [show W.card - S.card = (W.card - (S.card + 1)) + 1 by omega, pow_succ]; ring
              rw [hpow, neg_zsmul, neg_add_cancel])
          have hprod_eq : phaseVal (blockComp lo hi ∅ (frozenPhase α)) 0 *
              (∏ V : Finset (Fin b), phaseVal (if 1 ≤ V.card ∧ V.card ≤ k - 1
                then (T α).phase V + blockComp lo hi V (frozenPhase α) else 0) (bits n m)) =
              ∏ V : Finset (Fin b), phaseVal ((T α).phase V) (bits n m) := by
            have hprod_phase : ∀ (F : Finset (Finset (Fin b))) (f : Finset (Fin b) → Phase n),
                ∏ V ∈ F, phaseVal (f V) (bits n m) = phaseVal (∑ V ∈ F, f V) (bits n m) := by
              intro F f
              induction F using Finset.induction_on with
              | empty => simp [phaseVal]
              | insert a F ha ih =>
                rw [Finset.prod_insert ha, Finset.sum_insert ha, ih]
                unfold phaseVal; simp only [Pi.add_apply, AddCircle.toCircle_add, Circle.coe_mul]
            rw [hprod_phase, hprod_phase]; unfold phaseVal
            rw [← Circle.coe_mul, ← AddCircle.toCircle_add]; congr 1
            have hkk0 : ∀ w : Word n, keepBlockSet lo hi ∅ w = 0 := fun w => by
              ext i; unfold keepBlockSet; simp
            have h0_eq : blockComp lo hi ∅ (frozenPhase α) 0 = blockComp lo hi ∅ (frozenPhase α) (bits n m) := by
              unfold blockComp; simp [hkk0]
            rw [h0_eq]; simp only [Finset.sum_apply]
            have hbc_sum : blockComp lo hi ∅ (frozenPhase α) (bits n m) +
                ∑ V : Finset (Fin b), (if 1 ≤ V.card ∧ V.card ≤ k - 1 then
                  blockComp lo hi V (frozenPhase α) (bits n m) else 0) =
                frozenPhase α (bits n m) := by
              rw [← blockComp_sum lo hi hpart (frozenPhase α) (bits n m)]
              rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (∅ : Finset (Fin b))), add_comm]; congr 1
              rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (∅ : Finset (Fin b)))]
              have h0_if : (if 1 ≤ (∅ : Finset (Fin b)).card ∧ (∅ : Finset (Fin b)).card ≤ k - 1
                  then blockComp lo hi ∅ (frozenPhase α) (bits n m) else 0) = 0 := by simp
              rw [h0_if, add_zero]
              congr 1
              refine Finset.sum_congr rfl fun V hV => ?_
              have hV1 : 1 ≤ V.card := Finset.card_pos.mpr
                (Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hV).1)
              by_cases hVk : V.card ≤ k - 1
              · rw [if_pos ⟨hV1, hVk⟩]
              · rw [if_neg (by omega), hvan_ge V (by omega)]
            have hsplit_lhs : (∑ V : Finset (Fin b), (if 1 ≤ V.card ∧ V.card ≤ k - 1 then
                ((T α).phase V + blockComp lo hi V (frozenPhase α)) else 0) (bits n m)) =
                (∑ V : Finset (Fin b), if 1 ≤ V.card ∧ V.card ≤ k - 1 then (T α).phase V (bits n m) else 0) +
                (∑ V : Finset (Fin b), if 1 ≤ V.card ∧ V.card ≤ k - 1 then
                  blockComp lo hi V (frozenPhase α) (bits n m) else 0) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun V _ => by split_ifs <;> simp [Pi.add_apply]
            rw [hsplit_lhs, show blockComp lo hi ∅ (frozenPhase α) (bits n m) + (_ + _) =
              (∑ V : Finset (Fin b), if 1 ≤ V.card ∧ V.card ≤ k - 1 then (T α).phase V (bits n m) else 0) +
              (blockComp lo hi ∅ (frozenPhase α) (bits n m) +
                ∑ V : Finset (Fin b), if 1 ≤ V.card ∧ V.card ≤ k - 1 then
                  blockComp lo hi V (frozenPhase α) (bits n m) else 0) by abel, hbc_sum]
            have hfroz_eq : frozenPhase α (bits n m) =
                ∑ V ∈ Finset.univ.filter (fun V : Finset (Fin b) => V.card = k), (T α).phase V (bits n m) := by
              dsimp only [frozenPhase]; rw [Finset.sum_apply]
              have hk_idx' : (⟨k - 1, by omega⟩ : Fin (d + 1)) =
                  ⟨d - (s + 1), by omega⟩ := Fin.ext (by dsimp only; omega)
              rw [Finset.sum_congr rfl fun V _ => by rw [← hbits_split m hm' (by rw [hk_idx']; exact hlab)]]
              rw [Finset.sum_subset]
              · intro V hV; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hV ⊢; exact hV.1
              · intro V hV hnot
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hV hnot
                have hVsub : V ⊆ intBlocks := by
                  intro r hr; by_contra hrnot; apply hnot; exact ⟨hV, fun hsub => hrnot (hsub hr)⟩
                have hVin : V ∈ intK.toList := Finset.mem_toList.mpr (Finset.mem_filter.mpr
                  ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hV, fun r hr =>
                    (Finset.mem_filter.mp (hVsub hr)).2⟩)
                simp [((hval₁ α hα).2 V hVin).1 hk2]
            rw [hfroz_eq, ← Finset.sum_filter, ← Finset.sum_union]
            · rw [Finset.sum_subset (Finset.subset_univ _)]
              intro V _ hnot
              simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
              rcases Nat.eq_zero_or_pos V.card with h0 | hpos
              · exact hTval.2.2.2 V (Or.inl (Finset.card_eq_zero.mp h0)) (bits n m)
              · exact hTval.2.2.2 V (Or.inr (by omega)) (bits n m)
            · rw [Finset.disjoint_left]; intro V h1 h2
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
          rw [mul_assoc, hprod_eq]
      · have hk_eq1 : k = 1 := by omega
        have hkm1_eq0 : d - (s + 1) = 0 := by omega
        let prodColConst (α : ℕ) : ℂ :=
          ∏ r ∈ colBlocks, phaseVal ((T α).phase {r}) cw
        let cInt (α : ℕ) (r : Fin b) : ℂ :=
          if hα : α ∈ terms then
            if hr : r ∈ intBlocks then
              have hUin : ({r} : Finset (Fin b)) ∈ intK.toList := Finset.mem_toList.mpr (Finset.mem_filter.mpr
                ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), by simp [hk_eq1],
                  fun r' hr' => by rw [Finset.mem_singleton.mp hr']; exact (Finset.mem_filter.mp hr).2⟩)
              Classical.choose (((hval₁ α hα).2 {r} hUin).2 hk_eq1).2
            else 1
          else 1
        let wInt (α : ℕ) (r : Fin b) : Word n :=
          if hα : α ∈ terms then
            if hr : r ∈ intBlocks then
              have hUin : ({r} : Finset (Fin b)) ∈ intK.toList := Finset.mem_toList.mpr (Finset.mem_filter.mpr
                ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), by simp [hk_eq1],
                  fun r' hr' => by rw [Finset.mem_singleton.mp hr']; exact (Finset.mem_filter.mp hr).2⟩)
              Classical.choose (Classical.choose_spec (((hval₁ α hα).2 {r} hUin).2 hk_eq1).2)
            else 0
          else 0
        let T_term : ℕ → ProdTerm n b := fun α =>
          { coeff := (T α).coeff * prodColConst α
            phase := fun V =>
              if ∃ r ∈ intBlocks, V = {r} then (T α).phase V else 0 }
        refine ⟨terms, T_term, ?_, ?_, ?_⟩
        · calc ∑ α ∈ terms, ‖(T_term α).coeff‖ = ∑ α ∈ terms, ‖(T α).coeff‖ :=
                Finset.sum_congr rfl fun α _ => by
                  simp [T_term, prodColConst, norm_mul, norm_prod, norm_phaseVal]
            _ ≤ Real.exp ((massBudget Mbox pos₁ : ℝ) * B) := hmass₁
        · intro α hα; have hTval := (hval₁ α hα).1
          rw [hkm1_eq0]
          refine ⟨⟨?_, ?_, ?_, ?_⟩, fun _ => ?_⟩
          · intro V; dsimp only [T_term]; split_ifs
            · exact hTval.1 V
            · exact degreeLE_le (Nat.zero_le _) (degreeLE_zero_of_const 0)
          · intro V x; dsimp only [T_term]; split_ifs
            · exact hTval.2.1 V x
            · rfl
          · intro V r hrV x hx0; dsimp only [T_term]; split_ifs
            · exact hTval.2.2.1 V r hrV x hx0
            · rfl
          · intro V hV; dsimp only [T_term]
            have : ¬ ∃ r ∈ intBlocks, V = {r} := by rintro ⟨r, _, rfl⟩; simp at hV
            rw [if_neg this]; intro; rfl
          · let wTot : Word n := ∑ r ∈ intBlocks, wInt α r
            let endMask : Word n := fun i =>
              if 8 * n / 25 ≤ i.val ∧ i.val < 17 * n / 25 then 0 else wTot i
            let S' : Finset ℕ := (Finset.Ico (8 * n / 25) (17 * n / 25)).filter (fun t =>
              if ht : t < n then wTot ⟨t, ht⟩ ≠ 0 else False)
            refine ⟨(T_term α).coeff * ∏ r ∈ intBlocks, cInt α r, endMask, S', ?_, ?_, ?_, ?_, ?_, ?_⟩
            · rw [norm_mul, norm_prod]
              have hprod1 : ∏ r ∈ intBlocks, ‖cInt α r‖ = 1 := by
                refine Finset.prod_eq_one fun r hr => ?_
                have hUin : ({r} : Finset (Fin b)) ∈ intK.toList := Finset.mem_toList.mpr (Finset.mem_filter.mpr
                  ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), by simp [hk_eq1],
                    fun r' hr' => by rw [Finset.mem_singleton.mp hr']; exact (Finset.mem_filter.mp hr).2⟩)
                dsimp only [cInt]; rw [dif_pos hα, dif_pos hr]
                exact (Classical.choose_spec (Classical.choose_spec (((hval₁ α hα).2 {r} hUin).2 hk_eq1).2)).1
              rw [hprod1, mul_one]
            · intro i h1 h2; simp [endMask, h1, h2]
            · exact Finset.filter_subset _ _
            · have hcard_le : S'.card ≤ ∑ r ∈ intBlocks, (Finset.univ.filter (fun i : Fin n => wInt α r i ≠ 0)).card := by
                have hsub : S' ⊆ intBlocks.biUnion (fun r =>
                    (Finset.univ.filter (fun i : Fin n => wInt α r i ≠ 0)).image Fin.val) := by
                  intro t ht
                  have hmem := Finset.mem_filter.mp ht
                  have ht_lt : t < n := by have := (Finset.mem_Ico.mp hmem.1).2; omega
                  rw [dif_pos ht_lt] at hmem
                  have hex : ∃ r ∈ intBlocks, wInt α r ⟨t, ht_lt⟩ ≠ 0 := by
                    by_contra hall; push_neg at hall
                    apply hmem.2; dsimp only [wTot]; rw [Finset.sum_apply]; exact Finset.sum_eq_zero hall
                  obtain ⟨r, hr, hne⟩ := hex
                  exact Finset.mem_biUnion.mpr ⟨r, hr, Finset.mem_image.mpr
                    ⟨⟨t, ht_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩, rfl⟩⟩
                calc S'.card ≤ (intBlocks.biUnion (fun r =>
                        (Finset.univ.filter (fun i : Fin n => wInt α r i ≠ 0)).image Fin.val)).card :=
                      Finset.card_le_card hsub
                  _ ≤ ∑ r ∈ intBlocks, ((Finset.univ.filter (fun i : Fin n => wInt α r i ≠ 0)).image Fin.val).card :=
                      Finset.card_biUnion_le
                  _ ≤ ∑ r ∈ intBlocks, (Finset.univ.filter (fun i : Fin n => wInt α r i ≠ 0)).card :=
                      Finset.sum_le_sum fun _ _ => Finset.card_image_le
              calc (S'.card : ℝ)
                  ≤ ∑ r ∈ intBlocks, ((Finset.univ.filter (fun i : Fin n => wInt α r i ≠ 0)).card : ℝ) := by
                    exact_mod_cast hcard_le
                _ ≤ ∑ _r ∈ intBlocks, (threshMult Mbox Ttot : ℝ) * B := by
                    refine Finset.sum_le_sum fun r hr => ?_
                    have hUin : ({r} : Finset (Fin b)) ∈ intK.toList := Finset.mem_toList.mpr (Finset.mem_filter.mpr
                      ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), by simp [hk_eq1],
                        fun r' hr' => by rw [Finset.mem_singleton.mp hr']; exact (Finset.mem_filter.mp hr).2⟩)
                    simp only [wInt, dif_pos hα, dif_pos hr]
                    exact (Classical.choose_spec (Classical.choose_spec (((hval₁ α hα).2 {r} hUin).2 hk_eq1).2)).2.2.2
                _ = (intBlocks.card : ℝ) * ((threshMult Mbox Ttot : ℝ) * B) := by
                    rw [Finset.sum_const, nsmul_eq_mul]
                _ ≤ (b0 : ℝ) * ((threshMult Mbox Ttot : ℝ) * B) := by
                    have hcb : intBlocks.card ≤ b0 :=
                      le_trans (Finset.card_le_univ _) (by rw [Fintype.card_fin]; exact hb_le)
                    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcb) (by positivity)
                _ = (Wterm : ℝ) * B := by dsimp only [Wterm]; push_cast; ring
            · have hcard_le : (Finset.univ.filter (fun i : Fin n => endMask i ≠ 0)).card ≤
                  ∑ r ∈ intBlocks, (Finset.univ.filter (fun i : Fin n => wInt α r i ≠ 0)).card := by
                have hsub : Finset.univ.filter (fun i : Fin n => endMask i ≠ 0) ⊆
                    intBlocks.biUnion (fun r => Finset.univ.filter (fun i : Fin n => wInt α r i ≠ 0)) := by
                  intro i hi
                  have hne := (Finset.mem_filter.mp hi).2
                  have hw : wTot i ≠ 0 := by
                    intro h0; apply hne; dsimp only [endMask]; split_ifs <;> simp [h0]
                  have hex : ∃ r ∈ intBlocks, wInt α r i ≠ 0 := by
                    by_contra hall; push_neg at hall
                    apply hw; dsimp only [wTot]; rw [Finset.sum_apply]; exact Finset.sum_eq_zero hall
                  obtain ⟨r, hr, hne'⟩ := hex
                  exact Finset.mem_biUnion.mpr ⟨r, hr, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne'⟩⟩
                exact le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
              calc ((Finset.univ.filter (fun i : Fin n => endMask i ≠ 0)).card : ℝ)
                  ≤ ∑ r ∈ intBlocks, ((Finset.univ.filter (fun i : Fin n => wInt α r i ≠ 0)).card : ℝ) := by
                    exact_mod_cast hcard_le
                _ ≤ ∑ _r ∈ intBlocks, (threshMult Mbox Ttot : ℝ) * B := by
                    refine Finset.sum_le_sum fun r hr => ?_
                    have hUin : ({r} : Finset (Fin b)) ∈ intK.toList := Finset.mem_toList.mpr (Finset.mem_filter.mpr
                      ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), by simp [hk_eq1],
                        fun r' hr' => by rw [Finset.mem_singleton.mp hr']; exact (Finset.mem_filter.mp hr).2⟩)
                    simp only [wInt, dif_pos hα, dif_pos hr]
                    exact (Classical.choose_spec (Classical.choose_spec (((hval₁ α hα).2 {r} hUin).2 hk_eq1).2)).2.2.2
                _ = (intBlocks.card : ℝ) * ((threshMult Mbox Ttot : ℝ) * B) := by
                    rw [Finset.sum_const, nsmul_eq_mul]
                _ ≤ (b0 : ℝ) * ((threshMult Mbox Ttot : ℝ) * B) := by
                    have hcb : intBlocks.card ≤ b0 :=
                      le_trans (Finset.card_le_univ _) (by rw [Fintype.card_fin]; exact hb_le)
                    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcb) (by positivity)
                _ = (Wterm : ℝ) * B := by dsimp only [Wterm]; push_cast; ring
            · intro m hm'
              unfold evalProdTerm T_term
              have hprod_int : (∏ V : Finset (Fin b),
                  phaseVal (if ∃ r ∈ intBlocks, V = {r} then (T α).phase V else 0) (bits n m)) =
                  ∏ r ∈ intBlocks, phaseVal ((T α).phase {r}) (bits n m) := by
                rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun V => ∃ r ∈ intBlocks, V = {r})]
                have h2 : (∏ V ∈ Finset.univ.filter (fun V => ¬ ∃ r ∈ intBlocks, V = {r}),
                    phaseVal (if ∃ r ∈ intBlocks, V = {r} then (T α).phase V else 0) (bits n m)) = 1 :=
                  Finset.prod_eq_one fun V hV => by rw [if_neg (Finset.mem_filter.mp hV).2]; simp [phaseVal]
                rw [h2, mul_one]; symm
                refine Finset.prod_bij (fun r _ => {r}) ?_ ?_ ?_ ?_
                · intro r hr; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, r, hr, rfl⟩
                · intro r₁ _ r₂ _ heq; exact Finset.singleton_injective heq
                · intro V hV; obtain ⟨r, hr, rfl⟩ := (Finset.mem_filter.mp hV).2; exact ⟨r, hr, rfl⟩
                · intro r hr; rw [if_pos ⟨r, hr, rfl⟩]
              rw [hprod_int]
              have hprod_w : (∏ r ∈ intBlocks, phaseVal ((T α).phase {r}) (bits n m)) =
                  (∏ r ∈ intBlocks, cInt α r) * walshChar wTot (bits n m) := by
                have h1 : ∀ r ∈ intBlocks,
                    phaseVal ((T α).phase {r}) (bits n m) = cInt α r * walshChar (wInt α r) (bits n m) := by
                  intro r hr
                  have hUin : ({r} : Finset (Fin b)) ∈ intK.toList := Finset.mem_toList.mpr (Finset.mem_filter.mpr
                    ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), by simp [hk_eq1],
                      fun r' hr' => by rw [Finset.mem_singleton.mp hr']; exact (Finset.mem_filter.mp hr).2⟩)
                  simp only [cInt, wInt, dif_pos hα, dif_pos hr]
                  exact (Classical.choose_spec (Classical.choose_spec (((hval₁ α hα).2 {r} hUin).2 hk_eq1).2)).2.1 (bits n m)
                rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib]; congr 1
                have hwalsh_prod : ∀ (F : Finset (Fin b)) (w : Fin b → Word n) (x : Word n),
                    ∏ r ∈ F, walshChar (w r) x = walshChar (∑ r ∈ F, w r) x := by
                  intro F w x
                  induction F using Finset.induction_on with
                  | empty => simp [walshChar, dotF2]
                  | insert a F ha ih =>
                    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih]
                    unfold walshChar dotF2
                    have hadd : (∑ i : Fin n, (w a + ∑ r ∈ F, w r) i * x i) =
                        (∑ i : Fin n, w a i * x i) + (∑ i : Fin n, (∑ r ∈ F, w r) i * x i) := by
                      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => by simp [add_mul]
                    rw [hadd]
                    generalize (∑ i : Fin n, w a i * x i) = s1
                    generalize (∑ i : Fin n, (∑ r ∈ F, w r) i * x i) = s2
                    first | exact zmod2_sign_mul s1 s2 | (fin_cases s1 <;> fin_cases s2 <;> simp [Fin.ext_iff] <;> norm_num [Fin.ext_iff])
                exact hwalsh_prod intBlocks (wInt α) (bits n m)
              rw [hprod_w]
              have hsplit_wm : walshChar wTot (bits n m) = walshChar endMask (bits n m) * midWalsh S' m := by
                have hmid_eq : midWalsh S' m = walshChar (fun i : Fin n =>
                    if 8 * n / 25 ≤ i.val ∧ i.val < 17 * n / 25 then wTot i else 0) (bits n m) := by
                  unfold midWalsh walshChar dotF2
                  have hpar : (S'.filter (fun t => m.testBit t)).card % 2 =
                      (∑ i : Fin n, (if 8 * n / 25 ≤ i.val ∧ i.val < 17 * n / 25 then wTot i else 0) * bits n m i).val := by
                    have hcast : (((S'.filter (fun t => m.testBit t)).card : ℕ) : ZMod 2) =
                        ∑ i : Fin n, (if 8 * n / 25 ≤ i.val ∧ i.val < 17 * n / 25 then wTot i else 0) * bits n m i := by
                      rw [Finset.card_eq_sum_ones, Nat.cast_sum]
                      rw [← Finset.sum_subset (s₁ := Finset.univ.filter (fun i : Fin n =>
                        8 * n / 25 ≤ i.val ∧ i.val < 17 * n / 25 ∧ wTot i ≠ 0 ∧ m.testBit i.val)) (Finset.subset_univ _)]
                      · refine Finset.sum_bij (fun t ht => ⟨t, by
                            have := (Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1).2; omega⟩) ?_ ?_ ?_ ?_
                        · intro t ht
                          have hm1 := Finset.mem_filter.mp ht
                          have hm0 := Finset.mem_filter.mp hm1.1
                          have hlt : t < n := by have := (Finset.mem_Ico.mp hm0.1).2; omega
                          rw [dif_pos hlt] at hm0
                          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Ico.mp hm0.1).1,
                            (Finset.mem_Ico.mp hm0.1).2, hm0.2, hm1.2⟩
                        · intro t₁ _ t₂ _ heq; exact congr_arg Fin.val heq
                        · intro i hi
                          have hm1 := Finset.mem_filter.mp hi
                          refine ⟨i.val, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hm1.2.1, hm1.2.2.1⟩, ?_⟩, hm1.2.2.2.2⟩, rfl⟩
                          rw [dif_pos i.isLt]; exact hm1.2.2.2.1
                        · intro t ht
                          have hm1 := Finset.mem_filter.mp ht
                          have hm0 := Finset.mem_filter.mp hm1.1
                          have hlt : t < n := by have := (Finset.mem_Ico.mp hm0.1).2; omega
                          rw [dif_pos hlt] at hm0
                          have hw1 : wTot ⟨t, hlt⟩ = 1 := by
                            generalize hw_eq : wTot ⟨t, hlt⟩ = z
                            fin_cases z
                            · exact absurd hw_eq hm0.2
                            · rfl
                          simp [bits, (Finset.mem_Ico.mp hm0.1).1, (Finset.mem_Ico.mp hm0.1).2, hw1, hm1.2]
                      · intro i _ hnot
                        by_cases hrg : 8 * n / 25 ≤ i.val ∧ i.val < 17 * n / 25
                        · by_cases hw : wTot i = 0
                          · simp [hrg, hw]
                          · have htb : m.testBit i.val = false := by
                              by_contra hne
                              have ht : m.testBit i.val = true := Bool.eq_true_of_not_eq_false hne
                              exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrg.1, hrg.2, hw, ht⟩)
                            simp [bits, hrg, htb]
                        · simp [hrg]
                    rw [← hcast, ZMod.val_natCast]
                  have h1 : ((-1 : ℂ) ^ (S'.filter (fun t => m.testBit t)).card) =
                      if (S'.filter (fun t => m.testBit t)).card % 2 = 0 then 1 else -1 := by
                    by_cases hp : (S'.filter (fun t => m.testBit t)).card % 2 = 0
                    · rw [if_pos hp, show (S'.filter (fun t => m.testBit t)).card =
                        2 * ((S'.filter (fun t => m.testBit t)).card / 2) by omega, pow_mul]; norm_num
                    · rw [if_neg hp, show (S'.filter (fun t => m.testBit t)).card =
                        2 * ((S'.filter (fun t => m.testBit t)).card / 2) + 1 by omega, pow_succ, pow_mul]; norm_num
                  rw [h1, hpar]
                  generalize (∑ i : Fin n, (if 8 * n / 25 ≤ i.val ∧ i.val < 17 * n / 25 then wTot i else 0) * bits n m i) = z
                  simp only [ZMod.val_eq_zero]
                rw [hmid_eq]
                have hadd : wTot = endMask + fun i : Fin n =>
                    if 8 * n / 25 ≤ i.val ∧ i.val < 17 * n / 25 then wTot i else 0 := by
                  ext i; dsimp only [endMask, Pi.add_apply]; split_ifs <;> simp
                conv_lhs => rw [hadd]
                exact walshChar_add_q _ _ _
              rw [hsplit_wm]; ring
        · intro m hm hodd hlab
          have hm' : m < 2 ^ n := Finset.mem_range.mp hm
          have hk_idx : (⟨d - (s + 1), by omega⟩ : Fin (d + 1)) =
              ⟨k - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
          have hlab' : label n (eCol ⟨k - 1, by omega⟩) m = z_fine := by first | exact hlab | (rw [← hk_idx]; exact hlab) | rw [← hk_idx]
          have hlab_c : label n (eCol ⟨k, by omega⟩) m = z_coarse := by
            rw [← hprojLabel_eq (m := m) hl_le hln, hlab']; try rfl
          rw [heval₁ m hm hodd hlab_c]
          refine Finset.sum_congr rfl fun α hα => ?_
          have hTval := (hval₁ α hα).1
          unfold evalProdTerm T_term prodColConst
          have hprod_all : (∏ V : Finset (Fin b), phaseVal ((T α).phase V) (bits n m)) =
              (∏ r ∈ colBlocks, phaseVal ((T α).phase {r}) (bits n m)) *
              (∏ r ∈ intBlocks, phaseVal ((T α).phase {r}) (bits n m)) := by
            rw [← Finset.prod_subset (s₁ := Finset.univ.filter (fun V : Finset (Fin b) => V.card = 1))
              (Finset.subset_univ _)]
            · have hbij : ∏ V ∈ Finset.univ.filter (fun V : Finset (Fin b) => V.card = 1),
                  phaseVal ((T α).phase V) (bits n m) =
                  ∏ r : Fin b, phaseVal ((T α).phase {r}) (bits n m) := by
                symm; refine Finset.prod_bij (fun r _ => {r}) ?_ ?_ ?_ ?_
                · intro r _; simp
                · intro r₁ _ r₂ _ heq; exact Finset.singleton_injective heq
                · intro V hV; obtain ⟨r, rfl⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp hV).2
                  exact ⟨r, Finset.mem_univ _, rfl⟩
                · intro _ _; rfl
              rw [hbij]
              have hunion : (Finset.univ : Finset (Fin b)) = colBlocks ∪ intBlocks := by
                ext r; simp only [colBlocks, intBlocks, Finset.mem_univ, Finset.mem_union,
                  Finset.mem_filter, true_and]; exact iff_of_true trivial (Classical.em _).symm
              have hdisj : Disjoint colBlocks intBlocks := by
                rw [Finset.disjoint_left]; intro r h1 h2
                exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
              rw [hunion, Finset.prod_union hdisj]
            · intro V _ hnot
              have hne1 : V.card ≠ 1 := fun h1 => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
              have hV' : V = ∅ ∨ 1 < V.card := by
                rcases Nat.eq_zero_or_pos V.card with h0 | hpos
                · exact Or.inl (Finset.card_eq_zero.mp h0)
                · exact Or.inr (by omega)
              have hph0 := hTval.2.2.2 V (by
                rcases hV' with rfl | hgt
                · exact Or.inl rfl
                · exact Or.inr (by omega)) (bits n m)
              unfold phaseVal; rw [hph0]; simp
          have hcol_eq : (∏ r ∈ colBlocks, phaseVal ((T α).phase {r}) cw) =
              (∏ r ∈ colBlocks, phaseVal ((T α).phase {r}) (bits n m)) := by
            refine Finset.prod_congr rfl fun r hr => ?_
            unfold phaseVal
            rw [hTval.2.1 {r} cw, hTval.2.1 {r} (bits n m)]; congr 1; congr 1; congr 1
            rw [hbits_split m hm' (by rw [← hk_idx]; exact hlab)]
            ext i; unfold keepBlockSet; simp only [Pi.add_apply]
            by_cases hri : ∃ j ∈ ({r} : Finset (Fin b)), lo j ≤ i.val ∧ i.val < hi j
            · rw [if_pos hri, if_pos hri]
              obtain ⟨j, hj, h1, h2⟩ := hri; rw [Finset.mem_singleton.mp hj] at h1 h2
              have hnot_int : ¬ ∃ j' ∈ intBlocks, lo j' ≤ i.val ∧ i.val < hi j' := by
                rintro ⟨j', hj', h1', h2'⟩
                exact (Finset.mem_filter.mp hr).2 (((hpart i).unique ⟨h1', h2'⟩ ⟨h1, h2⟩) ▸ (Finset.mem_filter.mp hj').2)
              rw [if_neg hnot_int, if_pos ⟨r, hr, h1, h2⟩, zero_add]
            · rw [if_neg hri, if_neg hri]
          have hprod_int : (∏ V : Finset (Fin b),
              phaseVal (if ∃ r ∈ intBlocks, V = {r} then (T α).phase V else 0) (bits n m)) =
              ∏ r ∈ intBlocks, phaseVal ((T α).phase {r}) (bits n m) := by
            rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun V => ∃ r ∈ intBlocks, V = {r})]
            have h2 : (∏ V ∈ Finset.univ.filter (fun V => ¬ ∃ r ∈ intBlocks, V = {r}),
                phaseVal (if ∃ r ∈ intBlocks, V = {r} then (T α).phase V else 0) (bits n m)) = 1 :=
              Finset.prod_eq_one fun V hV => by rw [if_neg (Finset.mem_filter.mp hV).2]; simp [phaseVal]
            rw [h2, mul_one]; symm
            refine Finset.prod_bij (fun r _ => {r}) ?_ ?_ ?_ ?_
            · intro r hr; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, r, hr, rfl⟩
            · intro r₁ _ r₂ _ heq; exact Finset.singleton_injective heq
            · intro V hV; obtain ⟨r, hr, rfl⟩ := (Finset.mem_filter.mp hV).2; exact ⟨r, hr, rfl⟩
            · intro r hr; rw [if_pos ⟨r, hr, rfl⟩]
          rw [hprod_all, ← hcol_eq, hprod_int, mul_assoc]
  obtain ⟨pos_f, E_term, hpos_f_le, hE_term_err, hE_term_rep⟩ := hdescent_stage 0 (Nat.zero_le d)
  have hpos_f_le_Ttot : pos_f ≤ Ttot := by
    unfold Ttot totalTests
    have h2b : 2 ^ b ≤ 2 ^ b0 := Nat.pow_le_pow_right (by norm_num) hb_le
    calc pos_f ≤ d * (d + 1) * 2 ^ b := by simpa using hpos_f_le
      _ ≤ (d + 1) * (d + 2) * 2 ^ b0 := by gcongr <;> omega
  have hhigh_le :
      ‖(∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U ∧ m % 2 = 1),
          ((weightDn m : ℝ) : ℂ) * (f_orig m - E_term m)) / (2 : ℂ) ^ n‖ ≤
        Real.exp (-B) := by
    calc _ ≤ (pos_f : ℝ) * (Real.exp (-B) / ((Ttot : ℝ) + 1)) := hE_term_err
      _ = ((pos_f : ℝ) / ((Ttot : ℝ) + 1)) * Real.exp (-B) := by ring
      _ ≤ 1 * Real.exp (-B) := by
          apply mul_le_mul_of_nonneg_right _ (le_of_lt (Real.exp_pos _))
          rw [div_le_one (by positivity)]; exact_mod_cast (show pos_f ≤ Ttot + 1 by omega)
      _ = Real.exp (-B) := one_mul _
  have hterm_odd_bound :
      ‖(∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U ∧ m % 2 = 1),
          ((weightDn m : ℝ) : ℂ) * E_term m) / (2 : ℂ) ^ n‖ ≤
        ((C_gap_nat : ℝ) + 1) * Real.exp (-(Z n / (2 * (E_eta : ℝ)))) := by
    set k₀ := 8 * n / 25
    set u₀ := 17 * n / 25
    set l₀ := eCol ⟨0, Nat.zero_lt_succ d⟩
    set K_card := Nat.floor ((Wterm : ℝ) * B)
    have hl₀_gap : (l₀ : ℝ) ≤ a_gap * (n : ℝ) := by
      have hA0 : (2 : ℝ) / a_gap ≤ (collarRecip W_samp A_gap d 0 : ℝ) := by
        have h1 : 2 * A_gap + 1 ≤ collarRecip W_samp A_gap d 0 := by unfold collarRecip; exact le_max_right _ _
        have h2 : (A_gap : ℝ) ≤ (collarRecip W_samp A_gap d 0 : ℝ) := by exact_mod_cast (show A_gap ≤ collarRecip W_samp A_gap d 0 by omega)
        linarith
      have hdiv : (l₀ : ℝ) ≤ (n : ℝ) / (collarRecip W_samp A_gap d 0 : ℝ) := by
        dsimp only [l₀, eCol]; exact Nat.cast_div_le
      have hpos_col : (0 : ℝ) < (collarRecip W_samp A_gap d 0 : ℝ) := by have := hcol_ge10 0; positivity
      have hle2 : (n : ℝ) / (collarRecip W_samp A_gap d 0 : ℝ) ≤ a_gap * (n : ℝ) / 2 := by
        rw [div_le_iff₀ hpos_col]
        have h1 : (2 : ℝ) ≤ a_gap * (collarRecip W_samp A_gap d 0 : ℝ) := by
          rwa [div_le_iff₀ ha_gap, mul_comm] at hA0
        calc (n : ℝ) = (n : ℝ) / 2 * 2 := by ring
          _ ≤ (n : ℝ) / 2 * (a_gap * (collarRecip W_samp A_gap d 0 : ℝ)) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = a_gap * (n : ℝ) / 2 * (collarRecip W_samp A_gap d 0 : ℝ) := by ring
      linarith
    have hl₀_half : 2 * l₀ ≤ n := heCol_half ⟨0, Nat.zero_lt_succ d⟩
    let E_full : ℕ → ℂ := fun m =>
      if hm : m < 2 ^ n then
        let z := label n l₀ m
        if hz : z ∈ cells n l₀ then
          let terms := Classical.choose (hE_term_rep z hz)
          let T := Classical.choose (Classical.choose_spec (hE_term_rep z hz))
          ∑ α ∈ terms, evalProdTerm (T α) (bits n m)
        else 0
      else 0
    have hE_full_eq_odd : ∀ m ∈ range (2 ^ n), m % 2 = 1 → E_term m = E_full m := by
      intro m hm hodd
      have hm' : m < 2 ^ n := Finset.mem_range.mp hm
      set z := label n l₀ m
      have hz : z ∈ cells n l₀ :=
        Finset.mem_image_of_mem _ hm
      dsimp only [E_full]; rw [dif_pos hm', dif_pos hz]
      exact (Classical.choose_spec (Classical.choose_spec (hE_term_rep z hz))).2.2 m hm hodd rfl
    have hE_full_norm : ∀ m, ‖E_full m‖ ≤ Real.exp ((Mterm : ℝ) * B) := by
      intro m; dsimp only [E_full]
      split_ifs with hm hz
      · set terms := Classical.choose (hE_term_rep (label n l₀ m) hz)
        set T := Classical.choose (Classical.choose_spec (hE_term_rep (label n l₀ m) hz))
        have hsp := Classical.choose_spec (Classical.choose_spec (hE_term_rep (label n l₀ m) hz))
        have hm_le : massBudget Mbox pos_f ≤ Mterm := by
          have hm_mono : ∀ a b, a ≤ b → massBudget Mbox a ≤ massBudget Mbox b := by
            intro a b hab; induction hab with
            | refl => exact le_rfl
            | @step c _ ih => simp only [massBudget]; omega
          exact hm_mono pos_f Ttot hpos_f_le_Ttot
        calc ‖∑ α ∈ terms, evalProdTerm (T α) (bits n m)‖
            ≤ ∑ α ∈ terms, ‖(T α).coeff‖ := by
              refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun α _ => ?_)
              unfold evalProdTerm; rw [norm_mul, norm_prod]; simp [norm_phaseVal]
          _ ≤ Real.exp ((massBudget Mbox pos_f : ℝ) * B) := hsp.1
          _ ≤ Real.exp ((Mterm : ℝ) * B) :=
              Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast hm_le) (le_of_lt hB_pos))
      · simp; positivity
      · simp; positivity
    have hsplit_full :
        (∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U ∧ m % 2 = 1),
          ((weightDn m : ℝ) : ℂ) * E_term m) / (2 : ℂ) ^ n =
        (∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U),
          ((weightDn m : ℝ) : ℂ) * E_full m) / (2 : ℂ) ^ n -
        (∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U ∧ m % 2 = 0),
          ((weightDn m : ℝ) : ℂ) * E_full m) / (2 : ℂ) ^ n := by
      rw [← sub_div]; congr 1; rw [eq_sub_iff_add_eq]
      have hcongr : ∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U ∧ m % 2 = 1),
            ((weightDn m : ℝ) : ℂ) * E_term m =
          ∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U ∧ m % 2 = 1),
            ((weightDn m : ℝ) : ℂ) * E_full m :=
        Finset.sum_congr rfl fun m hm => by
          rw [hE_full_eq_odd m (Finset.mem_filter.mp hm).1 (Finset.mem_filter.mp hm).2.2.2]
      rw [hcongr, add_comm, ← Finset.sum_union]
      · congr 1; ext m; simp only [Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨h1, h2, h3, _⟩ | ⟨h1, h2, h3, _⟩) <;> exact ⟨h1, h2, h3⟩
        · rintro ⟨h1, h2, h3⟩; by_cases h : m % 2 = 0
          · exact Or.inl ⟨h1, h2, h3, h⟩
          · exact Or.inr ⟨h1, h2, h3, by omega⟩
      · rw [Finset.disjoint_left]; intro m h1 h2; simp only [Finset.mem_filter] at h1 h2; omega
    have heven_full :
        ‖(∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U ∧ m % 2 = 0),
            ((weightDn m : ℝ) : ℂ) * E_full m) / (2 : ℂ) ^ n‖ ≤
          Real.exp (-(Z n / (2 * (E_eta : ℝ)))) := by
      set M_sc := Real.exp ((Mterm : ℝ) * B)
      have hM_pos : 0 < M_sc := Real.exp_pos _
      have hsc := even_part_bound (n := n) L U (fun m => (M_sc : ℂ)⁻¹ * E_full m) (fun m => by
        rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hM_pos)]
        exact (inv_mul_le_iff₀ hM_pos).mpr (by simpa using hE_full_norm m))
      have hrew : ‖(∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U ∧ m % 2 = 0),
            ((weightDn m : ℝ) : ℂ) * E_full m) / (2 : ℂ) ^ n‖ =
          M_sc * ‖(∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U ∧ m % 2 = 0),
            ((weightDn m : ℝ) : ℂ) * ((M_sc : ℂ)⁻¹ * E_full m)) / (2 : ℂ) ^ n‖ := by
        rw [← Real.norm_of_nonneg (le_of_lt hM_pos), ← Complex.norm_real, ← norm_mul,
          mul_div_assoc', Finset.mul_sum]
        congr 1; congr 1; refine Finset.sum_congr rfl fun m _ => ?_
        have hne : (M_sc : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hM_pos)
        have hnorm : ((‖(M_sc : ℂ)‖ : ℝ) : ℂ) = (M_sc : ℂ) := by
          rw [Complex.norm_real, Real.norm_of_nonneg hM_pos.le]
        try simp only [hnorm]
        field_simp [hne]
      rw [hrew]
      have h1 : M_sc * ((n : ℝ) / (2 : ℝ) ^ n) ≤ Real.exp (-(Z n / (2 * (E_eta : ℝ)))) := by
        have hZ_le : Z n ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
          unfold Z; exact div_le_self (by positivity) (Real.one_le_rpow hlog_ge1 (by norm_num))
        have hB_le : B ≤ (n : ℝ) ^ (1 / 4 : ℝ) :=
          le_trans (div_le_self (le_of_lt (Z_pos hn1)) (by exact_mod_cast (show 1 ≤ E_eta by omega))) hZ_le
        have hMtB : ((Mterm : ℝ) + 1) * B ≤ (n : ℝ) / 4 := by
          have hMt_R : (Mterm : ℝ) + 1 ≤ (R : ℝ) := by
            have : Mterm + 1 ≤ R := by
              have hE : 1 ≤ E_eta := by dsimp only [E_eta]; omega
              have hMt : Mterm = massBudget (boxScaleBound K_box W_samp A_gap d) (totalTests W_samp A_gap d) := rfl
              dsimp only [R, descentBase]
              refine le_trans ?_ (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by norm_num) hE))
              omega
            exact_mod_cast this
          have h4R : 4 * (R : ℝ) ≤ (n : ℝ) ^ (3 / 4 : ℝ) := by
            have hR16 : (R : ℝ) ^ 16 ≤ (n : ℝ) := by exact_mod_cast hn_large
            have hR12 : (R : ℝ) ^ 12 ≤ (n : ℝ) ^ (3 / 4 : ℝ) := by
              calc (R : ℝ) ^ 12 = ((R : ℝ) ^ (16 : ℕ)) ^ (3 / 4 : ℝ) := by
                    rw [← Real.rpow_natCast ((R : ℝ)) 16, ← Real.rpow_mul (by positivity)]; norm_num
                _ ≤ (n : ℝ) ^ (3 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) hR16 (by norm_num)
            have hR4 : (4 : ℝ) ≤ (R : ℝ) := by
              have : (2 ^ 18 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR_ge
              linarith
            have hR1 : (1 : ℝ) ≤ (R : ℝ) := by linarith
            calc 4 * (R : ℝ) ≤ (R : ℝ) * (R : ℝ) := mul_le_mul_of_nonneg_right hR4 (by linarith)
              _ = (R : ℝ) ^ 2 := by ring
              _ ≤ (R : ℝ) ^ 12 := pow_le_pow_right₀ hR1 (by norm_num)
              _ ≤ (n : ℝ) ^ (3 / 4 : ℝ) := hR12
          have : 4 * (((Mterm : ℝ) + 1) * B) ≤ (n : ℝ) := by
            calc 4 * (((Mterm : ℝ) + 1) * B) = (4 * ((Mterm : ℝ) + 1)) * B := by ring
              _ ≤ (4 * (R : ℝ)) * (n : ℝ) ^ (1 / 4 : ℝ) :=
                  mul_le_mul (by linarith) hB_le (le_of_lt hB_pos) (by positivity)
              _ ≤ (n : ℝ) ^ (3 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) :=
                  mul_le_mul_of_nonneg_right h4R (by positivity)
              _ = (n : ℝ) := by rw [← Real.rpow_add (by positivity)]; norm_num
          linarith
        have h2n : (n : ℝ) / (2 : ℝ) ^ n ≤ Real.exp (-(n : ℝ) / 4) := by
          rw [div_le_iff₀ (by positivity)]
          have h1' : (n : ℝ) ≤ Real.exp ((n : ℝ) / 4) := by
            have hn' : (2 ^ 18 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge218
            exact q_le_exp_quarter (by linarith)
          have h2' : Real.exp ((n : ℝ) / 2) ≤ (2 : ℝ) ^ n := by
            exact q_exp_half_le_two_pow n
          calc (n : ℝ) ≤ Real.exp ((n : ℝ) / 4) := h1'
            _ = Real.exp (-(n : ℝ) / 4) * Real.exp ((n : ℝ) / 2) := by
                rw [← Real.exp_add]; congr 1; ring
            _ ≤ Real.exp (-(n : ℝ) / 4) * (2 : ℝ) ^ n :=
                mul_le_mul_of_nonneg_left h2' (le_of_lt (Real.exp_pos _))
        calc M_sc * ((n : ℝ) / (2 : ℝ) ^ n)
            ≤ Real.exp ((Mterm : ℝ) * B) * Real.exp (-(n : ℝ) / 4) :=
              mul_le_mul_of_nonneg_left h2n (le_of_lt hM_pos)
          _ = Real.exp ((Mterm : ℝ) * B - (n : ℝ) / 4) := by rw [← Real.exp_add]; ring_nf
          _ ≤ Real.exp (-B) := Real.exp_le_exp.mpr (by linarith)
          _ ≤ Real.exp (-(Z n / (2 * (E_eta : ℝ)))) := by
              have hB2 : Z n / (2 * (E_eta : ℝ)) = B / 2 := by dsimp only [B]; ring
              exact Real.exp_le_exp.mpr (by rw [hB2]; linarith [hB_pos])
      exact le_trans (mul_le_mul_of_nonneg_left hsc (le_of_lt hM_pos)) h1
    have hfull_bound :
        ‖(∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U),
            ((weightDn m : ℝ) : ℂ) * E_full m) / (2 : ℂ) ^ n‖ ≤
          (C_gap_nat : ℝ) * Real.exp (-(Z n / (2 * (E_eta : ℝ)))) := by
      let maskSet : Finset (Finset ℕ) :=
        (Finset.Ico k₀ u₀).powerset.filter (fun S' => S'.card ≤ K_card)
      let cellTerm (z : Label) (S' : Finset ℕ) (m : ℕ) : ℂ :=
        if hz : z ∈ cells n l₀ then
          let terms := Classical.choose (hE_term_rep z hz)
          have hsp := Classical.choose_spec (Classical.choose_spec (hE_term_rep z hz))
          ∑ α ∈ terms,
            if hα : α ∈ terms then
              let hterm := (hsp.2.1 α hα).2 rfl
              let c_α := Classical.choose hterm
              let endMask := Classical.choose (Classical.choose_spec hterm)
              let S_α := Classical.choose (Classical.choose_spec (Classical.choose_spec hterm))
              if S_α = S' then c_α * walshChar endMask (bits n m) else 0
            else 0
        else 0
      have hfourier : ∀ S' ∈ maskSet,
          ∃ a_S : ℕ → ℂ,
            (∑ j ∈ range (2 ^ u₀), ‖a_S j‖ ≤ ((2 * u₀ : ℝ)) ^ S'.card) ∧
            (∀ m : ℕ, midWalsh S' m = ∑ j ∈ range (2 ^ u₀), a_S j * eC (((j : ℝ) * (m : ℝ)) / (2 : ℝ) ^ u₀)) := by
        intro S' hS'
        apply midWalsh_fourier_expansion S'
        intro r hr
        exact (Finset.mem_Ico.mp ((Finset.mem_powerset.mp (Finset.mem_filter.mp hS').1) hr)).2
      have hE_full_decomp : ∀ m < 2 ^ n,
          E_full m = ∑ S' ∈ maskSet,
            if hS' : S' ∈ maskSet then
              ∑ j ∈ range (2 ^ u₀),
                Classical.choose (hfourier S' hS') j *
                  cellTerm (label n l₀ m) S' m *
                  eC (((j : ℝ) * (m : ℝ)) / (2 : ℝ) ^ u₀)
            else 0 := by
        intro m hm'
        set z := label n l₀ m
        have hz : z ∈ cells n l₀ :=
          Finset.mem_image_of_mem _ (Finset.mem_range.mpr hm')
        dsimp only [E_full]; rw [dif_pos hm', dif_pos hz]
        set terms := Classical.choose (hE_term_rep z hz)
        have hsp := Classical.choose_spec (Classical.choose_spec (hE_term_rep z hz))
        have h1 : ∀ S' ∈ maskSet,
            (if hS' : S' ∈ maskSet then
              ∑ j ∈ range (2 ^ u₀),
                Classical.choose (hfourier S' hS') j *
                  cellTerm z S' m *
                  eC (((j : ℝ) * (m : ℝ)) / (2 : ℝ) ^ u₀)
            else 0) = cellTerm z S' m * midWalsh S' m := by
          intro S' hS'; rw [dif_pos hS', (Classical.choose_spec (hfourier S' hS')).2 m, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [Finset.sum_congr rfl h1]
        have h2 : ∑ S' ∈ maskSet, cellTerm z S' m * midWalsh S' m =
            ∑ α ∈ terms,
              if hα : α ∈ terms then
                let hterm := (hsp.2.1 α hα).2 rfl
                let c_α := Classical.choose hterm
                let endMask := Classical.choose (Classical.choose_spec hterm)
                let S_α := Classical.choose (Classical.choose_spec (Classical.choose_spec hterm))
                c_α * walshChar endMask (bits n m) * midWalsh S_α m
              else 0 := by
          have hexp_ct : ∀ S' ∈ maskSet, cellTerm z S' m * midWalsh S' m =
              ∑ α ∈ terms,
                if hα : α ∈ terms then
                  let hterm := (hsp.2.1 α hα).2 rfl
                  let c_α := Classical.choose hterm
                  let endMask := Classical.choose (Classical.choose_spec hterm)
                  let S_α := Classical.choose (Classical.choose_spec (Classical.choose_spec hterm))
                  if S_α = S' then c_α * walshChar endMask (bits n m) * midWalsh S' m else 0
                else 0 := by
            intro S' _; dsimp only [cellTerm]; rw [dif_pos hz, Finset.sum_mul]
            refine Finset.sum_congr rfl fun α _ => by split_ifs <;> ring
          rw [Finset.sum_congr rfl hexp_ct, Finset.sum_comm]
          refine Finset.sum_congr rfl fun α hα => ?_; rw [dif_pos hα]
          let hterm := (hsp.2.1 α hα).2 rfl
          let S_α := Classical.choose (Classical.choose_spec (Classical.choose_spec hterm))
          have hS_sp := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hterm))
          have hS_mem : S_α ∈ maskSet :=
            Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hS_sp.2.2.1, Nat.le_floor hS_sp.2.2.2.1⟩
          rw [Finset.sum_eq_single S_α]
          · dsimp only [cellTerm, S_α, hterm]; rw [dif_pos hα, if_pos rfl]
          · intro S' _ hne; dsimp only [cellTerm, S_α, hterm]; rw [dif_pos hα, if_neg (Ne.symm hne)]
          · intro hnot; exact absurd hS_mem hnot
        rw [h2]; refine Finset.sum_congr rfl fun α hα => ?_; rw [dif_pos hα]
        exact (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec ((hsp.2.1 α hα).2 rfl)))).2.2.2.2.2 m hm'
      have hterm_Sj : ∀ S' ∈ maskSet, ∀ j ∈ range (2 ^ u₀),
          ‖(∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U),
              ((weightDn m : ℝ) : ℂ) * cellTerm (label n l₀ m) S' m *
                eC (((j : ℝ) * (m : ℝ)) / (2 : ℝ) ^ u₀)) / (2 : ℂ) ^ n‖ ≤
            Real.exp ((Mterm : ℝ) * B) * (C_gap * Real.exp (-c_gap * gapY n)) := by
        intro S' _ j _
        let ι_fn (z : Label) : Finset ℕ :=
          if hz : z ∈ cells n l₀ then Classical.choose (hE_term_rep z hz) else ∅
        let c_fn (z : Label) (α : ℕ) : ℂ :=
          if hz : z ∈ cells n l₀ then
            let terms := Classical.choose (hE_term_rep z hz)
            have hsp := Classical.choose_spec (Classical.choose_spec (hE_term_rep z hz))
            if hα : α ∈ terms then
              let hterm := (hsp.2.1 α hα).2 rfl
              let S_α := Classical.choose (Classical.choose_spec (Classical.choose_spec hterm))
              if S_α = S' then Classical.choose hterm else 0
            else 0
          else 0
        let v_fn (z : Label) (α : ℕ) : ℂ :=
          if hz : z ∈ cells n l₀ then
            let terms := Classical.choose (hE_term_rep z hz)
            have hsp := Classical.choose_spec (Classical.choose_spec (hE_term_rep z hz))
            if hα : α ∈ terms then
              let hterm := (hsp.2.1 α hα).2 rfl
              let endMask := Classical.choose (Classical.choose_spec hterm)
              (∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U ∧ label n l₀ m = z),
                ((weightDn m : ℝ) : ℂ) * walshChar endMask (bits n m) *
                  eC (((j : ℝ) * (m : ℝ)) / (2 : ℝ) ^ u₀)) / (2 : ℂ) ^ n
            else 0
          else 0
        have hrew : (∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U),
              ((weightDn m : ℝ) : ℂ) * cellTerm (label n l₀ m) S' m *
                eC (((j : ℝ) * (m : ℝ)) / (2 : ℝ) ^ u₀)) / (2 : ℂ) ^ n =
            ∑ z ∈ cells n l₀, ∑ α ∈ ι_fn z, c_fn z α * v_fn z α := by
          have hpart_m : (∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U),
                ((weightDn m : ℝ) : ℂ) * cellTerm (label n l₀ m) S' m *
                  eC (((j : ℝ) * (m : ℝ)) / (2 : ℝ) ^ u₀)) =
              ∑ z ∈ cells n l₀, ∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U ∧ label n l₀ m = z),
                ((weightDn m : ℝ) : ℂ) * cellTerm z S' m *
                  eC (((j : ℝ) * (m : ℝ)) / (2 : ℝ) ^ u₀) := by
            rw [← Finset.sum_fiberwise_of_maps_to (g := label n l₀) (t := cells n l₀)]
            · refine Finset.sum_congr rfl fun z _ => ?_
              have hfilt : ((range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U)).filter (fun m => label n l₀ m = z) =
                  (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U ∧ label n l₀ m = z) := by ext m; simp [and_assoc]
              rw [hfilt]; refine Finset.sum_congr rfl fun m hm => by rw [(Finset.mem_filter.mp hm).2.2.2]
            · intro m hm
              exact Finset.mem_image_of_mem _ (Finset.mem_filter.mp hm).1
          rw [hpart_m, Finset.sum_div]
          refine Finset.sum_congr rfl fun z hz => ?_
          dsimp only [ι_fn, c_fn, v_fn, cellTerm]; simp_rw [dif_pos hz]
          set terms := Classical.choose (hE_term_rep z hz)
          have hsp := Classical.choose_spec (Classical.choose_spec (hE_term_rep z hz))
          rw [Finset.sum_div]
          have h1 : ∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U ∧ label n l₀ m = z),
                (((weightDn m : ℝ) : ℂ) *
                  (∑ α ∈ terms,
                    if hα : α ∈ terms then
                      let hterm := (hsp.2.1 α hα).2 rfl
                      let c_α := Classical.choose hterm
                      let endMask := Classical.choose (Classical.choose_spec hterm)
                      let S_α := Classical.choose (Classical.choose_spec (Classical.choose_spec hterm))
                      if S_α = S' then c_α * walshChar endMask (bits n m) else 0
                    else 0) * eC (((j : ℝ) * (m : ℝ)) / (2 : ℝ) ^ u₀)) / (2 : ℂ) ^ n =
              ∑ α ∈ terms,
                if hα : α ∈ terms then
                  let hterm := (hsp.2.1 α hα).2 rfl
                  let c_α := Classical.choose hterm
                  let endMask := Classical.choose (Classical.choose_spec hterm)
                  let S_α := Classical.choose (Classical.choose_spec (Classical.choose_spec hterm))
                  (if S_α = S' then c_α else 0) *
                    ((∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U ∧ label n l₀ m = z),
                      ((weightDn m : ℝ) : ℂ) * walshChar endMask (bits n m) *
                        eC (((j : ℝ) * (m : ℝ)) / (2 : ℝ) ^ u₀)) / (2 : ℂ) ^ n)
                else 0 := by
            simp_rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun α hα => ?_
            simp only [dif_pos hα, Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ => ?_
            split_ifs <;> ring
          clear h1
          simp_rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun α hα => ?_
          simp only [dif_pos hα, Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => ?_
          split_ifs <;> ring
        rw [hrew]
        apply norm_sum_l1_le_of_uniform (Z_set := cells n l₀) (ι := ι_fn) (c := c_fn) (A := v_fn)
          (M := Real.exp ((Mterm : ℝ) * B)) (ε := C_gap * Real.exp (-c_gap * gapY n))
          (Real.exp_pos _) (by positivity)
        · intro z hz; dsimp only [ι_fn]; rw [dif_pos hz]
          set terms := Classical.choose (hE_term_rep z hz)
          set T := Classical.choose (Classical.choose_spec (hE_term_rep z hz))
          have hsp := Classical.choose_spec (Classical.choose_spec (hE_term_rep z hz))
          have hm_le : massBudget Mbox pos_f ≤ Mterm := by
            have hm_mono : ∀ a b, a ≤ b → massBudget Mbox a ≤ massBudget Mbox b := by
              intro a b hab; induction hab with
              | refl => exact le_rfl
              | @step c _ ih => simp only [massBudget]; omega
            exact hm_mono pos_f Ttot hpos_f_le_Ttot
          calc ∑ α ∈ terms, ‖c_fn z α‖
              ≤ ∑ α ∈ terms, ‖(T α).coeff‖ := by
                refine Finset.sum_le_sum fun α hα => ?_
                dsimp only [c_fn]; rw [dif_pos hz, dif_pos hα]; split_ifs
                · exact le_of_eq (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec ((hsp.2.1 α hα).2 rfl)))).1
                · simp
            _ ≤ Real.exp ((massBudget Mbox pos_f : ℝ) * B) := hsp.1
            _ ≤ Real.exp ((Mterm : ℝ) * B) :=
                Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast hm_le) (le_of_lt hB_pos))
        · intro sc α_ch hsc hα_ch
          let mask_ch : Label → Word n := fun z =>
            if hz : z ∈ cells n l₀ then
              let terms := Classical.choose (hE_term_rep z hz)
              have hsp := Classical.choose_spec (Classical.choose_spec (hE_term_rep z hz))
              if hα : α_ch z ∈ terms then
                Classical.choose (Classical.choose_spec ((hsp.2.1 (α_ch z) hα).2 rfl))
              else 0
            else 0
          let sc_ch : Label → ℂ := fun z =>
            if hz : z ∈ cells n l₀ then
              if α_ch z ∈ Classical.choose (hE_term_rep z hz) then sc z else 0
            else 0
          have hsc_ch : ∀ z ∈ cells n l₀, ‖sc_ch z‖ ≤ 1 := by
            intro z hz; dsimp only [sc_ch]; rw [dif_pos hz]; split_ifs
            · exact hsc z hz
            · simp
          have hmask_ch : ∀ z ∈ cells n l₀, ∀ i : Fin n, k₀ ≤ i.val → i.val < u₀ → mask_ch z i = 0 := by
            intro z hz i hi1 hi2; dsimp only [mask_ch]; rw [dif_pos hz]; split_ifs with hα
            · exact (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
                (((Classical.choose_spec (Classical.choose_spec (hE_term_rep z hz))).2.1 (α_ch z) hα).2 rfl)))).2.1 i hi1 hi2
            · rfl
          have hwt_ch : ∀ z ∈ cells n l₀,
              ((Finset.univ.filter (fun i : Fin n => mask_ch z i ≠ 0)).card : ℝ) ≤ Z n / (16 * Kw) := by
            intro z hz
            have hZnn : 0 ≤ Z n := le_of_lt (Z_pos hn1)
            have hEpos : (0 : ℝ) < (E_eta : ℝ) := by exact_mod_cast (show 0 < E_eta by dsimp only [E_eta]; omega)
            have hEn : 16 * c_gap_inv * Wterm ≤ E_eta := by
              have h1 : E_eta = 16 * c_gap_inv * Wterm + (4 * c_gap_inv * (Mterm + 9) + 4) := by
                dsimp only [E_eta]; ring
              omega
            have hEr : (16 : ℝ) * Kw * (Wterm : ℝ) ≤ (E_eta : ℝ) := by
              have h2 : (16 : ℝ) * (c_gap_inv : ℝ) * (Wterm : ℝ) ≤ (E_eta : ℝ) := by exact_mod_cast hEn
              have h3 : (16 : ℝ) * Kw * (Wterm : ℝ) ≤ (16 : ℝ) * (c_gap_inv : ℝ) * (Wterm : ℝ) :=
                mul_le_mul_of_nonneg_right (by linarith [hKw.2]) (Nat.cast_nonneg _)
              linarith
            have hWB : (Wterm : ℝ) * B ≤ Z n / (16 * Kw) := by
              have hKpos : (0 : ℝ) < 16 * Kw := by linarith [hKw.1]
              rw [le_div_iff₀ hKpos]
              have hBdef : B = Z n / (E_eta : ℝ) := rfl
              rw [hBdef]
              have : (Wterm : ℝ) * (Z n / (E_eta : ℝ)) * (16 * Kw) =
                  ((16 : ℝ) * Kw * (Wterm : ℝ)) / (E_eta : ℝ) * Z n := by ring
              rw [this]
              have h4 : ((16 : ℝ) * Kw * (Wterm : ℝ)) / (E_eta : ℝ) ≤ 1 := by
                rw [div_le_one hEpos]; exact hEr
              calc ((16 : ℝ) * Kw * (Wterm : ℝ)) / (E_eta : ℝ) * Z n ≤ 1 * Z n :=
                    mul_le_mul_of_nonneg_right h4 hZnn
                _ = Z n := one_mul _
            by_cases hα : α_ch z ∈ Classical.choose (hE_term_rep z hz)
            · have hb := (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
                (((Classical.choose_spec (Classical.choose_spec (hE_term_rep z hz))).2.1 (α_ch z) hα).2 rfl)))).2.2.2.2.1
              have hmeq : mask_ch z = Classical.choose (Classical.choose_spec
                  (((Classical.choose_spec (Classical.choose_spec (hE_term_rep z hz))).2.1 (α_ch z) hα).2 rfl)) := by
                dsimp only [mask_ch]; rw [dif_pos hz, dif_pos hα]
              rw [hmeq]
              calc _ ≤ (Wterm : ℝ) * B := hb
                _ ≤ Z n / (16 * Kw) := hWB
            · have hmeq : mask_ch z = 0 := by dsimp only [mask_ch]; rw [dif_pos hz, dif_neg hα]
              have h0 : (Finset.univ.filter (fun i : Fin n => (0 : Word n) i ≠ 0)) = ∅ := by
                ext i; simp
              rw [hmeq, h0, Finset.card_empty, Nat.cast_zero]
              have hKpos : (0 : ℝ) < 16 * Kw := by linarith [hKw.1]
              exact div_nonneg hZnn hKpos.le
          have hgap := hgap_spec n hn1 l₀ hl₀_gap hl₀_half sc_ch mask_ch hsc_ch hmask_ch hwt_ch L U (j : ℤ) hL hLU hU
          have heq_gap : ∑ z ∈ cells n l₀, sc z * v_fn z (α_ch z) =
              (∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U),
                ((weightDn m : ℝ) : ℂ) *
                  (sc_ch (label n l₀ m) * walshChar (mask_ch (label n l₀ m)) (bits n m)) *
                  eC ((((j : ℤ) : ℝ) * (m : ℝ)) / (2 : ℝ) ^ u₀)) / (2 : ℂ) ^ n := by
            rw [← Finset.sum_fiberwise_of_maps_to (g := label n l₀) (t := cells n l₀)]
            · rw [Finset.sum_div]; refine Finset.sum_congr rfl fun z hz => ?_
              have hfilt : ((range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U)).filter (fun m => label n l₀ m = z) =
                  (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U ∧ label n l₀ m = z) := by ext m; simp [and_assoc]
              rw [hfilt]; dsimp only [v_fn]; rw [dif_pos hz]
              by_cases hα : α_ch z ∈ Classical.choose (hE_term_rep z hz)
              · rw [dif_pos hα, mul_div_assoc', Finset.mul_sum]; congr 1
                refine Finset.sum_congr rfl fun m hm => ?_
                rw [(Finset.mem_filter.mp hm).2.2.2]
                dsimp only [sc_ch, mask_ch]; simp only [dif_pos hz]
                split_ifs with hc
                · push_cast; ring_nf
                · first
                  | exact absurd hα hc
                  | (have hα' := hα; simp only [dif_pos hz] at hα'; exact absurd hα' hc)
                  | (have hα' := hα; simp only [] at hα'; exact absurd hα' hc)
                  | (exfalso; simp only [dif_pos hz] at hc; exact hc hα)
                  | (exfalso; simp only [] at hc; exact hc hα)
              · rw [dif_neg hα, mul_zero]; symm; rw [div_eq_zero_iff]; left
                refine Finset.sum_eq_zero fun m hm => ?_
                rw [(Finset.mem_filter.mp hm).2.2.2]
                dsimp only [sc_ch]; rw [dif_pos hz, if_neg hα]; simp
            · intro m hm
              exact Finset.mem_image_of_mem _ (Finset.mem_filter.mp hm).1
          rw [heq_gap]; exact hgap
      have hsum_full :
          (∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U),
            ((weightDn m : ℝ) : ℂ) * E_full m) / (2 : ℂ) ^ n =
          ∑ S' ∈ maskSet, if hS' : S' ∈ maskSet then
            ∑ j ∈ range (2 ^ u₀), Classical.choose (hfourier S' hS') j *
              ((∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U),
                ((weightDn m : ℝ) : ℂ) * cellTerm (label n l₀ m) S' m *
                  eC (((j : ℝ) * (m : ℝ)) / (2 : ℝ) ^ u₀)) / (2 : ℂ) ^ n)
          else 0 := by
        have h1 : ∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U),
              ((weightDn m : ℝ) : ℂ) * E_full m =
            ∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U),
              ∑ S' ∈ maskSet, if hS' : S' ∈ maskSet then
                ∑ j ∈ range (2 ^ u₀), Classical.choose (hfourier S' hS') j *
                  (((weightDn m : ℝ) : ℂ) * cellTerm (label n l₀ m) S' m *
                    eC (((j : ℝ) * (m : ℝ)) / (2 : ℝ) ^ u₀))
              else 0 := by
          refine Finset.sum_congr rfl fun m hm => ?_
          rw [hE_full_decomp m (Finset.mem_range.mp (Finset.mem_filter.mp hm).1), Finset.mul_sum]
          refine Finset.sum_congr rfl fun S' hS' => ?_
          rw [dif_pos hS', dif_pos hS', Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [h1, Finset.sum_comm, Finset.sum_div]
        refine Finset.sum_congr rfl fun S' hS' => ?_; simp only [dif_pos hS']
        have h2 : ∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U),
              (∑ j ∈ range (2 ^ u₀), Classical.choose (hfourier S' hS') j *
                (((weightDn m : ℝ) : ℂ) * cellTerm (label n l₀ m) S' m *
                  eC (((j : ℝ) * (m : ℝ)) / (2 : ℝ) ^ u₀))) =
            ∑ j ∈ range (2 ^ u₀), Classical.choose (hfourier S' hS') j *
              ∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U),
                ((weightDn m : ℝ) : ℂ) * cellTerm (label n l₀ m) S' m *
                  eC (((j : ℝ) * (m : ℝ)) / (2 : ℝ) ^ u₀) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
        rw [h2, Finset.sum_div]; refine Finset.sum_congr rfl fun j _ => by ring
      rw [hsum_full]
      have hcard_mask : (maskSet.card : ℝ) ≤ (2 * (n : ℝ)) ^ ((Wterm : ℝ) * B) := by
        have hIco_le : (Finset.Ico k₀ u₀).card ≤ n := by rw [Nat.card_Ico]; omega
        have hc := card_powerset_le (Finset.Ico k₀ u₀) n K_card hIco_le
        have h1 : (maskSet.card : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ K_card := by exact_mod_cast hc
        have h2 : ((n + 1 : ℕ) : ℝ) ^ K_card ≤ (2 * (n : ℝ)) ^ K_card :=
          pow_le_pow_left₀ (by positivity) (by exact_mod_cast (show n + 1 ≤ 2 * n by omega)) K_card
        have h3 : (2 * (n : ℝ)) ^ K_card = (2 * (n : ℝ)) ^ (K_card : ℝ) := (Real.rpow_natCast _ _).symm
        have h4 : (2 * (n : ℝ)) ^ (K_card : ℝ) ≤ (2 * (n : ℝ)) ^ ((Wterm : ℝ) * B) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ 2 * n by omega))
            (Nat.floor_le (by positivity))
        exact le_trans h1 (le_trans h2 (h3 ▸ h4))
      have hnorm_tot : ‖∑ S' ∈ maskSet, if hS' : S' ∈ maskSet then
            ∑ j ∈ range (2 ^ u₀), Classical.choose (hfourier S' hS') j *
              ((∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U),
                ((weightDn m : ℝ) : ℂ) * cellTerm (label n l₀ m) S' m *
                  eC (((j : ℝ) * (m : ℝ)) / (2 : ℝ) ^ u₀)) / (2 : ℂ) ^ n) else 0‖ ≤
          (maskSet.card : ℝ) * (2 * (n : ℝ)) ^ ((Wterm : ℝ) * B) *
            (Real.exp ((Mterm : ℝ) * B) * (C_gap * Real.exp (-c_gap * gapY n))) := by
        calc ‖_‖ ≤ ∑ S' ∈ maskSet, ‖if hS' : S' ∈ maskSet then
                ∑ j ∈ range (2 ^ u₀), Classical.choose (hfourier S' hS') j *
                  ((∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U),
                    ((weightDn m : ℝ) : ℂ) * cellTerm (label n l₀ m) S' m *
                      eC (((j : ℝ) * (m : ℝ)) / (2 : ℝ) ^ u₀)) / (2 : ℂ) ^ n) else 0‖ := norm_sum_le _ _
          _ ≤ ∑ _S' ∈ maskSet, (2 * (n : ℝ)) ^ ((Wterm : ℝ) * B) *
                (Real.exp ((Mterm : ℝ) * B) * (C_gap * Real.exp (-c_gap * gapY n))) := by
              refine Finset.sum_le_sum fun S' hS' => ?_; rw [dif_pos hS']
              have hfl1 := (Classical.choose_spec (hfourier S' hS')).1
              have h2u_le : (2 * (u₀ : ℝ)) ^ S'.card ≤ (2 * (n : ℝ)) ^ ((Wterm : ℝ) * B) := by
                have hu_le_n : (2 * (u₀ : ℝ)) ≤ 2 * (n : ℝ) := by exact_mod_cast (show 2 * u₀ ≤ 2 * n by omega)
                have h1 : (2 * (u₀ : ℝ)) ^ S'.card ≤ (2 * (n : ℝ)) ^ S'.card :=
                  pow_le_pow_left₀ (by positivity) hu_le_n S'.card
                have h2 : (2 * (n : ℝ)) ^ S'.card = (2 * (n : ℝ)) ^ (S'.card : ℝ) := (Real.rpow_natCast _ _).symm
                have hS_le : (S'.card : ℝ) ≤ (Wterm : ℝ) * B :=
                  le_trans (by exact_mod_cast (Finset.mem_filter.mp hS').2) (Nat.floor_le (by positivity))
                exact le_trans h1 (h2 ▸ Real.rpow_le_rpow_of_exponent_le
                  (by exact_mod_cast (show 1 ≤ 2 * n by omega)) hS_le)
              calc ‖∑ j ∈ range (2 ^ u₀), _‖
                  ≤ ∑ j ∈ range (2 ^ u₀), ‖Classical.choose (hfourier S' hS') j‖ *
                      ‖(∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U),
                        ((weightDn m : ℝ) : ℂ) * cellTerm (label n l₀ m) S' m *
                          eC (((j : ℝ) * (m : ℝ)) / (2 : ℝ) ^ u₀)) / (2 : ℂ) ^ n‖ :=
                    le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun j _ => le_of_eq (norm_mul _ _))
                _ ≤ ∑ j ∈ range (2 ^ u₀), ‖Classical.choose (hfourier S' hS') j‖ *
                      (Real.exp ((Mterm : ℝ) * B) * (C_gap * Real.exp (-c_gap * gapY n))) :=
                    Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hterm_Sj S' hS' j hj) (norm_nonneg _)
                _ = (∑ j ∈ range (2 ^ u₀), ‖Classical.choose (hfourier S' hS') j‖) *
                      (Real.exp ((Mterm : ℝ) * B) * (C_gap * Real.exp (-c_gap * gapY n))) :=
                    (Finset.sum_mul _ _ _).symm
                _ ≤ (2 * (n : ℝ)) ^ ((Wterm : ℝ) * B) *
                      (Real.exp ((Mterm : ℝ) * B) * (C_gap * Real.exp (-c_gap * gapY n))) :=
                    mul_le_mul_of_nonneg_right (le_trans hfl1 h2u_le) (by positivity)
          _ = (maskSet.card : ℝ) * ((2 * (n : ℝ)) ^ ((Wterm : ℝ) * B) *
                (Real.exp ((Mterm : ℝ) * B) * (C_gap * Real.exp (-c_gap * gapY n)))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ = _ := by ring
      have hexp_final :
          (2 * (n : ℝ)) ^ ((Wterm : ℝ) * B) * (2 * (n : ℝ)) ^ ((Wterm : ℝ) * B) *
            Real.exp ((Mterm : ℝ) * B) * Real.exp (-c_gap * gapY n) ≤
          Real.exp (-(Z n / (2 * (E_eta : ℝ)))) := by
        have hrpow_exp : (2 * (n : ℝ)) ^ ((Wterm : ℝ) * B) =
            Real.exp ((Wterm : ℝ) * B * Real.log (2 * (n : ℝ))) := by
          rw [Real.rpow_def_of_pos (by positivity)]; congr 1; ring
        rw [hrpow_exp, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hE_pos : (0 : ℝ) < (E_eta : ℝ) := by positivity
        have hgap_pos : 0 < gapY n := by rw [← Z_mul_log hn1]; exact mul_pos (Z_pos hn1) (by linarith)
        have hgap_id : B * Real.log (2 * (n : ℝ)) = gapY n / (E_eta : ℝ) := by
          dsimp only [B]; rw [div_mul_eq_mul_div, Z_mul_log hn1]
        have hMt_le : (Mterm : ℝ) * B ≤ (Mterm : ℝ) * (B * Real.log (2 * (n : ℝ))) :=
          mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (le_of_lt hB_pos) hlog_ge1) (by positivity)
        have hc1 : 1 ≤ c_gap * (c_gap_inv : ℝ) := by rwa [div_le_iff₀ hc_gap, mul_comm] at hcg
        have hE_def : (E_eta : ℝ) = 4 * (c_gap_inv : ℝ) * ((Mterm : ℝ) + 4 * (Wterm : ℝ) + 9) + 4 := by
          dsimp only [E_eta, Mterm, Wterm, b0, Ttot, Mbox]; push_cast; ring
        have hE_ge_c : 4 * ((Mterm : ℝ) + 4 * (Wterm : ℝ) + 9) ≤ c_gap * (E_eta : ℝ) := by
          have h1 : 4 * ((Mterm : ℝ) + 4 * (Wterm : ℝ) + 9) * 1 ≤
              4 * ((Mterm : ℝ) + 4 * (Wterm : ℝ) + 9) * (c_gap * (c_gap_inv : ℝ)) :=
            mul_le_mul_of_nonneg_left hc1 (by positivity)
          calc 4 * ((Mterm : ℝ) + 4 * (Wterm : ℝ) + 9)
              ≤ 4 * ((Mterm : ℝ) + 4 * (Wterm : ℝ) + 9) * (c_gap * (c_gap_inv : ℝ)) := by linarith
            _ = c_gap * (4 * (c_gap_inv : ℝ) * ((Mterm : ℝ) + 4 * (Wterm : ℝ) + 9)) := by ring
            _ ≤ c_gap * (4 * (c_gap_inv : ℝ) * ((Mterm : ℝ) + 4 * (Wterm : ℝ) + 9) + 4) := by
                apply mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hc_gap)
            _ = c_gap * (E_eta : ℝ) := by rw [← hE_def]
        have hpart1 : ((Mterm : ℝ) + 2 * (Wterm : ℝ)) * (gapY n / (E_eta : ℝ)) ≤ (c_gap / 4) * gapY n := by
          rw [mul_div_assoc', div_le_iff₀ hE_pos]
          have hMW_le : (Mterm : ℝ) + 2 * (Wterm : ℝ) ≤ (Mterm : ℝ) + 4 * (Wterm : ℝ) + 9 := by
            have : (0 : ℝ) ≤ (Wterm : ℝ) := by positivity
            linarith
          calc ((Mterm : ℝ) + 2 * (Wterm : ℝ)) * gapY n
              ≤ ((Mterm : ℝ) + 4 * (Wterm : ℝ) + 9) * gapY n :=
                mul_le_mul_of_nonneg_right hMW_le (le_of_lt hgap_pos)
            _ ≤ (c_gap * (E_eta : ℝ) / 4) * gapY n :=
                mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hgap_pos)
            _ = (c_gap / 4) * gapY n * (E_eta : ℝ) := by ring
        have hZ_le_gap : Z n ≤ gapY n := by
          rw [← Z_mul_log hn1]; exact le_mul_of_one_le_right (le_of_lt (Z_pos hn1)) hlog_ge1
        have hcE : 4 ≤ c_gap * (E_eta : ℝ) := by
          have : (0 : ℝ) ≤ (Mterm : ℝ) + 4 * (Wterm : ℝ) := by positivity
          linarith
        have hpart2 : Z n / (2 * (E_eta : ℝ)) ≤ (3 / 4 : ℝ) * c_gap * gapY n := by
          rw [div_le_iff₀ (by positivity)]
          calc Z n ≤ gapY n := hZ_le_gap
            _ ≤ gapY n * (1.5 * (c_gap * (E_eta : ℝ))) := by
                apply le_mul_of_one_le_right (le_of_lt hgap_pos); linarith
            _ = (3 / 4 : ℝ) * c_gap * gapY n * (2 * (E_eta : ℝ)) := by ring
        calc (Wterm : ℝ) * B * Real.log (2 * (n : ℝ)) + (Wterm : ℝ) * B * Real.log (2 * (n : ℝ)) +
              (Mterm : ℝ) * B + (-c_gap * gapY n)
            ≤ 2 * ((Wterm : ℝ) * (B * Real.log (2 * (n : ℝ)))) +
                (Mterm : ℝ) * (B * Real.log (2 * (n : ℝ))) - c_gap * gapY n := by linarith
          _ = ((Mterm : ℝ) + 2 * (Wterm : ℝ)) * (gapY n / (E_eta : ℝ)) - c_gap * gapY n := by
              rw [hgap_id]; ring
          _ ≤ (c_gap / 4) * gapY n - c_gap * gapY n := by linarith
          _ = -((3 / 4 : ℝ) * c_gap * gapY n) := by ring
          _ ≤ -(Z n / (2 * (E_eta : ℝ))) := by linarith
      calc ‖_‖ ≤ (maskSet.card : ℝ) * (2 * (n : ℝ)) ^ ((Wterm : ℝ) * B) *
              (Real.exp ((Mterm : ℝ) * B) * (C_gap * Real.exp (-c_gap * gapY n))) := hnorm_tot
        _ ≤ (2 * (n : ℝ)) ^ ((Wterm : ℝ) * B) * (2 * (n : ℝ)) ^ ((Wterm : ℝ) * B) *
              (Real.exp ((Mterm : ℝ) * B) * (C_gap * Real.exp (-c_gap * gapY n))) := by gcongr
        _ = C_gap * ((2 * (n : ℝ)) ^ ((Wterm : ℝ) * B) * (2 * (n : ℝ)) ^ ((Wterm : ℝ) * B) *
              Real.exp ((Mterm : ℝ) * B) * Real.exp (-c_gap * gapY n)) := by ring
        _ ≤ (C_gap_nat : ℝ) * Real.exp (-(Z n / (2 * (E_eta : ℝ)))) :=
            mul_le_mul hCg hexp_final (by positivity) (by positivity)
    rw [hsplit_full]
    calc ‖_ - _‖ ≤ ‖_‖ + ‖_‖ := norm_sub_le _ _
      _ ≤ (C_gap_nat : ℝ) * Real.exp (-(Z n / (2 * (E_eta : ℝ)))) +
            Real.exp (-(Z n / (2 * (E_eta : ℝ)))) := add_le_add hfull_bound heven_full
      _ = ((C_gap_nat : ℝ) + 1) * Real.exp (-(Z n / (2 * (E_eta : ℝ)))) := by ring
  have hodd_bound :
      ‖(∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U ∧ m % 2 = 1),
          ((weightDn m : ℝ) : ℂ) * v (label n e_init m) * phaseAt (P (label n e_init m)) m) /
        (2 : ℂ) ^ n‖ ≤
        ((C_gap_nat : ℝ) + 3) * Real.exp (-(Z n / (2 * (E_eta : ℝ)))) := by
    have hsplit_odd :
        (∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U ∧ m % 2 = 1),
          ((weightDn m : ℝ) : ℂ) * v (label n e_init m) * phaseAt (P (label n e_init m)) m) /
        (2 : ℂ) ^ n =
        (∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U ∧ m % 2 = 1),
          ((weightDn m : ℝ) : ℂ) * (f_orig m - E_term m)) / (2 : ℂ) ^ n +
        (∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U ∧ m % 2 = 1),
          ((weightDn m : ℝ) : ℂ) * E_term m) / (2 : ℂ) ^ n := by
      rw [← add_div, ← Finset.sum_add_distrib]
      congr 1; refine Finset.sum_congr rfl fun m hm => ?_
      have hm' : m < 2 ^ n := Finset.mem_range.mp (Finset.mem_filter.mp hm).1
      simp only [f_orig, if_pos hm']; ring
    rw [hsplit_odd]
    have hB_half : Real.exp (-B) ≤ Real.exp (-(Z n / (2 * (E_eta : ℝ)))) := by
      have hB2 : Z n / (2 * (E_eta : ℝ)) = B / 2 := by dsimp only [B]; ring
      exact Real.exp_le_exp.mpr (by rw [hB2]; linarith [hB_pos])
    calc ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
      _ ≤ Real.exp (-B) + ((C_gap_nat : ℝ) + 1) * Real.exp (-(Z n / (2 * (E_eta : ℝ)))) :=
          add_le_add hhigh_le hterm_odd_bound
      _ ≤ ((C_gap_nat : ℝ) + 3) * Real.exp (-(Z n / (2 * (E_eta : ℝ)))) := by
          have hexp_pos := le_of_lt (Real.exp_pos (-(Z n / (2 * (E_eta : ℝ)))))
          linarith
  have hsplit_eo :
      (∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U),
        ((weightDn m : ℝ) : ℂ) * v (label n e_init m) * phaseAt (P (label n e_init m)) m) =
      (∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U ∧ m % 2 = 0),
        ((weightDn m : ℝ) : ℂ) * v (label n e_init m) * phaseAt (P (label n e_init m)) m) +
      (∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U ∧ m % 2 = 1),
        ((weightDn m : ℝ) : ℂ) * v (label n e_init m) * phaseAt (P (label n e_init m)) m) := by
    rw [← Finset.sum_union]
    · congr 1; ext m; simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨h1, h2, h3⟩; by_cases h : m % 2 = 0
        · exact Or.inl ⟨h1, h2, h3, h⟩
        · exact Or.inr ⟨h1, h2, h3, by omega⟩
      · rintro (⟨h1, h2, h3, _⟩ | ⟨h1, h2, h3, _⟩) <;> exact ⟨h1, h2, h3⟩
    · rw [Finset.disjoint_left]; intro m h1 h2; simp only [Finset.mem_filter] at h1 h2; omega
  rw [hsplit_eo, add_div]
  calc ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
    _ ≤ (n : ℝ) / (2 : ℝ) ^ n + ((C_gap_nat : ℝ) + 3) * Real.exp (-(Z n / (2 * (E_eta : ℝ)))) :=
        add_le_add heven_le' hodd_bound
    _ ≤ ((C_gap_nat : ℝ) + 4) * Real.exp (-(Z n / (2 * (E_eta : ℝ)))) := by
        have h1 : (n : ℝ) / (2 : ℝ) ^ n ≤ Real.exp (-(Z n / (2 * (E_eta : ℝ)))) := by
          have hZ_le : Z n ≤ (n : ℝ) := by
            unfold Z
            have hn' : (64 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 64 ≤ n by omega)
            have hden : 1 ≤ Real.log (2 * (n : ℝ)) ^ (7 / 4 : ℝ) := Real.one_le_rpow hlog_ge1 (by norm_num)
            have hnum : (n : ℝ) ^ (1 / 4 : ℝ) ≤ (n : ℝ) := by
              calc (n : ℝ) ^ (1 / 4 : ℝ) ≤ (n : ℝ) ^ (1 : ℝ) :=
                    Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
                _ = (n : ℝ) := Real.rpow_one _
            calc (n : ℝ) ^ (1 / 4 : ℝ) / Real.log (2 * (n : ℝ)) ^ (7 / 4 : ℝ)
                ≤ (n : ℝ) / 1 := div_le_div₀ (by linarith) hnum (by norm_num) hden
              _ = (n : ℝ) := div_one _
          have hE_ge : (4 : ℝ) ≤ (E_eta : ℝ) := by exact_mod_cast (show 4 ≤ E_eta by omega)
          have hexp_ge : Real.exp (-(n : ℝ) / 8) ≤ Real.exp (-(Z n / (2 * (E_eta : ℝ)))) := by
            apply Real.exp_le_exp.mpr
            have hdiv : Z n / (2 * (E_eta : ℝ)) ≤ (n : ℝ) / 8 := by
              calc Z n / (2 * (E_eta : ℝ)) ≤ (n : ℝ) / (2 * 4) :=
                    div_le_div₀ (by positivity) hZ_le (by positivity) (by linarith)
                _ = (n : ℝ) / 8 := by ring
            linarith
          have h2n : (n : ℝ) / (2 : ℝ) ^ n ≤ Real.exp (-(n : ℝ) / 8) := by
            rw [div_le_iff₀ (by positivity)]
            have hn' : (64 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 64 ≤ n by omega)
            have h1' : (n : ℝ) ≤ Real.exp (3 * (n : ℝ) / 8) := by
              have hex := Real.sum_le_exp_of_nonneg (show 0 ≤ 3 * (n : ℝ) / 8 by positivity) 3
              have hterm2 : (n : ℝ) ≤ (3 * (n : ℝ) / 8) ^ 2 / 2 := by
                calc (n : ℝ) = (9 / 128 : ℝ) * (64 / (9 / 2 : ℝ)) * (n : ℝ) := by ring
                  _ ≤ (9 / 128 : ℝ) * (n : ℝ) * (n : ℝ) := by
                      have h64 : (64 / (9 / 2 : ℝ)) ≤ (n : ℝ) := by linarith
                      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h64 (by norm_num)) (Nat.cast_nonneg n)
                  _ = (3 * (n : ℝ) / 8) ^ 2 / 2 := by ring
              have hsum3 : (3 * (n : ℝ) / 8) ^ 2 / 2 ≤
                  ∑ i ∈ range 3, (3 * (n : ℝ) / 8) ^ i / (Nat.factorial i : ℝ) := by
                simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
                  Nat.factorial, Nat.cast_one, Nat.cast_ofNat, pow_zero, pow_one, div_one]
                have h01 : (0 : ℝ) ≤ 1 + 3 * (n : ℝ) / 8 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
                linarith
              exact le_trans hterm2 (le_trans hsum3 hex)
            have h2' : Real.exp ((n : ℝ) / 2) ≤ (2 : ℝ) ^ n := by
              rw [show (2 : ℝ) ^ n = Real.exp ((n : ℝ) * Real.log 2) by
                rw [← Real.log_pow, Real.exp_log (pow_pos (by norm_num) n)]]
              apply Real.exp_le_exp.mpr
              have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := le_of_lt (lt_trans (by norm_num) Real.log_two_gt_d9)
              rw [div_eq_mul_one_div]
              exact mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg n)
            calc (n : ℝ) ≤ Real.exp (3 * (n : ℝ) / 8) := h1'
              _ = Real.exp (-(n : ℝ) / 8) * Real.exp ((n : ℝ) / 2) := by
                  rw [← Real.exp_add]; congr 1; ring
              _ ≤ Real.exp (-(n : ℝ) / 8) * (2 : ℝ) ^ n :=
                  mul_le_mul_of_nonneg_left h2' (le_of_lt (Real.exp_pos _))
          exact le_trans h2n hexp_ge
        linarith

/-! ## Section 6: Common-interval estimate via dyadic shell summation -/

set_option maxHeartbeats 1600000 in
/-- Common-interval bound on `[0, 2^n)` for `L_col = n / (3 * Ad1)`-cell-indexed rotations and phases
when `n ≥ 2 * descentN0`. -/
lemma common_interval_estimate_t
    {K_box W_samp K_samp : ℕ → ℕ}
    (hbox_spec : ∀ (j t smax : ℕ), 2 ≤ j → 1 ≤ t → t ≤ j → 2 ≤ smax →
      let M : ℝ := (K_box (Nat.pair j (Nat.pair t smax)) : ℝ) + 1
      ∀ (m s : Fin t → ℕ), (∀ b, 1 ≤ m b) → (∀ b, 2 ≤ s b ∧ s b ≤ smax) →
        ∀ P : Phase (totalLen m), degreeLE j P →
          cartesianBoxNorm m s (fun x => phaseVal P (concatCyclic m x)) ≤
            M * Real.exp (-(Lcost j (anchoredPhase m P) / M)))
    (hsamp_spec : ∀ (D mκ b₀ S : ℕ), 2 ≤ D →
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
            ∀ (W_fn : ℕ → ℝ),
              (W_fn = ArithmeticFunction.vonMangoldt ∨ W_fn = fun _ => (1 : ℝ)) →
              ‖(∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U ∧ m % 2 = 1),
                  ((W_fn m : ℝ) : ℂ) * E m) / (2 : ℂ) ^ n‖ ≤
                M_const * (n : ℝ) ^ M_const *
                  (M * Real.sqrt u + (M + M₀) * (2 : ℝ) ^ (-(n : ℝ) / M_const)))
    {a_gap c_gap C_gap : ℝ} (ha_gap : 0 < a_gap) (hc_gap : 0 < c_gap) (hC_gap : 0 < C_gap) {Kw : ℝ}
    (hgap_spec : ∀ n : ℕ, 1 ≤ n →
      let k := 8 * n / 25
      let u := 17 * n / 25
      let H : ℝ := (2 : ℝ) ^ u
      ∀ l : ℕ, (l : ℝ) ≤ a_gap * (n : ℝ) → 2 * l ≤ n →
        ∀ (sc : Label → ℂ) (mask : Label → Word n),
          (∀ z ∈ cells n l, ‖sc z‖ ≤ 1) →
          (∀ z ∈ cells n l, ∀ i : Fin n, k ≤ i.val → i.val < u → mask z i = 0) →
          (∀ z ∈ cells n l, ((Finset.univ.filter (fun i : Fin n => mask z i ≠ 0)).card : ℝ) ≤ Z n / (16 * Kw)) →
          ∀ (L U : ℕ) (j : ℤ), 2 ^ (n - 1) ≤ L → L ≤ U → U ≤ 2 ^ n →
            ‖(∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U),
                ((weightDn m : ℝ) : ℂ) *
                  (sc (label n l m) * walshChar (mask (label n l m)) (bits n m)) *
                  eC (((j : ℝ) * (m : ℝ)) / H)) / (2 : ℂ) ^ n‖ ≤
              C_gap * Real.exp (-c_gap * gapY n))
    (hmass : DigitSums.H1A.InternalSpecs.lem_mass)
    {A_gap C_gap_nat c_gap_inv : ℕ}
    (hAg : (2 : ℝ) / a_gap ≤ (A_gap : ℝ))
    (hCg : C_gap ≤ (C_gap_nat : ℝ))
    (hcg : 1 / c_gap ≤ (c_gap_inv : ℝ))
    (d : ℕ) (hd : 1 ≤ d)
    (hKw : 0 < Kw ∧ Kw ≤ (c_gap_inv : ℝ))
    (n : ℕ)
    (hn_large : 2 * descentN0 K_box W_samp K_samp A_gap C_gap_nat c_gap_inv d ≤ n)
    (v : Label → ℂ) (P : Label → Phase n)
    (hv : ∀ z ∈ cells n (n / (3 * collarRecip W_samp A_gap d d)), ‖v z‖ ≤ 1)
    (hP : ∀ z ∈ cells n (n / (3 * collarRecip W_samp A_gap d d)), degreeLE d (P z)) :
    let E_eta := 4 * c_gap_inv * (massBudget (boxScaleBound K_box W_samp A_gap d)
      (totalTests W_samp A_gap d) + 4 * (blockCountBound W_samp A_gap d *
      threshMult (boxScaleBound K_box W_samp A_gap d) (totalTests W_samp A_gap d)) + 8 + 1) + 4
    let L_col := n / (3 * collarRecip W_samp A_gap d d)
    ‖(∑ x ∈ range (2 ^ n),
        ((weightDn x : ℝ) : ℂ) * v (label n L_col x) * phaseAt (P (label n L_col x)) x) /
      (2 : ℂ) ^ n‖ ≤
      (2 * (C_gap_nat : ℝ) + 9) * Real.exp (-(Z n / (4 * (E_eta : ℝ)))) := by
  intro E_eta L_col
  set Ad1 := collarRecip W_samp A_gap d d
  set b0 := blockCountBound W_samp A_gap d
  set Ttot := totalTests W_samp A_gap d
  set Mbox := boxScaleBound K_box W_samp A_gap d
  set Msamp := sampScaleBound W_samp K_samp A_gap d
  set Mterm := massBudget Mbox Ttot
  set Wterm := b0 * threshMult Mbox Ttot
  set N0 := descentN0 K_box W_samp K_samp A_gap C_gap_nat c_gap_inv d
  set R := descentBase K_box W_samp K_samp A_gap C_gap_nat c_gap_inv d
  have hAd1_ge10 : 10 ≤ Ad1 := by
    have hcol_ge10 : ∀ i, 10 ≤ collarRecip W_samp A_gap d i := by
      intro i; induction i with
      | zero => dsimp only [collarRecip]; exact le_max_left _ _
      | succ k ih => dsimp only [collarRecip]; omega
    exact hcol_ge10 d
  have hR_ge : 2 ^ 18 ≤ R := by
    have hE : 1 ≤ E_eta := by dsimp only [E_eta]; omega
    have hs : 1 ≤ Ad1 + Msamp + Ttot + Mbox + Mterm + C_gap_nat + c_gap_inv + 16 := by omega
    dsimp only [R, descentBase]
    calc 2 ^ 18 = 2 ^ 18 * 1 * 1 := by ring
      _ ≤ 2 ^ 18 * E_eta * (Ad1 + Msamp + Ttot + Mbox + Mterm + C_gap_nat + c_gap_inv + 16) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ hE) hs
  have hN0_ge : 2 ^ 18 ≤ N0 := le_trans hR_ge (Nat.le_self_pow (by norm_num) R)
  have hn_ge_N0 : N0 ≤ n := by omega
  have hn4 : 4 ≤ n := by omega
  have hn1 : 1 ≤ n := by omega
  have hAd1_le_R : Ad1 ≤ R :=
    le_trans (by omega) (le_trans (Nat.le_mul_of_pos_left _ (by omega : 0 < 2 ^ 18 * E_eta)) le_rfl)
  have hLcol_le : L_col ≤ n / 30 := by
    dsimp only [L_col]
    exact Nat.div_le_div_left (by omega) (by norm_num)
  have hLcol_ge1 : 1 ≤ L_col := by
    have h1 : 3 * Ad1 ≤ n := by
      have hR16 : R ^ 16 ≤ n := hn_ge_N0
      have : 3 * R ≤ R ^ 16 := by
        calc 3 * R ≤ R * R := Nat.mul_le_mul_right R (by omega)
          _ = R ^ 2 := by ring
          _ ≤ R ^ 16 := Nat.pow_le_pow_right (by omega) (by norm_num)
      omega
    exact Nat.div_pos h1 (by omega)
  have hlog_ge1 : 1 ≤ Real.log (2 * (n : ℝ)) := by
    have : Real.exp 1 ≤ 2 * (n : ℝ) := by
      have hn' : (2 ^ 18 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 ^ 18 ≤ n by omega)
      linarith [Real.exp_one_lt_d9]
    exact (Real.le_log_iff_exp_le (by positivity)).mpr this
  -- Split `range (2^n)` into `[0, 2^(n - L_col))` and dyadic shells `[2^(m-1), 2^m)` for `m ∈ Icc (n - L_col + 1) n`.
  have hrange_split :
      (∑ x ∈ range (2 ^ n),
        ((weightDn x : ℝ) : ℂ) * v (label n L_col x) * phaseAt (P (label n L_col x)) x) =
      (∑ x ∈ range (2 ^ (n - L_col)),
        ((weightDn x : ℝ) : ℂ) * v (label n L_col x) * phaseAt (P (label n L_col x)) x) +
      ∑ m ∈ Finset.Icc (n - L_col + 1) n,
        ∑ x ∈ (range (2 ^ m)).filter (fun x => 2 ^ (m - 1) ≤ x ∧ x < 2 ^ m),
          ((weightDn x : ℝ) : ℂ) * v (label n L_col x) * phaseAt (P (label n L_col x)) x := by
    -- Induction on `L_col` (or telescoping on `k = 0, ..., L_col`):
    have htele : ∀ (k : ℕ) (hk : k ≤ L_col) (f : ℕ → ℂ),
        ∑ x ∈ range (2 ^ (n - L_col + k)), f x =
        ∑ x ∈ range (2 ^ (n - L_col)), f x +
        ∑ m ∈ Finset.Icc (n - L_col + 1) (n - L_col + k),
          ∑ x ∈ (range (2 ^ m)).filter (fun x => 2 ^ (m - 1) ≤ x ∧ x < 2 ^ m), f x := by
      intro k hk f
      induction k with
      | zero => simp
      | succ k ih =>
        have hstep : Finset.Icc (n - L_col + 1) (n - L_col + (k + 1)) =
            insert (n - L_col + k + 1) (Finset.Icc (n - L_col + 1) (n - L_col + k)) := by
          ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot : n - L_col + k + 1 ∉ Finset.Icc (n - L_col + 1) (n - L_col + k) := by simp
        rw [hstep, Finset.sum_insert hnot]
        rw [add_left_comm (∑ x ∈ range (2 ^ (n - L_col)), f x),
            ← ih (Nat.le_of_succ_le hk), add_comm]
        set m := n - L_col + k + 1
        have hsub : range (2 ^ m) = range (2 ^ (m - 1)) ∪
            (range (2 ^ m)).filter (fun x => 2 ^ (m - 1) ≤ x ∧ x < 2 ^ m) := by
          ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_filter]
          have hpow : 2 ^ (m - 1) ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        have hdisj : Disjoint (range (2 ^ (m - 1)))
            ((range (2 ^ m)).filter (fun x => 2 ^ (m - 1) ≤ x ∧ x < 2 ^ m)) := by
          rw [Finset.disjoint_left]; intro x h1 h2
          have := Finset.mem_range.mp h1; have := (Finset.mem_filter.mp h2).2.1; omega
        have hm_sub : m - 1 = n - L_col + k := by omega
        have hk_succ : k + 1 + (n - L_col) = m := by omega
        have hsplit_m : ∑ x ∈ range (2 ^ m), f x =
            ∑ x ∈ range (2 ^ (m - 1)), f x +
            ∑ x ∈ (range (2 ^ m)).filter (fun x => 2 ^ (m - 1) ≤ x ∧ x < 2 ^ m), f x := by
          rw [← Finset.sum_union hdisj, ← hsub]
        rw [hk_succ, hsplit_m, add_comm, hm_sub]
    simpa [Nat.sub_add_cancel (show L_col ≤ n by omega)] using htele L_col le_rfl _
  -- Part 1: Trivial bound on `[0, 2^(n - L_col))`
  have hsmall_le :
      ‖(∑ x ∈ range (2 ^ (n - L_col)),
          ((weightDn x : ℝ) : ℂ) * v (label n L_col x) * phaseAt (P (label n L_col x)) x) /
        (2 : ℂ) ^ n‖ ≤
        Real.exp (-(Z n / (4 * (E_eta : ℝ)))) := by
    have htri : ‖(∑ x ∈ range (2 ^ (n - L_col)),
          ((weightDn x : ℝ) : ℂ) * v (label n L_col x) * phaseAt (P (label n L_col x)) x) /
        (2 : ℂ) ^ n‖ ≤ ((n : ℝ) + 2) / (2 : ℝ) ^ L_col := by
      rw [norm_div, norm_pow, Complex.norm_ofNat]
      have h1 : ‖∑ x ∈ range (2 ^ (n - L_col)),
            ((weightDn x : ℝ) : ℂ) * v (label n L_col x) * phaseAt (P (label n L_col x)) x‖ ≤
          (2 : ℝ) ^ (n - L_col) * ((n : ℝ) + 2) := by
        calc _ ≤ ∑ x ∈ range (2 ^ (n - L_col)),
                ‖((weightDn x : ℝ) : ℂ) * v (label n L_col x) * phaseAt (P (label n L_col x)) x‖ :=
              norm_sum_le _ _
          _ ≤ ∑ _x ∈ range (2 ^ (n - L_col)), ((n : ℝ) + 2) := by
              refine Finset.sum_le_sum fun x hx => ?_
              have hx_lt : x < 2 ^ n := lt_of_lt_of_le (Finset.mem_range.mp hx)
                (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _))
              rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, phaseAt, norm_phaseVal, mul_one]
              exact mul_le_of_le_one_right (abs_nonneg _)
                (hv _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hx_lt))) |>.trans (weightDn_abs_le hx_lt)
          _ = (2 : ℝ) ^ (n - L_col) * ((n : ℝ) + 2) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      calc _ ≤ ((2 : ℝ) ^ (n - L_col) * ((n : ℝ) + 2)) / (2 : ℝ) ^ n :=
            div_le_div_of_nonneg_right h1 (by positivity)
        _ = ((n : ℝ) + 2) / (2 : ℝ) ^ L_col := by
            have hpow : (2 : ℝ) ^ n = (2 : ℝ) ^ (n - L_col) * (2 : ℝ) ^ L_col := by
              rw [← pow_add, Nat.sub_add_cancel (by omega)]
            rw [hpow]; field_simp [show (2 : ℝ) ^ (n - L_col) ≠ 0 by positivity, show (2 : ℝ) ^ L_col ≠ 0 by positivity]
    -- `((n : ℝ) + 2) / 2^L_col ≤ exp(-Z n / (4 * E_eta))` since `L_col ≥ n / (4 * Ad1) ≥ 4 * Z n + 4 * log(n+2)`
    have hLcol_big : 2 * Real.log ((n : ℝ) + 2) + Z n ≤ (L_col : ℝ) * Real.log 2 := by
      have hL_ge : (n : ℝ) / (4 * (Ad1 : ℝ)) ≤ (L_col : ℝ) := by
        have h1 : n < (L_col + 1) * (3 * Ad1) := by
          have hlt := Nat.lt_div_mul_add (show 0 < 3 * Ad1 by omega) (a := n)
          dsimp only [L_col]
          calc n < (n / (3 * Ad1)) * (3 * Ad1) + 3 * Ad1 := hlt
            _ = (n / (3 * Ad1) + 1) * (3 * Ad1) := by ring
        have h12 : 12 * Ad1 ≤ n := by
          have hR16 : R ^ 16 ≤ n := hn_ge_N0
          have : 12 * R ≤ R ^ 16 := by
            calc 12 * R ≤ R * R := Nat.mul_le_mul_right R (by omega)
              _ = R ^ 2 := by ring
              _ ≤ R ^ 16 := Nat.pow_le_pow_right (by omega) (by norm_num)
          omega
        have hL_ge3 : 3 ≤ L_col := by
          dsimp only [L_col]
          exact Nat.le_div_iff_mul_le (by omega) |>.mpr (by omega)
        have hcast : (n : ℝ) < ((L_col : ℝ) + 1) * (3 * (Ad1 : ℝ)) := by exact_mod_cast h1
        have hL3 : (3 : ℝ) ≤ (L_col : ℝ) := by exact_mod_cast hL_ge3
        have hmul : ((L_col : ℝ) + 1) * (3 * (Ad1 : ℝ)) ≤ (L_col : ℝ) * (4 * (Ad1 : ℝ)) := by
          have hle : 3 * ((L_col : ℝ) + 1) ≤ 4 * (L_col : ℝ) := by linarith
          calc ((L_col : ℝ) + 1) * (3 * (Ad1 : ℝ)) = (3 * ((L_col : ℝ) + 1)) * (Ad1 : ℝ) := by ring
            _ ≤ (4 * (L_col : ℝ)) * (Ad1 : ℝ) := mul_le_mul_of_nonneg_right hle (by positivity)
            _ = (L_col : ℝ) * (4 * (Ad1 : ℝ)) := by ring
        rw [div_le_iff₀ (by positivity)]
        linarith
      have hZ_le : Z n ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
        unfold Z; exact div_le_self (by positivity) (Real.one_le_rpow hlog_ge1 (by norm_num))
      have hlog_le : Real.log ((n : ℝ) + 2) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
        have hn2_nat : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 ≤ n by omega)
        have h1 : Real.log ((n : ℝ) + 2) ≤ Real.log (2 * (n : ℝ)) :=
          Real.log_le_log (by positivity) (by linarith)
        have h2 := log_le_rpow_sixteenth hn1
        have h3 : (32 : ℝ) * (n : ℝ) ^ (1 / 16 : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
          have h32 : (32 : ℝ) ≤ (n : ℝ) ^ (3 / 16 : ℝ) := by
            have hn232_nat : 2 ^ 32 ≤ n := by
              have hR16 : R ^ 16 ≤ n := hn_ge_N0
              have h218_16 : (2 ^ 18) ^ 16 ≤ R ^ 16 := Nat.pow_le_pow_left hR_ge 16
              have h32_288 : 2 ^ 32 ≤ (2 ^ 18) ^ 16 := by norm_num
              omega
            have hn232 : ((2 : ℝ) ^ (32 : ℝ)) ≤ (n : ℝ) := by exact_mod_cast hn232_nat
            calc (32 : ℝ) = (2 : ℝ) ^ (5 : ℝ) := by norm_num
              _ ≤ (2 : ℝ) ^ (6 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
              _ = ((2 : ℝ) ^ (32 : ℝ)) ^ (3 / 16 : ℝ) := by
                  rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
              _ ≤ (n : ℝ) ^ (3 / 16 : ℝ) := Real.rpow_le_rpow (by positivity) hn232 (by norm_num)
          calc (32 : ℝ) * (n : ℝ) ^ (1 / 16 : ℝ)
              ≤ (n : ℝ) ^ (3 / 16 : ℝ) * (n : ℝ) ^ (1 / 16 : ℝ) :=
                mul_le_mul_of_nonneg_right h32 (by positivity)
            _ = (n : ℝ) ^ (1 / 4 : ℝ) := by rw [← Real.rpow_add (by positivity)]; norm_num
        linarith
      have hAd_n34 : 24 * (Ad1 : ℝ) ≤ (n : ℝ) ^ (3 / 4 : ℝ) := by
        have hR16 : (R : ℝ) ^ 16 ≤ (n : ℝ) := by exact_mod_cast hn_ge_N0
        have hR12 : (R : ℝ) ^ 12 ≤ (n : ℝ) ^ (3 / 4 : ℝ) := by
          calc (R : ℝ) ^ (12 : ℕ) = (R : ℝ) ^ ((12 : ℕ) : ℝ) := (Real.rpow_natCast (R : ℝ) 12).symm
            _ = ((R : ℝ) ^ ((16 : ℕ) : ℝ)) ^ (3 / 4 : ℝ) := by
                rw [← Real.rpow_mul (by positivity)]; norm_num
            _ = ((R : ℝ) ^ (16 : ℕ)) ^ (3 / 4 : ℝ) := by rw [Real.rpow_natCast]
            _ ≤ (n : ℝ) ^ (3 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) hR16 (by norm_num)
        have hR24 : (24 : ℝ) ≤ (R : ℝ) := by
          have : (2 ^ 18 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR_ge
          linarith
        have hR1 : (1 : ℝ) ≤ (R : ℝ) := by linarith
        have hAdR : (Ad1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hAd1_le_R
        calc 24 * (Ad1 : ℝ) ≤ (R : ℝ) * (R : ℝ) := mul_le_mul hR24 hAdR (by positivity) (by positivity)
          _ = (R : ℝ) ^ 2 := by ring
          _ ≤ (R : ℝ) ^ 12 := pow_le_pow_right₀ hR1 (by norm_num)
          _ ≤ (n : ℝ) ^ (3 / 4 : ℝ) := hR12
      have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      have h3n14 : 3 * (n : ℝ) ^ (1 / 4 : ℝ) ≤ (n : ℝ) / (8 * (Ad1 : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]
        calc 3 * (n : ℝ) ^ (1 / 4 : ℝ) * (8 * (Ad1 : ℝ))
            = (24 * (Ad1 : ℝ)) * (n : ℝ) ^ (1 / 4 : ℝ) := by ring
          _ ≤ (n : ℝ) ^ (3 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) :=
              mul_le_mul_of_nonneg_right hAd_n34 (by positivity)
          _ = (n : ℝ) := by rw [← Real.rpow_add (by positivity)]; norm_num
      have hLlog2 : (n : ℝ) / (8 * (Ad1 : ℝ)) ≤ (L_col : ℝ) * Real.log 2 := by
        calc (n : ℝ) / (8 * (Ad1 : ℝ)) = ((n : ℝ) / (4 * (Ad1 : ℝ))) * (1 / 2 : ℝ) := by ring
          _ ≤ (L_col : ℝ) * Real.log 2 := mul_le_mul hL_ge hlog2 (by norm_num) (by positivity)
      linarith
    refine le_trans htri ?_
    rw [div_le_iff₀ (by positivity),
        show (2 : ℝ) ^ L_col = Real.exp ((L_col : ℝ) * Real.log 2) by
          rw [← Real.log_pow, Real.exp_log (by positivity)],
        ← Real.exp_add,
        show (n : ℝ) + 2 = Real.exp (Real.log ((n : ℝ) + 2)) from (Real.exp_log (by positivity)).symm]
    apply Real.exp_le_exp.mpr
    have hE4 : Z n / (4 * (E_eta : ℝ)) ≤ Z n :=
      div_le_self (le_of_lt (Z_pos hn1)) (by exact_mod_cast (show 1 ≤ 4 * E_eta by omega))
    have hlog_nn : 0 ≤ Real.log ((n : ℝ) + 2) := Real.log_nonneg (by linarith)
    linarith
  -- Part 2: Bound each dyadic shell `m ∈ Icc (n - L_col + 1) n` via `shell_estimate_t`!
  have hshell_each : ∀ m ∈ Finset.Icc (n - L_col + 1) n,
      ‖(∑ x ∈ (range (2 ^ m)).filter (fun x => 2 ^ (m - 1) ≤ x ∧ x < 2 ^ m),
          ((weightDn x : ℝ) : ℂ) * v (label n L_col x) * phaseAt (P (label n L_col x)) x) /
        (2 : ℂ) ^ n‖ ≤
        (2 : ℝ) ^ (-(n - m : ℤ)) * ((C_gap_nat : ℝ) + 4) * Real.exp (-(Z n / (4 * (E_eta : ℝ)))) := by
    intro m hm
    rcases Finset.mem_Icc.mp hm with ⟨hm_lo, hm_hi⟩
    have hm_ge_N0 : N0 ≤ m := by omega
    have hm_half : n / 2 ≤ m := by omega
    set e_m := m / Ad1
    have h2L_le_em : 2 * L_col ≤ e_m := by
      -- `2 * Ad1 * L_col + Ad1 ≤ n - L_col ≤ m`
      have h1 : 3 * Ad1 * L_col ≤ n := Nat.mul_div_le n (3 * Ad1)
      have h2 : L_col + Ad1 ≤ Ad1 * L_col := by
        have hL2 : 2 ≤ L_col := by
          have : 6 * Ad1 ≤ n := by
            have hR16 : R ^ 16 ≤ n := hn_ge_N0
            have : 6 * R ≤ R ^ 16 := by
              calc 6 * R ≤ R * R := Nat.mul_le_mul_right R (by omega)
                _ = R ^ 2 := by ring
                _ ≤ R ^ 16 := Nat.pow_le_pow_right (by omega) (by norm_num)
            omega
          exact Nat.le_div_iff_mul_le (by omega) |>.mpr (by omega)
        have hp : 1 ≤ (Ad1 - 1) * (L_col - 1) := Nat.mul_pos (by omega) (by omega)
        have hAd1 : 1 ≤ Ad1 := by omega
        have hL1 : 1 ≤ L_col := by omega
        calc L_col + Ad1 = (L_col - 1) + (Ad1 - 1) + 2 := by omega
          _ ≤ (L_col - 1) + (Ad1 - 1) + 1 + (Ad1 - 1) * (L_col - 1) := by omega
          _ = Ad1 * L_col := by
              zify [hAd1, hL1]; ring
      have h3 : 2 * Ad1 * L_col ≤ m := by
        have hL_le : L_col ≤ m := by
          have : L_col ≤ n / 30 := by dsimp only [L_col]; exact Nat.div_le_div_left (by omega) (by norm_num)
          omega
        have hsum_3 : 2 * Ad1 * L_col + Ad1 * L_col = 3 * Ad1 * L_col := by ring
        have : 2 * Ad1 * L_col ≤ n - L_col := by
          have : L_col + Ad1 + 2 * Ad1 * L_col ≤ n := by omega
          omega
        omega
      exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [show 2 * L_col * Ad1 = 2 * Ad1 * L_col by ring]; exact h3)
    -- Map `label m e_m x` to `label n L_col x` for `x < 2^m`
    let liftLab (w : Label) : Label :=
      (w.1 % 2 ^ L_col, w.2 / 2 ^ ((n - L_col) - (m - e_m)))
    have hlift_eq : ∀ x < 2 ^ m, liftLab (label m e_m x) = label n L_col x := by
      intro x hx
      unfold liftLab label
      ext
      · exact Nat.mod_mod_of_dvd x (Nat.pow_dvd_pow 2 (by omega))
      · rw [Nat.div_div_eq_div_mul, ← pow_add]
        have heq : m - e_m + (n - L_col - (m - e_m)) = n - L_col := by omega
        rw [heq]
    have hlift_mem : ∀ w ∈ cells m e_m, liftLab w ∈ cells n L_col := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨x, hx, rfl⟩
      have hx' : x < 2 ^ m := Finset.mem_range.mp hx
      rw [hlift_eq x hx']
      exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr
        (lt_of_lt_of_le hx' (Nat.pow_le_pow_right (by norm_num) hm_hi)))
    let v_m : Label → ℂ := fun w => v (liftLab w)
    let P_m : Label → Phase m := fun w y => P (liftLab w) (zeroExtendLin hm_hi y)
    have hv_m : ∀ w ∈ cells m e_m, ‖v_m w‖ ≤ 1 := fun w hw => hv _ (hlift_mem w hw)
    have hP_m : ∀ w ∈ cells m e_m, degreeLE d (P_m w) := fun w hw => by
      simpa [P_m] using degreeLE_affine (zeroExtendLin hm_hi) 0 (hP _ (hlift_mem w hw))
    have hsh := shell_estimate_t hbox_spec hsamp_spec ha_gap hc_gap hC_gap hgap_spec hmass hAg hCg hcg
      d hd hKw m hm_ge_N0 v_m P_m hv_m hP_m (2 ^ (m - 1)) (2 ^ m) le_rfl
      (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)) le_rfl
    have hcongr :
        (∑ x ∈ (range (2 ^ m)).filter (fun x => 2 ^ (m - 1) ≤ x ∧ x < 2 ^ m),
          ((weightDn x : ℝ) : ℂ) * v (label n L_col x) * phaseAt (P (label n L_col x)) x) =
        (∑ x ∈ (range (2 ^ m)).filter (fun x => 2 ^ (m - 1) ≤ x ∧ x < 2 ^ m),
          ((weightDn x : ℝ) : ℂ) * v_m (label m e_m x) * phaseAt (P_m (label m e_m x)) x) := by
      refine Finset.sum_congr rfl fun x hx => ?_
      have hx' : x < 2 ^ m := Finset.mem_range.mp (Finset.mem_filter.mp hx).1
      dsimp only [v_m, P_m]
      rw [hlift_eq x hx']
      congr 1; unfold phaseAt phaseVal
      exact congrArg (fun w => (AddCircle.toCircle (P (label n L_col x) w) : ℂ)) (bits_zeroExtend hm_hi hx')
    rw [hcongr]
    have hpow_fac : (2 : ℂ) ^ n = (2 : ℂ) ^ m * (2 : ℂ) ^ (n - m) := by
      rw [← pow_add, Nat.add_sub_cancel' hm_hi]
    rw [hpow_fac, ← div_div, norm_div, norm_pow, Complex.norm_ofNat, div_eq_inv_mul,
        show ((2 : ℝ) ^ (n - m))⁻¹ = (2 : ℝ) ^ (-(n - m : ℤ)) by
          rw [← Int.ofNat_sub hm_hi, zpow_neg, zpow_natCast]]
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine le_trans hsh ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    have hZm := Z_shell_lower hn4 hm_half hm_hi
    have hE_pos : (0 : ℝ) < (E_eta : ℝ) := by positivity
    have : Z n / (4 * (E_eta : ℝ)) ≤ Z m / (2 * (E_eta : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc Z n * (2 * (E_eta : ℝ)) = 2 * Z n * (E_eta : ℝ) := by ring
        _ ≤ Z m * (4 * (E_eta : ℝ)) := by
            have h1 : 2 * Z n ≤ 4 * Z m := by linarith [hZm]
            calc 2 * Z n * (E_eta : ℝ) ≤ 4 * Z m * (E_eta : ℝ) := mul_le_mul_of_nonneg_right h1 (le_of_lt hE_pos)
              _ = Z m * (4 * (E_eta : ℝ)) := by ring
    linarith
  -- Combine `[0, 2^(n - L_col))` and the geometric sum over shells `m ∈ Icc (n - L_col + 1) n`
  rw [hrange_split, add_div]
  calc ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
    _ ≤ Real.exp (-(Z n / (4 * (E_eta : ℝ)))) +
          ∑ m ∈ Finset.Icc (n - L_col + 1) n,
            (2 : ℝ) ^ (-(n - m : ℤ)) * ((C_gap_nat : ℝ) + 4) * Real.exp (-(Z n / (4 * (E_eta : ℝ)))) := by
        apply add_le_add hsmall_le
        rw [Finset.sum_div]
        exact le_trans (norm_sum_le _ _) (Finset.sum_le_sum hshell_each)
    _ ≤ Real.exp (-(Z n / (4 * (E_eta : ℝ)))) +
          2 * (((C_gap_nat : ℝ) + 4) * Real.exp (-(Z n / (4 * (E_eta : ℝ))))) := by
        gcongr
        have hfac : ∑ m ∈ Finset.Icc (n - L_col + 1) n,
              (2 : ℝ) ^ (-(n - m : ℤ)) * ((C_gap_nat : ℝ) + 4) * Real.exp (-(Z n / (4 * (E_eta : ℝ)))) =
            (∑ m ∈ Finset.Icc (n - L_col + 1) n, (1 / 2 : ℝ) ^ (n - m)) *
              (((C_gap_nat : ℝ) + 4) * Real.exp (-(Z n / (4 * (E_eta : ℝ))))) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun m hm => ?_
          have hm_le : m ≤ n := (Finset.mem_Icc.mp hm).2
          rw [← Int.ofNat_sub hm_le, zpow_neg, zpow_natCast, one_div, inv_pow]; ring
        rw [hfac]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have hgeom : ∑ m ∈ Finset.Icc (n - L_col + 1) n, (1 / 2 : ℝ) ^ (n - m) =
            ∑ r ∈ range L_col, (1 / 2 : ℝ) ^ r := by
          refine Finset.sum_bij (fun m _ => n - m) ?_ ?_ ?_ ?_
          · intro m hm; rcases Finset.mem_Icc.mp hm with ⟨h1, h2⟩; exact Finset.mem_range.mpr (by omega)
          · intro m₁ hm₁ m₂ hm₂ h; rcases Finset.mem_Icc.mp hm₁ with ⟨_, h1⟩; rcases Finset.mem_Icc.mp hm₂ with ⟨_, h2⟩; omega
          · intro r hr; have hr' := Finset.mem_range.mp hr
            exact ⟨n - r, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro _ _; rfl
        rw [hgeom, geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
        have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ L_col := by positivity
        have hring : ((1 / 2 : ℝ) ^ L_col - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ L_col := by ring
        linarith
    _ = (2 * (C_gap_nat : ℝ) + 9) * Real.exp (-(Z n / (4 * (E_eta : ℝ)))) := by ring

/-! ## Section 7: Independent prefixes for large `n` -/

set_option maxHeartbeats 1600000 in
/-- Large-`n` case of `D40Bridge.independentPrefixes` (`n ≥ 2 * descentN0`). -/
lemma independent_prefixes_large_n_t
    {K_box W_samp K_samp : ℕ → ℕ}
    (hbox_spec : ∀ (j t smax : ℕ), 2 ≤ j → 1 ≤ t → t ≤ j → 2 ≤ smax →
      let M : ℝ := (K_box (Nat.pair j (Nat.pair t smax)) : ℝ) + 1
      ∀ (m s : Fin t → ℕ), (∀ b, 1 ≤ m b) → (∀ b, 2 ≤ s b ∧ s b ≤ smax) →
        ∀ P : Phase (totalLen m), degreeLE j P →
          cartesianBoxNorm m s (fun x => phaseVal P (concatCyclic m x)) ≤
            M * Real.exp (-(Lcost j (anchoredPhase m P) / M)))
    (hsamp_spec : ∀ (D mκ b₀ S : ℕ), 2 ≤ D →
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
            ∀ (W_fn : ℕ → ℝ),
              (W_fn = ArithmeticFunction.vonMangoldt ∨ W_fn = fun _ => (1 : ℝ)) →
              ‖(∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U ∧ m % 2 = 1),
                  ((W_fn m : ℝ) : ℂ) * E m) / (2 : ℂ) ^ n‖ ≤
                M_const * (n : ℝ) ^ M_const *
                  (M * Real.sqrt u + (M + M₀) * (2 : ℝ) ^ (-(n : ℝ) / M_const)))
    {a_gap c_gap C_gap : ℝ} (ha_gap : 0 < a_gap) (hc_gap : 0 < c_gap) (hC_gap : 0 < C_gap) {Kw : ℝ}
    (hgap_spec : ∀ n : ℕ, 1 ≤ n →
      let k := 8 * n / 25
      let u := 17 * n / 25
      let H : ℝ := (2 : ℝ) ^ u
      ∀ l : ℕ, (l : ℝ) ≤ a_gap * (n : ℝ) → 2 * l ≤ n →
        ∀ (sc : Label → ℂ) (mask : Label → Word n),
          (∀ z ∈ cells n l, ‖sc z‖ ≤ 1) →
          (∀ z ∈ cells n l, ∀ i : Fin n, k ≤ i.val → i.val < u → mask z i = 0) →
          (∀ z ∈ cells n l, ((Finset.univ.filter (fun i : Fin n => mask z i ≠ 0)).card : ℝ) ≤ Z n / (16 * Kw)) →
          ∀ (L U : ℕ) (j : ℤ), 2 ^ (n - 1) ≤ L → L ≤ U → U ≤ 2 ^ n →
            ‖(∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U),
                ((weightDn m : ℝ) : ℂ) *
                  (sc (label n l m) * walshChar (mask (label n l m)) (bits n m)) *
                  eC (((j : ℝ) * (m : ℝ)) / H)) / (2 : ℂ) ^ n‖ ≤
              C_gap * Real.exp (-c_gap * gapY n))
    (hmass : DigitSums.H1A.InternalSpecs.lem_mass)
    {A_gap C_gap_nat c_gap_inv : ℕ}
    (hAg : (2 : ℝ) / a_gap ≤ (A_gap : ℝ))
    (hCg : C_gap ≤ (C_gap_nat : ℝ))
    (hcg : 1 / c_gap ≤ (c_gap_inv : ℝ))
    (d : ℕ) (hd : 1 ≤ d)
    (hKw : 0 < Kw ∧ Kw ≤ (c_gap_inv : ℝ))
    (n : ℕ)
    (hn_large : 2 * descentN0 K_box W_samp K_samp A_gap C_gap_nat c_gap_inv d ≤ n)
    (P : Label → Phase n) (T : Label → ℕ)
    (hP : ∀ z ∈ cells n (width n (descentK K_box W_samp K_samp A_gap C_gap_nat c_gap_inv d)),
      degreeLE d (P z)) :
    let k_d := descentK K_box W_samp K_samp A_gap C_gap_nat c_gap_inv d
    ∑ z ∈ cells n (width n k_d), ‖cellSum (width n k_d) z (P z) 0 (T z)‖ ≤
      scale k_d * Real.exp (-(Z n / scale k_d)) := by
  intro k_d
  set Ad1 := collarRecip W_samp A_gap d d
  set b0 := blockCountBound W_samp A_gap d
  set Ttot := totalTests W_samp A_gap d
  set Mbox := boxScaleBound K_box W_samp A_gap d
  set Msamp := sampScaleBound W_samp K_samp A_gap d
  set Mterm := massBudget Mbox Ttot
  set Wterm := b0 * threshMult Mbox Ttot
  set E_eta := 4 * c_gap_inv * (Mterm + 4 * Wterm + 8 + 1) + 4
  set N0 := descentN0 K_box W_samp K_samp A_gap C_gap_nat c_gap_inv d
  set R := descentBase K_box W_samp K_samp A_gap C_gap_nat c_gap_inv d
  set l := width n k_d
  set L_col := n / (3 * Ad1)
  have hAd1_ge10 : 10 ≤ Ad1 := by
    have hcol_ge10 : ∀ i, 10 ≤ collarRecip W_samp A_gap d i := by
      intro i; induction i with
      | zero => dsimp only [collarRecip]; exact le_max_left _ _
      | succ k ih => dsimp only [collarRecip]; omega
    exact hcol_ge10 d
  have hR_ge : 2 ^ 18 ≤ R := by
    have hE : 1 ≤ E_eta := by dsimp only [E_eta]; omega
    have hs : 1 ≤ Ad1 + Msamp + Ttot + Mbox + Mterm + C_gap_nat + c_gap_inv + 16 := by omega
    dsimp only [R, descentBase]
    calc 2 ^ 18 = 2 ^ 18 * 1 * 1 := by ring
      _ ≤ 2 ^ 18 * E_eta * (Ad1 + Msamp + Ttot + Mbox + Mterm + C_gap_nat + c_gap_inv + 16) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ hE) hs
  have hn1 : 1 ≤ n := by
    have : 2 ^ 18 ≤ N0 := le_trans hR_ge (Nat.le_self_pow (by norm_num) R)
    omega
  have hk_ge_8Ad : 8 * Ad1 + 2 ≤ k_d := le_max_left _ _
  have hk_ge_scale : 8 * E_eta * c_gap_inv + 8 * C_gap_nat + 32 ≤ k_d :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have hl_le_Lcol : l ≤ L_col := by
    dsimp only [l, width, L_col]
    exact Nat.div_le_div_left (by omega) (by omega)
  have hLcol_le_n : L_col ≤ n := Nat.div_le_self _ _
  have hl_le_nL : l ≤ n - L_col := by
    have hLcol_le30 : L_col ≤ n / 30 := by
      dsimp only [L_col]
      exact Nat.div_le_div_left (by omega) (by norm_num)
    omega
  -- Round `T z` down to a multiple of `2^(n - L_col)`: `T' z := (T z / 2^(n - L_col)) * 2^(n - L_col)`.
  let T' : Label → ℕ := fun z => (T z / 2 ^ (n - L_col)) * 2 ^ (n - L_col)
  have hT'_le : ∀ z, T' z ≤ T z := fun z => Nat.div_mul_le_self _ _
  have hT_sub_T' : ∀ z, T z - T' z < 2 ^ (n - L_col) := by
    intro z; dsimp only [T']
    have hmul : (T z / 2 ^ (n - L_col)) * 2 ^ (n - L_col) = 2 ^ (n - L_col) * (T z / 2 ^ (n - L_col)) :=
      mul_comm _ _
    have := Nat.mod_add_div (T z) (2 ^ (n - L_col))
    have := Nat.mod_lt (T z) (by positivity : 0 < 2 ^ (n - L_col))
    omega
  -- Split `cellSum l z (P z) 0 (T z) = cellSum l z (P z) 0 (T' z) + cellSum l z (P z) (T' z) (T z)`
  have hsplit : ∑ z ∈ cells n l, ‖cellSum l z (P z) 0 (T z)‖ ≤
      (∑ z ∈ cells n l, ‖cellSum l z (P z) 0 (T' z)‖) +
      (∑ z ∈ cells n l, ‖cellSum l z (P z) (T' z) (T z)‖) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun z _ => ?_
    have heq : cellSum l z (P z) 0 (T z) = cellSum l z (P z) 0 (T' z) + cellSum l z (P z) (T' z) (T z) := by
      rw [D40Bridge.sub_prefix (hT'_le z)]; ring
    rw [heq]; exact norm_add_le _ _
  -- Main term: rotate and lift to `L_col`-cells, then apply `common_interval_estimate_t`.
  have hmain : ∑ z ∈ cells n l, ‖cellSum l z (P z) 0 (T' z)‖ ≤
      (2 * (C_gap_nat : ℝ) + 9) * Real.exp (-(Z n / (4 * (E_eta : ℝ)))) := by
    obtain ⟨rot, hrot_le, hrot_eq⟩ := sum_norm_eq_norm_sum_rot (cells n l)
      (fun z => cellSum l z (P z) 0 (T' z))
    rw [hrot_eq]
    let projL (w : Label) : Label := (w.1 % 2 ^ l, w.2 / 2 ^ (L_col - l))
    have hprojL_eq : ∀ x, projL (label n L_col x) = label n l x := by
      intro x; unfold projL label; ext
      · exact Nat.mod_mod_of_dvd x (Nat.pow_dvd_pow 2 hl_le_Lcol)
      · rw [Nat.div_div_eq_div_mul, ← pow_add, show (n - L_col) + (L_col - l) = n - l by omega]
    have hprojL_mem : ∀ w ∈ cells n L_col, projL w ∈ cells n l := by
      intro w hw; rcases Finset.mem_image.mp hw with ⟨x, hx, rfl⟩
      rw [hprojL_eq x]; exact Finset.mem_image_of_mem _ hx
    let v_col : Label → ℂ := fun w =>
      if w.2 < T (projL w) / 2 ^ (n - L_col) then rot (projL w) else 0
    let P_col : Label → Phase n := fun w => P (projL w)
    have hv_col : ∀ w ∈ cells n L_col, ‖v_col w‖ ≤ 1 := by
      intro w hw; dsimp only [v_col]; split_ifs
      · exact hrot_le _ (hprojL_mem w hw)
      · simp
    have hP_col : ∀ w ∈ cells n L_col, degreeLE d (P_col w) := fun w hw => hP _ (hprojL_mem w hw)
    have hsum_id : ∑ z ∈ cells n l, rot z * cellSum l z (P z) 0 (T' z) =
        (∑ x ∈ range (2 ^ n),
          ((weightDn x : ℝ) : ℂ) * v_col (label n L_col x) * phaseAt (P_col (label n L_col x)) x) /
        (2 : ℂ) ^ n := by
      have h1 : ∑ z ∈ cells n l, rot z * cellSum l z (P z) 0 (T' z) =
          ∑ x ∈ range (2 ^ n), rot (label n l x) * inInterval (P (label n l x)) 0 (T' (label n l x)) x := by
        unfold cellSum
        simp_rw [Finset.mul_sum]
        rw [← Finset.sum_fiberwise_of_maps_to (g := label n l) (t := cells n l)
          (fun x hx => Finset.mem_image_of_mem _ hx)]
        refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun x hx => ?_
        rw [(Finset.mem_filter.mp hx).2]
      rw [h1, Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ => ?_
      dsimp only [v_col, P_col]
      rw [hprojL_eq x]
      unfold inInterval term
      have hiff : (0 ≤ x ∧ x < T' (label n l x)) ↔
          (label n L_col x).2 < T (label n l x) / 2 ^ (n - L_col) := by
        simp only [Nat.zero_le, true_and, T', label]
        exact (Nat.div_lt_iff_lt_mul (by positivity : 0 < 2 ^ (n - L_col))).symm
      by_cases hlt : x < T' (label n l x)
      · have h2 : (label n L_col x).2 < T (label n l x) / 2 ^ (n - L_col) :=
          hiff.mp ⟨Nat.zero_le _, hlt⟩
        simp only [Nat.zero_le, hlt, and_self, ↓reduceIte, h2]
        unfold phaseAt phaseVal weightDn; ring
      · have h2 : ¬ ((label n L_col x).2 < T (label n l x) / 2 ^ (n - L_col)) :=
          fun hc => hlt (hiff.mpr hc).2
        simp [hlt, h2]
    rw [hsum_id]
    exact common_interval_estimate_t hbox_spec hsamp_spec ha_gap hc_gap hC_gap hgap_spec hmass hAg hCg hcg
      d hd hKw n hn_large v_col P_col hv_col hP_col
  -- Remainder term: each cell `z ∈ cells n l` has at most `2^(n - L_col - l) + 1` points in `[T' z, T z)`.
  have hrem : ∑ z ∈ cells n l, ‖cellSum l z (P z) (T' z) (T z)‖ ≤
      Real.exp (-(Z n / (4 * (E_eta : ℝ)))) := by
    have hcell_rem : ∀ z ∈ cells n l,
        ‖cellSum l z (P z) (T' z) (T z)‖ ≤
          (((2 ^ (n - L_col - l) + 1 : ℕ) : ℝ) * ((n : ℝ) + 2)) / (2 : ℝ) ^ n := by
      intro z _
      unfold cellSum
      let S_z := (range (2 ^ n)).filter (fun m => label n l m = z ∧ T' z ≤ m ∧ m < T z)
      have hcard_Sz : S_z.card ≤ 2 ^ (n - L_col - l) + 1 := by
        -- Map `m ∈ S_z` injectively to `(m - T' z) / 2^l < 2^(n - L_col - l) + 1`
        have hinj : S_z.card ≤ (range (2 ^ (n - L_col - l) + 1)).card := by
          apply Finset.card_le_card_of_injOn (fun m => (m - T' z) / 2 ^ l)
          · intro m hm
            rcases Finset.mem_filter.mp hm with ⟨_, _, h1, h2⟩
            simp only [Finset.mem_range]
            have hlt : m - T' z < 2 ^ (n - L_col) := by have := hT_sub_T' z; omega
            have hpow : 2 ^ (n - L_col) = 2 ^ (n - L_col - l) * 2 ^ l := by
              rw [← pow_add, Nat.sub_add_cancel hl_le_nL]
            have hdiv : (m - T' z) / 2 ^ l < 2 ^ (n - L_col - l) :=
              Nat.div_lt_of_lt_mul (by linarith)
            exact Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_lt hdiv))
          · intro m₁ hm₁ m₂ hm₂ heq
            dsimp only at heq
            rcases Finset.mem_filter.mp hm₁ with ⟨_, hlab1, h11, _⟩
            rcases Finset.mem_filter.mp hm₂ with ⟨_, hlab2, h21, _⟩
            have hmod : m₁ % 2 ^ l = m₂ % 2 ^ l := by
              have h1 := congr_arg Prod.fst hlab1; have h2 := congr_arg Prod.fst hlab2
              unfold label at h1 h2; omega
            have hmod_sub : (m₁ - T' z) % 2 ^ l = (m₂ - T' z) % 2 ^ l := by
              -- Since `T' z` is a multiple of `2^(n - L_col)` and `l ≤ n - L_col`, `2^l ∣ T' z`!
              have hdvd : 2 ^ l ∣ T' z := dvd_mul_of_dvd_right (Nat.pow_dvd_pow 2 hl_le_nL) _
              rcases hdvd with ⟨q, hq⟩
              have h1 : m₁ = (m₁ - T' z) + 2 ^ l * q := by omega
              have h2 : m₂ = (m₂ - T' z) + 2 ^ l * q := by omega
              have hm1 : m₁ % 2 ^ l = (m₁ - T' z) % 2 ^ l := by
                conv_lhs => rw [h1, Nat.add_mul_mod_self_left]
              have hm2 : m₂ % 2 ^ l = (m₂ - T' z) % 2 ^ l := by
                conv_lhs => rw [h2, Nat.add_mul_mod_self_left]
              omega
            have hd1 := Nat.div_add_mod (m₁ - T' z) (2 ^ l)
            have hd2 := Nat.div_add_mod (m₂ - T' z) (2 ^ l)
            rw [heq, hmod_sub] at hd1
            omega
        simpa using hinj
      have hsum_eq : ∑ m ∈ (range (2 ^ n)).filter (fun m => label n l m = z),
            inInterval (P z) (T' z) (T z) m =
          ∑ m ∈ S_z, term (P z) m := by
        rw [← Finset.sum_subset (s₁ := S_z)]
        · refine Finset.sum_congr rfl fun m hm => ?_
          rcases Finset.mem_filter.mp hm with ⟨_, _, h1, h2⟩
          simp [inInterval, h1, h2]
        · intro m hm; rcases Finset.mem_filter.mp hm with ⟨h1, h2, _, _⟩
          exact Finset.mem_filter.mpr ⟨h1, h2⟩
        · intro m hm hnot
          rcases Finset.mem_filter.mp hm with ⟨h1, h2⟩
          have hnot' : ¬ (T' z ≤ m ∧ m < T z) := fun h => hnot (Finset.mem_filter.mpr ⟨h1, h2, h.1, h.2⟩)
          simp [inInterval, hnot']
      rw [hsum_eq]
      calc ‖∑ m ∈ S_z, term (P z) m‖ ≤ ∑ m ∈ S_z, ‖term (P z) m‖ := norm_sum_le _ _
        _ ≤ ∑ _m ∈ S_z, ((n : ℝ) + 2) / (2 : ℝ) ^ n := by
            refine Finset.sum_le_sum fun m hm => ?_
            have hm_lt : m < 2 ^ n := Finset.mem_range.mp (Finset.mem_filter.mp hm).1
            unfold term
            rw [norm_div, norm_mul, norm_pow, Complex.norm_ofNat, Complex.norm_real,
                Real.norm_eq_abs, Circle.norm_coe, mul_one]
            exact div_le_div_of_nonneg_right (weightDn_abs_le hm_lt) (by positivity)
        _ = (S_z.card : ℝ) * (((n : ℝ) + 2) / (2 : ℝ) ^ n) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (((2 ^ (n - L_col - l) + 1 : ℕ) : ℝ) * ((n : ℝ) + 2)) / (2 : ℝ) ^ n := by
            have hcardR : (S_z.card : ℝ) ≤ ((2 ^ (n - L_col - l) + 1 : ℕ) : ℝ) := by
              exact_mod_cast hcard_Sz
            have hnn : (0 : ℝ) ≤ (n : ℝ) + 2 := by positivity
            calc (S_z.card : ℝ) * (((n : ℝ) + 2) / (2 : ℝ) ^ n)
                = ((S_z.card : ℝ) * ((n : ℝ) + 2)) / (2 : ℝ) ^ n := by ring
              _ ≤ (((2 ^ (n - L_col - l) + 1 : ℕ) : ℝ) * ((n : ℝ) + 2)) / (2 : ℝ) ^ n :=
                div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcardR hnn) (by positivity)
    have hcells_card : (cells n l).card ≤ 2 ^ (2 * l) := by
      unfold cells
      have hsub : (range (2 ^ n)).image (label n l) ⊆ range (2 ^ l) ×ˢ range (2 ^ l) := by
        intro z hz; rcases Finset.mem_image.mp hz with ⟨m, hm, rfl⟩
        have hm' : m < 2 ^ n := Finset.mem_range.mp hm
        unfold label
        refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by positivity)),
          Finset.mem_range.mpr (Nat.div_lt_of_lt_mul (by
            rw [← pow_add, Nat.sub_add_cancel (le_trans hl_le_Lcol hLcol_le_n)]; exact hm'))⟩
      calc ((range (2 ^ n)).image (label n l)).card ≤ (range (2 ^ l) ×ˢ range (2 ^ l)).card :=
            Finset.card_le_card hsub
        _ = 2 ^ l * 2 ^ l := by simp
        _ = 2 ^ (2 * l) := by rw [← pow_add, two_mul]
    have hsum_rem : ∑ z ∈ cells n l, ‖cellSum l z (P z) (T' z) (T z)‖ ≤
        2 * ((n : ℝ) + 2) / (2 : ℝ) ^ (L_col - l) := by
      calc ∑ z ∈ cells n l, ‖cellSum l z (P z) (T' z) (T z)‖
          ≤ ∑ _z ∈ cells n l, (((2 ^ (n - L_col - l) + 1 : ℕ) : ℝ) * ((n : ℝ) + 2)) / (2 : ℝ) ^ n :=
            Finset.sum_le_sum hcell_rem
        _ = ((cells n l).card : ℝ) * ((((2 ^ (n - L_col - l) + 1 : ℕ) : ℝ) * ((n : ℝ) + 2)) / (2 : ℝ) ^ n) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 : ℝ) ^ (2 * l) * (((2 * (2 : ℝ) ^ (n - L_col - l)) * ((n : ℝ) + 2)) / (2 : ℝ) ^ n) := by
            have h2p : ((2 ^ (n - L_col - l) + 1 : ℕ) : ℝ) ≤ 2 * (2 : ℝ) ^ (n - L_col - l) := by
              have : (1 : ℝ) ≤ (2 : ℝ) ^ (n - L_col - l) := one_le_pow₀ (by norm_num)
              push_cast; linarith
            gcongr; exact_mod_cast hcells_card
        _ = 2 * ((n : ℝ) + 2) / (2 : ℝ) ^ (L_col - l) := by
            have hpow : (2 : ℝ) ^ n = (2 : ℝ) ^ (2 * l) * (2 : ℝ) ^ (n - L_col - l) * (2 : ℝ) ^ (L_col - l) := by
              rw [← pow_add, ← pow_add]; congr 1; omega
            rw [hpow]; field_simp [show (2 : ℝ) ^ (2 * l) ≠ 0 by positivity,
              show (2 : ℝ) ^ (n - L_col - l) ≠ 0 by positivity,
              show (2 : ℝ) ^ (L_col - l) ≠ 0 by positivity]
    -- Bound `2 * (n + 2) / 2^(L_col - l) ≤ exp(-Z n / (4 * E_eta))` using `L_col - l ≥ n / (6 * Ad1)`
    refine le_trans hsum_rem ?_
    have hdiff_ge : (n : ℝ) / (6 * (Ad1 : ℝ)) ≤ ((L_col - l : ℕ) : ℝ) := by
      have h1 : (n : ℝ) / (3 * (Ad1 : ℝ)) - 1 ≤ (L_col : ℝ) := by
        have hlt := Nat.lt_div_mul_add (by omega : 0 < 3 * Ad1) (a := n)
        have hlt' : n < (L_col + 1) * (3 * Ad1) := by
          calc n < L_col * (3 * Ad1) + 3 * Ad1 := hlt
            _ = (L_col + 1) * (3 * Ad1) := by ring
        have hcast : (n : ℝ) < ((L_col : ℝ) + 1) * (3 * (Ad1 : ℝ)) := by exact_mod_cast hlt'
        rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]; linarith
      have h2 : (l : ℝ) ≤ (n : ℝ) / (8 * (Ad1 : ℝ)) := by
        have hdiv : (l : ℝ) ≤ (n : ℝ) / (k_d : ℝ) := by
          have hkd_pos : (0 : ℝ) < (k_d : ℝ) := by exact_mod_cast (show 0 < k_d by omega)
          rw [le_div_iff₀ hkd_pos]
          dsimp only [l, width]
          calc ((n / (k_d + 2) : ℕ) : ℝ) * (k_d : ℝ)
              ≤ ((n / (k_d + 2) : ℕ) : ℝ) * ((k_d + 2 : ℕ) : ℝ) :=
                mul_le_mul_of_nonneg_left (by exact_mod_cast (Nat.le_add_right k_d 2)) (by positivity)
            _ = (((n / (k_d + 2)) * (k_d + 2) : ℕ) : ℝ) := by rw [Nat.cast_mul]
            _ ≤ (n : ℝ) := Nat.cast_le.mpr (Nat.div_mul_le_self n (k_d + 2))
        have hk8 : (8 * (Ad1 : ℝ)) ≤ (k_d : ℝ) := by exact_mod_cast (le_trans (by omega) hk_ge_8Ad)
        exact le_trans hdiv (div_le_div_of_nonneg_left (by positivity) (by positivity) hk8)
      have h3 : 48 * (Ad1 : ℝ) ≤ (n : ℝ) := by
        have hAdR : Ad1 ≤ R :=
          le_trans (by omega) (le_trans (Nat.le_mul_of_pos_left _ (by omega : 0 < 2 ^ 18 * E_eta)) le_rfl)
        have h48R : 48 * R ≤ R ^ 16 := by
          calc 48 * R ≤ R * R := Nat.mul_le_mul_right R (le_trans (by norm_num) hR_ge)
            _ = R ^ 2 := by ring
            _ ≤ R ^ 16 := Nat.pow_le_pow_right (le_trans (by norm_num) hR_ge) (by norm_num)
        have h48Ad : 48 * Ad1 ≤ R ^ 16 := le_trans (Nat.mul_le_mul_left 48 hAdR) h48R
        have hR16_N0 : R ^ 16 ≤ N0 := by dsimp only [R, N0, descentN0]; exact le_rfl
        exact_mod_cast le_trans h48Ad (le_trans hR16_N0 (le_trans (by omega : N0 ≤ 2 * N0) hn_large))
      have hcast_sub : ((L_col - l : ℕ) : ℝ) = (L_col : ℝ) - (l : ℝ) := Nat.cast_sub hl_le_Lcol
      rw [hcast_sub]
      have h4 : (n : ℝ) / (3 * (Ad1 : ℝ)) - 1 - (n : ℝ) / (8 * (Ad1 : ℝ)) ≥ (n : ℝ) / (6 * (Ad1 : ℝ)) := by
        have hAd_pos : (0 : ℝ) < (Ad1 : ℝ) := by positivity
        have hcalc : (n : ℝ) / (3 * (Ad1 : ℝ)) - (n : ℝ) / (8 * (Ad1 : ℝ)) - (n : ℝ) / (6 * (Ad1 : ℝ)) =
            (n : ℝ) / (24 * (Ad1 : ℝ)) := by field_simp; ring
        have hge2 : (2 : ℝ) ≤ (n : ℝ) / (24 * (Ad1 : ℝ)) := by
          rw [le_div_iff₀ (by positivity)]; linarith
        linarith
      linarith
    have hlog_ge1 : 1 ≤ Real.log (2 * (n : ℝ)) := by
      have : Real.exp 1 ≤ 2 * (n : ℝ) := by
        have : 2 ^ 18 ≤ n := le_trans hR_ge
          (le_trans (Nat.le_self_pow (by norm_num) R) (le_trans (by omega : N0 ≤ 2 * N0) hn_large))
        have hn' : (2 ^ 18 : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
        linarith [Real.exp_one_lt_d9]
      exact (Real.le_log_iff_exp_le (by positivity)).mpr this
    have hZ_le : Z n ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
      unfold Z; exact div_le_self (by positivity) (Real.one_le_rpow hlog_ge1 (by norm_num))
    have hlog2n : Real.log (2 * ((n : ℝ) + 2)) ≤ 2 * (n : ℝ) ^ (1 / 4 : ℝ) := by
      have h1 : 2 * ((n : ℝ) + 2) ≤ (2 * (n : ℝ)) ^ 2 := by
        have hn2 : (4 : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast le_trans (by norm_num : 4 ≤ 2 ^ 18)
            (le_trans hR_ge (le_trans (Nat.le_self_pow (by norm_num) R) (le_trans (by omega : N0 ≤ 2 * N0) hn_large)))
        calc 2 * ((n : ℝ) + 2) ≤ 2 * ((n : ℝ) + (n : ℝ)) := by linarith
          _ = 4 * (n : ℝ) := by ring
          _ ≤ (n : ℝ) * (4 * (n : ℝ)) := le_mul_of_one_le_left (by positivity) (by linarith)
          _ = (2 * (n : ℝ)) ^ 2 := by ring
      have h2 : Real.log (2 * ((n : ℝ) + 2)) ≤ 2 * Real.log (2 * (n : ℝ)) := by
        calc Real.log (2 * ((n : ℝ) + 2)) ≤ Real.log ((2 * (n : ℝ)) ^ 2) := Real.log_le_log (by positivity) h1
          _ = 2 * Real.log (2 * (n : ℝ)) := by rw [Real.log_pow]; norm_num
      have h3 : Real.log (2 * (n : ℝ)) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
        have h32 := log_le_rpow_sixteenth hn1
        have hn232 : (2 ^ 32 : ℝ) ≤ (n : ℝ) := by
          have h232 : 2 ^ 32 ≤ R ^ 16 := by
            calc 2 ^ 32 ≤ (2 ^ 18) ^ 16 := by rw [← Nat.pow_mul]; exact Nat.pow_le_pow_right (by norm_num) (by norm_num)
              _ ≤ R ^ 16 := Nat.pow_le_pow_left hR_ge 16
          exact_mod_cast le_trans h232 (le_trans (le_rfl : R ^ 16 ≤ N0) (le_trans (by omega : N0 ≤ 2 * N0) hn_large))
        have h32' : (32 : ℝ) ≤ (n : ℝ) ^ (3 / 16 : ℝ) := by
          calc (32 : ℝ) = (2 ^ (5 : ℝ)) := by norm_num
            _ ≤ (2 ^ (32 : ℝ)) ^ (3 / 16 : ℝ) := by
                rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
                exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = ((2 ^ 32 : ℝ)) ^ (3 / 16 : ℝ) := by norm_num
            _ ≤ (n : ℝ) ^ (3 / 16 : ℝ) := Real.rpow_le_rpow (by positivity) hn232 (by norm_num)
        calc Real.log (2 * (n : ℝ)) ≤ 32 * (n : ℝ) ^ (1 / 16 : ℝ) := h32
          _ ≤ (n : ℝ) ^ (3 / 16 : ℝ) * (n : ℝ) ^ (1 / 16 : ℝ) := mul_le_mul_of_nonneg_right h32' (by positivity)
          _ = (n : ℝ) ^ (1 / 4 : ℝ) := by rw [← Real.rpow_add (by positivity)]; norm_num
      linarith
    have hAd_n34 : 36 * (Ad1 : ℝ) ≤ (n : ℝ) ^ (3 / 4 : ℝ) := by
      have hR16 : (R : ℝ) ^ 16 ≤ (n : ℝ) := by
        exact_mod_cast le_trans (le_rfl : R ^ 16 ≤ N0) (le_trans (by omega : N0 ≤ 2 * N0) hn_large)
      have hR12 : (R : ℝ) ^ 12 ≤ (n : ℝ) ^ (3 / 4 : ℝ) := by
        calc (R : ℝ) ^ 12 = ((R : ℝ) ^ (16 : ℕ)) ^ (3 / 4 : ℝ) := by
              rw [← Real.rpow_natCast (R : ℝ) 12, ← Real.rpow_natCast (R : ℝ) 16, ← Real.rpow_mul (Nat.cast_nonneg R)]; norm_num
          _ ≤ (n : ℝ) ^ (3 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) hR16 (by norm_num)
      have hR36 : (36 : ℝ) ≤ (R : ℝ) := by
        have : (2 ^ 18 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR_ge
        linarith
      have hR1 : (1 : ℝ) ≤ (R : ℝ) := by linarith
      have hAdR : (Ad1 : ℝ) ≤ (R : ℝ) := by
        have : Ad1 ≤ R := le_trans (by omega) (le_trans (Nat.le_mul_of_pos_left _ (by omega : 0 < 2 ^ 18 * E_eta)) le_rfl)
        exact_mod_cast this
      calc 36 * (Ad1 : ℝ) ≤ (R : ℝ) * (R : ℝ) := mul_le_mul hR36 hAdR (by positivity) (by positivity)
        _ = (R : ℝ) ^ 2 := by ring
        _ ≤ (R : ℝ) ^ 12 := pow_le_pow_right₀ hR1 (by norm_num)
        _ ≤ (n : ℝ) ^ (3 / 4 : ℝ) := hR12
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hcomb : Real.log (2 * ((n : ℝ) + 2)) + Z n / (4 * (E_eta : ℝ)) ≤
        ((L_col - l : ℕ) : ℝ) * Real.log 2 := by
      have hE4 : Z n / (4 * (E_eta : ℝ)) ≤ Z n :=
        div_le_self (le_of_lt (Z_pos hn1)) (by exact_mod_cast (show 1 ≤ 4 * E_eta by omega))
      have h3n14 : 3 * (n : ℝ) ^ (1 / 4 : ℝ) ≤ (n : ℝ) / (12 * (Ad1 : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]
        calc 3 * (n : ℝ) ^ (1 / 4 : ℝ) * (12 * (Ad1 : ℝ))
            = (36 * (Ad1 : ℝ)) * (n : ℝ) ^ (1 / 4 : ℝ) := by ring
          _ ≤ (n : ℝ) ^ (3 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) :=
              mul_le_mul_of_nonneg_right hAd_n34 (by positivity)
          _ = (n : ℝ) := by rw [← Real.rpow_add (by positivity)]; norm_num
      have hLlog2 : (n : ℝ) / (12 * (Ad1 : ℝ)) ≤ ((L_col - l : ℕ) : ℝ) * Real.log 2 := by
        calc (n : ℝ) / (12 * (Ad1 : ℝ)) = ((n : ℝ) / (6 * (Ad1 : ℝ))) * (1 / 2 : ℝ) := by ring
          _ ≤ ((L_col - l : ℕ) : ℝ) * Real.log 2 := mul_le_mul hdiff_ge hlog2 (by norm_num) (by positivity)
      linarith
    rw [div_le_iff₀ (by positivity),
        show (2 : ℝ) ^ (L_col - l) = Real.exp (((L_col - l : ℕ) : ℝ) * Real.log 2) by
          rw [← Real.log_pow, Real.exp_log (by positivity)],
        ← Real.exp_add,
        show 2 * ((n : ℝ) + 2) = Real.exp (Real.log (2 * ((n : ℝ) + 2))) from (Real.exp_log (by positivity)).symm]
    exact Real.exp_le_exp.mpr (by linarith)
  -- Final combination: `(2 * C_gap_nat + 10) * exp(-Z n / (4 * E_eta)) ≤ scale k_d * exp(-Z n / scale k_d)`
  have hcomb_final : (2 * (C_gap_nat : ℝ) + 10) * Real.exp (-(Z n / (4 * (E_eta : ℝ)))) ≤
      scale k_d * Real.exp (-(Z n / scale k_d)) := by
    have hsc_ge1 : (2 * (C_gap_nat : ℝ) + 10) ≤ scale k_d := by
      unfold scale
      have : 2 * C_gap_nat + 10 ≤ k_d := by omega
      have hcast : (2 * (C_gap_nat : ℝ) + 10) ≤ (k_d : ℝ) := by exact_mod_cast this
      linarith
    have hsc_ge2 : 4 * (E_eta : ℝ) ≤ scale k_d := by
      unfold scale
      have : 4 * E_eta ≤ k_d := by
        have hc1 : 1 ≤ c_gap_inv := by
          by_contra h0; push_neg at h0
          have hc0 : c_gap_inv = 0 := by omega
          rw [hc0] at hcg; simp at hcg
          have : 0 < 1 / c_gap := by positivity
          linarith
        calc 4 * E_eta ≤ 8 * E_eta * 1 := by omega
          _ ≤ 8 * E_eta * c_gap_inv := Nat.mul_le_mul_left (8 * E_eta) hc1
          _ ≤ k_d := by omega
      have hcast : 4 * (E_eta : ℝ) ≤ (k_d : ℝ) := by exact_mod_cast this
      linarith
    have hexp_le : Real.exp (-(Z n / (4 * (E_eta : ℝ)))) ≤ Real.exp (-(Z n / scale k_d)) := by
      apply Real.exp_le_exp.mpr
      have := div_le_div_of_nonneg_left (le_of_lt (Z_pos hn1)) (by positivity) hsc_ge2
      linarith
    exact mul_le_mul hsc_ge1 hexp_le (le_of_lt (Real.exp_pos _)) (by unfold scale; positivity)
  linarith [hsplit, hmain, hrem, hcomb_final]


end

end GapCloseDescent
