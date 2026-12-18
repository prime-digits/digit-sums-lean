import DigitSums.H4P.HL.E.R9b_Forms
import DigitSums.H4P.HL.E.R9b_Params
import DigitSums.H4P.HL.E.R9_Top

/-!
# Node R9.6a (Duet E seat r9): `StripBound` from `lem:majorant-m4`

Paper: H4 v7.3 (`duetE-work/T2/h4v73.tex`), proof of `lem:transfer-T1`, Step 6 (l.349): the
inner averages of `g 1_{[N_*]}` differ from those of `g` only for `x` in two strips of length
`q L_0`; "there Cauchy–Schwarz and Lemma `lem:majorant-m4` (forms `x + qt, x + qt'`, `x` in the
strip) bound the average square by `O(1)`".

`stripBound_of_majorant` proves R9_Defs' `StripBound` from `MajorantM4` (Duet D's statement of the
forms condition, `D/R8_Majorant.lean`) with `L_max ≥ 2`, `C ≥ max(2, D_*)`, and R15's hypotheses
on `w`. Per `(y, u, q)` the strip sum is `≤ 4 q L_0 / N_*` (two pieces, each `≤ 2 q L_0` by
`formsAvg_le_two`), and `q L_0 ≤ W^{-(D_*+k)/κ} N_*` (`r9Params`).

Remark on the paper's wording: the strip `[1 - qL_0, 0]` lies **outside** `[1, N_*]`, so the
`x`-interval fed to `lem:majorant-m4` must be shifted (`e = -qL_0`, `x ∈ [1, qL_0]`); the
lemma's intervals are subsets of `[1, N_TZ]`. This is what `piece_le_r9` does.
-/

open Finset Filter Real
open H4P.SpecHL H4P.HL2a H4P.HL H4P.HL.C3 H4P.HL.D.R15 H4P.HL.D.R8

namespace H4P.HL.E.R9

/-- `1 ≤ A^C` for `C ≥ 0`. -/
theorem one_le_Apar_rpow (κ : ℝ) (hκ : 0 < κ) (w : ℕ) (Cc : ℝ) (hC : 0 ≤ Cc) :
    1 ≤ Apar κ w ^ Cc := by
  have hW1 : (1 : ℝ) ≤ primorial w := by exact_mod_cast HL2a.primorial_pos w
  unfold Apar
  exact Real.one_le_rpow (Real.one_le_rpow hW1 (by positivity)) hC

/-- `q ≤ A^{D_*} ≤ A^C` for `C ≥ D_*`. -/
theorem le_Apar_rpow_of_le_qMax (K : KappaData) (κ : ℝ) (hκ : 0 < κ) (w : ℕ) (Cc : ℝ)
    (hC : (K.Dstar : ℝ) ≤ Cc) (q : ℕ) (hq : (q : ℝ) ≤ qMax K κ w) :
    (q : ℝ) ≤ Apar κ w ^ Cc := by
  have hW1 : (1 : ℝ) ≤ primorial w := by exact_mod_cast HL2a.primorial_pos w
  have hA1 : 1 ≤ Apar κ w := by unfold Apar; exact Real.one_le_rpow hW1 (by positivity)
  refine hq.trans ?_
  show Apar κ w ^ (K.Dstar : ℝ) ≤ Apar κ w ^ Cc
  exact Real.rpow_le_rpow_of_exponent_le hA1 hC

/-- `μ 1_{[N]} ≤ μ(u + (· mod N_TZ))` pointwise, for `N ≤ N_TZ`. -/
theorem abs_mu_ind_le (χ : ℝ → ℝ) (κ : ℝ) (w H b r k : ℕ) (y u : ℤ) (N Ntz : ℕ)
    (hNp : N ≤ Ntz) (hR : 1 ≤ Rpar κ w H) (n : ℤ) :
    |mu χ κ w H b r k y u n * indN N n| ≤
      1 * muP χ w (Rpar κ w H) (bJ b r k) y (u + wrapN Ntz n) := by
  have hμw := muP_ge χ w (Rpar κ w H) hR (bJ b r k) y (u + wrapN Ntz n)
  by_cases hn : 1 ≤ n ∧ n ≤ (N : ℤ)
  · rw [indN_eq_one hn, mul_one, one_mul, wrapN_of_mem_r9 hNp hn]
    have hμ := muP_ge χ w (Rpar κ w H) hR (bJ b r k) y (u + n)
    unfold mu
    rw [abs_of_nonneg (by linarith)]
  · have h0 : indN N n = 0 := by unfold indN; rw [if_neg hn]
    rw [h0, mul_zero, abs_zero]
    linarith

/-- **Node R9.6a: `StripBound` from `MajorantM4`.** PROVED from `MajorantM4` (an open node of
R8) with `L_max ≥ 2`, `C ≥ 2`, `C ≥ D_*`, for `κ > 0`, `1 ≤ k ≤ d`, `η > 0`, `w → ∞`,
`W ≤ log X`. -/
theorem stripBound_of_majorant (K : KappaData) (κ : ℝ) (hκ : 0 < κ) (χ : ℝ → ℝ) (d k : ℕ)
    (hk : 1 ≤ k) (hkd : k ≤ d) (η : ℝ) (hη : 0 < η) (w : ℝ → ℕ) (hw : Tendsto w atTop atTop)
    (hWlog : ∀ᶠ X : ℝ in atTop, (primorial (w X) : ℝ) ≤ Real.log X) (Lmax Cc : ℝ)
    (hL2 : 2 ≤ Lmax) (hC2 : 2 ≤ Cc) (hCD : (K.Dstar : ℝ) ≤ Cc)
    (hM : MajorantM4 d η Lmax Cc κ χ w) : StripBound K κ χ d k η w := by
  intro ε₃ hε₃
  have hd : 1 ≤ d := le_trans hk hkd
  filter_upwards [hM 1 one_pos,
    r9Params K κ hκ 1 le_rfl d k hk hkd η hη w hw hWlog (ε₃ / 4) (by positivity)]
    with X hMX hPX
  intro H b r hv y hy u hu q hq1 hqM
  obtain ⟨hR1, hL1, -, hLs, -, -, -, hN1, hqf⟩ := hPX H b r hv
  obtain ⟨hqLε, hqLN⟩ := hqf q hqM
  set N := Ns d (w X) H with hNdef
  set L := L0 K κ k (w X) H with hLdef
  obtain ⟨p, hp, hp1, hp2⟩ := Nat.exists_prime_lt_and_le_two_mul (8 * N) (by omega)
  have hNp : N ≤ p := by omega
  have hA1 := one_le_Apar_rpow κ hκ (w X) Cc (by linarith)
  have hqA := le_Apar_rpow_of_le_qMax K κ hκ (w X) Cc hCD q hqM
  set g : ℤ → ℝ := fun n => mu χ κ (w X) H b r k y u n * indN N n with hgdef
  have hg : ∀ n, |g n| ≤ 1 * muP χ (w X) (Rpar κ (w X) H) (bJ b r k) y (u + wrapN p n) :=
    fun n => abs_mu_ind_le χ κ (w X) H b r k y u N p hNp hR1 n
  have hqL : L ≤ q * L := Nat.le_mul_of_pos_left _ hq1
  have hqLpos : 0 < q * L := Nat.mul_pos hq1 hL1
  have hqLz : ((q * L : ℕ) : ℤ) ≤ N := by exact_mod_cast hqLN
  have hNpz : (N : ℤ) ≤ p := by exact_mod_cast hNp
  have hLsI : (2 * (Hp (w X) H : ℝ)) ^ (1 / 2 : ℝ) ≤ ((q * L : ℕ) : ℝ) :=
    hLs.trans (by exact_mod_cast hqL)
  have hLp : L ≤ p := hqL.trans (hqLN.trans hNp)
  -- right piece `(N - qL, N]`, shift `0`
  set Ir : Finset ℤ := Icc ((N : ℤ) - (q * L : ℕ) + 1) N with hIrdef
  have hIr : #Ir = q * L := by simp only [Ir, Int.card_Icc]; omega
  -- left piece `[1-qL, 0]`, shifted to `[1, qL]` by `e = -qL`
  set Il : Finset ℤ := Icc 1 ((q * L : ℕ) : ℤ) with hIldef
  have hIl : #Il = q * L := by simp only [Il, Int.card_Icc]; omega
  have hRt := piece_le_r9 χ (w X) (Rpar κ (w X) H) b r k g 1 zero_le_one hR1 y u p hg q L hL1 0
    Ir (by rw [hIr]; exact hqLpos)
  have hLt := piece_le_r9 χ (w X) (Rpar κ (w X) H) b r k g 1 zero_le_one hR1 y u p hg q L hL1
    (-((q * L : ℕ) : ℤ)) Il (by rw [hIl]; exact hqLpos)
  have hFr := formsAvg_le_two (b := b) (r := r) (χ := χ) hd hL2 hC2 (hMX H b r hv) hy hu hp
    hp1.le (by omega) hkd hq1 hqA hA1 hLs hLp 0 (by simp; omega) Ir ⟨_, _, rfl⟩
    (Icc_subset_Icc (by omega) hNpz) (by rw [hIr]; exact hLsI)
  have hFl := formsAvg_le_two (b := b) (r := r) (χ := χ) hd hL2 hC2 (hMX H b r hv) hy hu hp
    hp1.le (by omega) hkd hq1 hqA hA1 hLs hLp (-((q * L : ℕ) : ℤ))
    (by rw [abs_neg, abs_of_nonneg (by positivity)]; omega) Il ⟨_, _, rfl⟩
    (Icc_subset_Icc le_rfl (by omega)) (by rw [hIl]; exact hLsI)
  set A : ℤ → ℝ := fun x => avgL q L g x ^ 2 with hAdef
  have hA0 : ∀ x, 0 ≤ A x := fun x => sq_nonneg _
  have hsub : strip N q L ⊆ Icc (1 - ((q * L : ℕ) : ℤ)) 0 ∪ Ir := by
    intro x hx
    simp only [strip, U1win, mem_filter, mem_Icc] at hx
    simp only [Ir, mem_union, mem_Icc]
    omega
  have hdisj : Disjoint (Icc (1 - ((q * L : ℕ) : ℤ)) 0) Ir := by
    rw [disjoint_left]; intro x h1 h2; simp only [Ir, mem_Icc] at h1 h2; omega
  have hshift : ∑ x ∈ Icc (1 - ((q * L : ℕ) : ℤ)) 0, A x =
      ∑ x ∈ Il, A (x + -((q * L : ℕ) : ℤ)) := by
    refine Finset.sum_nbij' (fun x => x + ((q * L : ℕ) : ℤ))
      (fun x => x + -((q * L : ℕ) : ℤ)) ?_ ?_ ?_ ?_ ?_
    · intro x hx; simp only [Il, mem_Icc] at hx ⊢; omega
    · intro x hx; simp only [Il, mem_Icc] at hx ⊢; omega
    · intro x _; ring
    · intro x _; ring
    · intro x _; congr 1; ring
  have hsum : ∑ x ∈ strip N q L, A x ≤ 4 * ((q * L : ℕ) : ℝ) := by
    calc ∑ x ∈ strip N q L, A x
        ≤ ∑ x ∈ Icc (1 - ((q * L : ℕ) : ℤ)) 0 ∪ Ir, A x :=
          sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => hA0 x
      _ = ∑ x ∈ Il, A (x + -((q * L : ℕ) : ℤ)) + ∑ x ∈ Ir, A (x + 0) := by
          rw [sum_union hdisj, hshift]; simp only [add_zero]
      _ ≤ 1 ^ 2 * #Il * 2 + 1 ^ 2 * #Ir * 2 := by
          gcongr
          · exact hLt.trans (mul_le_mul_of_nonneg_left hFl (by positivity))
          · exact hRt.trans (mul_le_mul_of_nonneg_left hFr (by positivity))
      _ = 4 * ((q * L : ℕ) : ℝ) := by rw [hIl, hIr]; ring
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
  show (1 / (N : ℝ)) * ∑ x ∈ strip N q L, A x ≤ ε₃
  calc (1 / (N : ℝ)) * ∑ x ∈ strip N q L, A x ≤ (1 / (N : ℝ)) * (4 * ((q * L : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ ≤ (1 / (N : ℝ)) * (4 * (ε₃ / 4 * N)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = ε₃ := by field_simp

end H4P.HL.E.R9
