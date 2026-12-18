import DigitSums.H4P.HL.E.R9b_Strip
import DigitSums.H4P.HL.E.R9b_Step5

/-!
# Node R9.5w (Duet E seat r9): `WinBound` from `lem:majorant-m4`

Paper: H4 v7.3 (`duetE-work/T2/h4v73.tex`), proof of `lem:transfer-T1`, Step 5 (l.347):
"Minkowski's inequality and Lemma `lem:majorant-m4` (forms `x + qt, x + qt'`)". In the F1 fix
of `R9b_Step5.lean` the end block is bounded by `(L_3/L_0)²` times the window block
`WinBlock = N_*⁻¹ ∑_{x interior} |L_3⁻¹ ∑_{L_0-L_3 < t ≤ L_0} μ(x+qt)|²`.

`winBound_of_majorant` proves `WinBound` (with `B_w = 2`) from `MajorantM4` (`L_max ≥ 2`,
`C ≥ max(2, D_*)`), `C_box ≥ 1`, and R15's hypotheses on `w`: the window average is
`avgL_{q,L_3} μ (x + q(L_0 - L_3))`, its arguments lie in `[1, N_*]` (so `μ` agrees with its
wrapped version), the `x`-sum extends to `x ∈ [1, N_*]`, and the two-form system
`x + q(L_0-L_3) + q t_i` on the box `[1, L_3]²` (side `L_3 ≥ (H_*')^{1/2}`) is an instance of the
forms condition, so the average is `≤ 2`.
-/

open Finset Filter Real
open H4P.SpecHL H4P.HL2a H4P.HL H4P.HL.C3 H4P.HL.D.R15 H4P.HL.D.R8

namespace H4P.HL.E.R9

/-- The window average as a shifted `avgL`. -/
theorem win_term_eq (q a L3 : ℕ) (f : ℤ → ℝ) (x : ℤ) :
    (1 / (L3 : ℝ)) * ∑ t ∈ Ioc a (a + L3), f (x + (q : ℤ) * t) =
      avgL q L3 f (x + (q : ℤ) * (a : ℤ)) := by
  unfold avgL
  congr 1
  symm
  refine Finset.sum_nbij' (fun s => a + s) (fun t => t - a) ?_ ?_ ?_ ?_ ?_
  · intro s hs; simp only [mem_Icc, mem_Ioc] at hs ⊢; omega
  · intro t ht; simp only [mem_Icc, mem_Ioc] at ht ⊢; omega
  · intro s _; show a + s - a = s; omega
  · intro t ht
    simp only [mem_Ioc] at ht
    show a + (t - a) = t
    omega
  · intro s _
    congr 1
    push_cast
    ring

/-- **Node R9.5w: `WinBound` from `MajorantM4`.** PROVED from `MajorantM4` (an open node of
R8) with `L_max ≥ 2`, `C ≥ 2`, `C ≥ D_*`, for `κ > 0`, `C_box ≥ 1`, `1 ≤ k ≤ d`, `η > 0`,
`w → ∞`, `W ≤ log X`; the bound is `B_w = 2`. -/
theorem winBound_of_majorant (K : KappaData) (κ : ℝ) (hκ : 0 < κ) (Cbox : ℕ) (hCbox : 1 ≤ Cbox)
    (χ : ℝ → ℝ) (d k : ℕ) (hk : 1 ≤ k) (hkd : k ≤ d) (η : ℝ) (hη : 0 < η) (w : ℝ → ℕ)
    (hw : Tendsto w atTop atTop)
    (hWlog : ∀ᶠ X : ℝ in atTop, (primorial (w X) : ℝ) ≤ Real.log X) (Lmax Cc : ℝ)
    (hL2 : 2 ≤ Lmax) (hC2 : 2 ≤ Cc) (hCD : (K.Dstar : ℝ) ≤ Cc)
    (hM : MajorantM4 d η Lmax Cc κ χ w) : WinBound K κ Cbox χ d k η w := by
  refine ⟨2, ?_⟩
  have hd : 1 ≤ d := le_trans hk hkd
  filter_upwards [hM 1 one_pos,
    r9Params K κ hκ Cbox hCbox d k hk hkd η hη w hw hWlog 1 one_pos] with X hMX hPX
  intro H b r hv y hy u hu q hq1 hqM
  obtain ⟨hR1, hL01, hL31, -, hL3s, hL30, hNs, hN1, hqf⟩ := hPX H b r hv
  obtain ⟨-, hqLN⟩ := hqf q hqM
  set N := Ns d (w X) H with hNdef
  set L0' := L0 K κ k (w X) H with hL0def
  set L3' := L3 K κ Cbox k (w X) H with hL3def
  obtain ⟨a, haL⟩ := Nat.exists_eq_add_of_le hL30
  obtain ⟨p, hp, hp1, hp2⟩ := Nat.exists_prime_lt_and_le_two_mul (8 * N) (by omega)
  have hNp : N ≤ p := by omega
  have hA1 := one_le_Apar_rpow κ hκ (w X) Cc (by linarith)
  have hqA := le_Apar_rpow_of_le_qMax K κ hκ (w X) Cc hCD q hqM
  set μ : ℤ → ℝ := fun n => mu χ κ (w X) H b r k y u n with hμdef
  set μw : ℤ → ℝ := fun n => muP χ (w X) (Rpar κ (w X) H) (bJ b r k) y (u + wrapN p n)
    with hμwdef
  have hμw0 : ∀ n, 0 ≤ μw n := fun n => by
    have := muP_ge χ (w X) (Rpar κ (w X) H) hR1 (bJ b r k) y (u + wrapN p n)
    simp only [μw]; linarith
  have hg : ∀ n, |μw n| ≤ 1 * μw n := fun n => by rw [one_mul, abs_of_nonneg (hμw0 n)]
  set e : ℤ := (q : ℤ) * (a : ℤ) with hedef
  have hsub0 : L0' - L3' = a := by omega
  have he0 : 0 ≤ e := by positivity
  have hqL0z : ((q * L0' : ℕ) : ℤ) = (q : ℤ) * L3' + e := by rw [haL, hedef]; push_cast; ring
  -- Step a–b: each window term is `avgL q L3 μw (x + e)` on the interior
  have hterm : ∀ x ∈ intW N q L0',
      (1 / (L3' : ℝ)) * ∑ t ∈ Ioc (L0' - L3') L0', μ (x + (q : ℤ) * t) =
        avgL q L3' μw (x + e) := by
    intro x hx
    rw [hsub0, haL, add_comm L3' a, win_term_eq q a L3' μ x]
    simp only [intW, U1win, mem_filter, mem_Icc] at hx
    obtain ⟨-, hx1, hx2⟩ := hx
    unfold avgL
    congr 1
    refine sum_congr rfl fun s hs => ?_
    have hs' := mem_Icc.mp hs
    have hqs0 : 0 ≤ (q : ℤ) * (s : ℤ) := by positivity
    have hqs : (q : ℤ) * (s : ℤ) ≤ (q : ℤ) * L3' :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hs'.2) (by positivity)
    have hn1 : 1 ≤ x + e + (q : ℤ) * s := by omega
    have hn2 : x + e + (q : ℤ) * s ≤ (N : ℤ) := by omega
    simp only [μ, μw, mu]
    rw [wrapN_of_mem_r9 hNp ⟨hn1, hn2⟩]
  -- Step c–d: extend to `x ∈ [1, N]` and apply the forms condition
  have hIsub : intW N q L0' ⊆ Icc 1 (N : ℤ) := by
    intro x hx
    simp only [intW, U1win, mem_filter, mem_Icc] at hx ⊢
    have : (0 : ℤ) ≤ ((q * L0' : ℕ) : ℤ) := by positivity
    omega
  have hcardI : #(Icc (1 : ℤ) N) = N := by simp [Int.card_Icc]
  have hpiece := piece_le_r9 χ (w X) (Rpar κ (w X) H) b r k μw 1 zero_le_one hR1 y u p hg q L3'
    hL31 e (Icc 1 (N : ℤ)) (by rw [hcardI]; omega)
  have hF := formsAvg_le_two (b := b) (r := r) (χ := χ) hd hL2 hC2 (hMX H b r hv) hy hu hp
    hp1.le (by omega) hkd hq1 hqA hA1 hL3s
    (hL30.trans ((Nat.le_mul_of_pos_left _ hq1).trans (hqLN.trans hNp))) e
    (by rw [abs_of_nonneg he0]; have : ((q * L3' : ℕ) : ℤ) = (q : ℤ) * L3' := by push_cast; ring
        have hz : ((q * L0' : ℕ) : ℤ) ≤ (N : ℤ) := by exact_mod_cast hqLN
        have hNpz : (N : ℤ) ≤ p := by exact_mod_cast hNp
        linarith)
    (Icc 1 (N : ℤ)) ⟨_, _, rfl⟩ (Icc_subset_Icc le_rfl (by exact_mod_cast hNp))
    (by rw [hcardI]; exact hNs)
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
  have hsum : ∑ x ∈ intW N q L0',
      ((1 / (L3' : ℝ)) * ∑ t ∈ Ioc (L0' - L3') L0', μ (x + (q : ℤ) * t)) ^ 2 ≤ 2 * (N : ℝ) := by
    calc ∑ x ∈ intW N q L0',
          ((1 / (L3' : ℝ)) * ∑ t ∈ Ioc (L0' - L3') L0', μ (x + (q : ℤ) * t)) ^ 2
        = ∑ x ∈ intW N q L0', avgL q L3' μw (x + e) ^ 2 :=
          sum_congr rfl fun x hx => by rw [hterm x hx]
      _ ≤ ∑ x ∈ Icc 1 (N : ℤ), avgL q L3' μw (x + e) ^ 2 :=
          sum_le_sum_of_subset_of_nonneg hIsub fun x _ _ => sq_nonneg _
      _ ≤ 1 ^ 2 * #(Icc (1 : ℤ) N) * formsAvg χ (w X) (Rpar κ (w X) H) b r y u p (Icc 1 (N : ℤ))
            (fun _ => 0) (fun _ => L3') (P2r9 q e) (fun _ => k) := hpiece
      _ ≤ 1 ^ 2 * #(Icc (1 : ℤ) N) * 2 := mul_le_mul_of_nonneg_left hF (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
      _ = 2 * (N : ℝ) := by rw [hcardI]; ring
  show (1 / (N : ℝ)) * ∑ x ∈ intW N q L0',
      ((1 / (L3' : ℝ)) * ∑ t ∈ Ioc (L0' - L3') L0', μ (x + (q : ℤ) * t)) ^ 2 ≤ 2
  calc _ ≤ (1 / (N : ℝ)) * (2 * N) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 2 := by field_simp

end H4P.HL.E.R9
