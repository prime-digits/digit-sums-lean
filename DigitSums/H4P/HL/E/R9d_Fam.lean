import DigitSums.H4P.HL.E.R9d_Clear

/-!
# Node R9.M3a for the `U¹`-dual family (Duet E seat r9d): `FamPseudo (TU1 …)`, PROVED

Paper: H4 v7.3 (`duetE-work/T2/h4v73.tex`), `lem:transfer-T1`, Step 3 (l.343): the dense model
step needs `μ_j - 1` to be orthogonal to products of **any fixed number** `K'` of test functions;
[TZ18, Prop. 3.4], case `K' = 0` ("clearing denominators", TZ tex l.751–794).

`TU1 K κ C_box d k w` is the family of interior `U¹_{q[L_3]}` duals `u1Dual N_* q L_3 s`,
`1 ≤ q ≤ A^{D_*}`, `|s| ≤ 1` (the same family in every slot `j`).

* `QT_le` — the scale bookkeeping: for `Q ≤ (A^{D_*})^{K_p}` and `T = L_3(C_box + K_p + 1)`,
  `Q T ≤ 2 W^{-D_*/κ} L_3(C_box)` (a product of `K_p` duals is almost invariant under shifts by
  `Q c`, `c ≤ T`).
* `famPseudo_TU1` — **`FamPseudo χ κ d k η w (TU1 …)`, PROVED** from `MajorantM4` at every
  coefficient exponent `C_c ≥ 2` with one fixed `L_max ≥ 2` (only the one- and two-form systems
  `x`, `x + Qt`, `x + Qt'` are used, with `Q ≤ A^{2 + D_* K_p}`). With seat r8c's
  `R8c.majorantM4` this needs only `κ ≤ (32 L_max)⁻¹`, `L_max = 2`, which every `K.Admissible κ`
  satisfies.
* `u1In_TU1` — `U1In` holds for `TU1` (by construction).

So for this family the "unbounded number of forms" objection to `FamPseudo` does not arise: the
number of forms is `≤ 2` for every `K_p`, and only the coefficient size `A^{O(K_p)}` grows.
-/

open Finset Filter Real Topology
open H4P.SpecHL H4P.HL2a H4P.HL H4P.HL.C3 H4P.HL.D.R15 H4P.HL.D.R8

namespace H4P.HL.E.R9

/-- The `U¹_{q[L_3]}` dual family (all slots). -/
def TU1 (K : KappaData) (κ : ℝ) (Cbox : ℕ) (d k : ℕ) (w : ℝ → ℕ) : TestFam :=
  fun X H _b _r _y _u _j => {φ | ∃ q : ℕ, ∃ s : ℤ → ℝ, 1 ≤ q ∧ (q : ℝ) ≤ qMax K κ (w X) ∧
    (∀ x, |s x| ≤ 1) ∧ φ = u1Dual (Ns d (w X) H) q (L3 K κ Cbox k (w X) H) s}

/-- `U1In` for `TU1`. -/
theorem u1In_TU1 (K : KappaData) (κ : ℝ) (Cbox : ℕ) (d k : ℕ) (w : ℝ → ℕ) :
    U1In K κ Cbox d k w (TU1 K κ Cbox d k w) :=
  fun _X _H _b _r _y _u q hq1 hqM s hs => ⟨q, s, hq1, hqM, hs, rfl⟩

theorem one_le_qMax (K : KappaData) (κ : ℝ) (hκ : 0 < κ) (w : ℕ) : 1 ≤ qMax K κ w := by
  have hW1 : (1 : ℝ) ≤ primorial w := Nat.one_le_cast.mpr (HL2a.primorial_pos w)
  unfold qMax
  exact Real.one_le_rpow (Real.one_le_rpow hW1 (by positivity)) (Nat.cast_nonneg _)

/-- `(A^{D_*})^{K_p} = A^{D_* K_p}`. -/
theorem qMax_pow (K : KappaData) (κ : ℝ) (w Kp : ℕ) :
    qMax K κ w ^ Kp = (primorial w : ℝ) ^ ((K.Dstar : ℝ) / κ * Kp) := by
  have hW0 : (0 : ℝ) ≤ primorial w := Nat.cast_nonneg _
  unfold qMax
  rw [← Real.rpow_mul hW0, ← Real.rpow_natCast, ← Real.rpow_mul hW0]
  congr 1; ring

/-- **Scale bookkeeping.** -/
theorem QT_le (K : KappaData) (κ : ℝ) (hκ : 0 < κ) (Cbox k w H Kp Q : ℕ)
    (hQ : (Q : ℝ) ≤ qMax K κ w ^ Kp) (hL1 : 1 ≤ L3 K κ Cbox k w H) :
    (Q : ℝ) * L3 K κ (Cbox + (Kp + 1)) k w H ≤
      2 * (primorial w : ℝ) ^ (-((K.Dstar : ℝ) / κ)) * L3 K κ Cbox k w H := by
  set W : ℝ := (primorial w : ℝ) with hW
  have hW1 : (1 : ℝ) ≤ W := Nat.one_le_cast.mpr (HL2a.primorial_pos w)
  have hW0 : (0 : ℝ) < W := by linarith
  set T0 : ℝ := (2 * (Hp w H : ℝ)) ^ k with hT0
  have hT00 : 0 ≤ T0 := by positivity
  set a : ℝ := (2 * (Cbox : ℝ) * K.Dstar + k) / κ with ha
  set c : ℝ := 2 * ((Kp : ℝ) + 1) * K.Dstar / κ with hc
  have hL' : (L3 K κ (Cbox + (Kp + 1)) k w H : ℝ) ≤ W ^ (-a) * W ^ (-c) * T0 := by
    have hexp : W ^ (-(((2 * ((Cbox + (Kp + 1) : ℕ) : ℝ) * K.Dstar + k) / κ))) =
        W ^ (-a) * W ^ (-c) := by
      rw [← Real.rpow_add hW0]; congr 1; rw [ha, hc]; push_cast; ring
    unfold L3
    rw [← hexp]
    exact Nat.floor_le (by positivity)
  have hL : W ^ (-a) * T0 < (L3 K κ Cbox k w H : ℝ) + 1 := by
    unfold L3
    exact Nat.lt_floor_add_one _
  have hL1' : (1 : ℝ) ≤ L3 K κ Cbox k w H := by exact_mod_cast hL1
  have hQe : (Q : ℝ) ≤ W ^ ((K.Dstar : ℝ) / κ * Kp) := hQ.trans (le_of_eq (qMax_pow K κ w Kp))
  have hcomb : W ^ ((K.Dstar : ℝ) / κ * Kp) * W ^ (-c) ≤ W ^ (-((K.Dstar : ℝ) / κ)) := by
    rw [← Real.rpow_add hW0]
    refine Real.rpow_le_rpow_of_exponent_le hW1 ?_
    rw [hc]
    have hD : (0 : ℝ) ≤ K.Dstar / κ := by positivity
    have : (K.Dstar : ℝ) / κ * Kp + -(2 * ((Kp : ℝ) + 1) * K.Dstar / κ) =
        -((K.Dstar : ℝ) / κ) - (K.Dstar : ℝ) / κ * (Kp + 1) := by ring
    rw [this]
    have : 0 ≤ (K.Dstar : ℝ) / κ * (Kp + 1) := by positivity
    linarith
  have hQ0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  calc (Q : ℝ) * L3 K κ (Cbox + (Kp + 1)) k w H
      ≤ W ^ ((K.Dstar : ℝ) / κ * Kp) * (W ^ (-a) * W ^ (-c) * T0) :=
        mul_le_mul hQe hL' (Nat.cast_nonneg _) (by positivity)
    _ = (W ^ ((K.Dstar : ℝ) / κ * Kp) * W ^ (-c)) * (W ^ (-a) * T0) := by ring
    _ ≤ W ^ (-((K.Dstar : ℝ) / κ)) * ((L3 K κ Cbox k w H : ℝ) + 1) :=
        mul_le_mul hcomb hL.le (by positivity) (by positivity)
    _ ≤ W ^ (-((K.Dstar : ℝ) / κ)) * (2 * L3 K κ Cbox k w H) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by ring

theorem mem_Jk_le {d k j : ℕ} (hj : j ∈ Jk d k) : j ≤ d := by
  unfold Jk at hj
  rw [mem_insert, mem_Icc] at hj
  rcases hj with h | h
  · omega
  · exact h.2

theorem intW_subset (N Q T : ℕ) : intW N Q T ⊆ Icc 1 (N : ℤ) := by
  intro x hx
  have hx' := mem_intW.mp hx
  have : (0 : ℤ) ≤ ((Q * T : ℕ) : ℤ) := by positivity
  rw [mem_Icc]; omega

set_option maxHeartbeats 1000000 in
/-- **`FamPseudo` for the `U¹`-dual family, PROVED** from `MajorantM4` at every `C_c ≥ 2`
(fixed `L_max ≥ 2`). -/
theorem famPseudo_TU1 (K : KappaData) (κ : ℝ) (hκ : 0 < κ) (Cbox : ℕ) (hCbox : 1 ≤ Cbox)
    (χ : ℝ → ℝ) (d k : ℕ) (hk : 1 ≤ k) (hkd : k ≤ d) (η : ℝ) (hη : 0 < η) (w : ℝ → ℕ)
    (hw : Tendsto w atTop atTop)
    (hWlog : ∀ᶠ X : ℝ in atTop, (primorial (w X) : ℝ) ≤ Real.log X) (Lmax : ℝ)
    (hL2 : 2 ≤ Lmax) (hM : ∀ Cc : ℝ, 2 ≤ Cc → MajorantM4 d η Lmax Cc κ χ w) :
    FamPseudo χ κ d k η w (TU1 K κ Cbox d k w) := by
  intro Kp ηp hηp
  have hd : 1 ≤ d := le_trans hk hkd
  set Cc : ℝ := 2 + (K.Dstar : ℝ) * Kp with hCcdef
  have hCc2 : 2 ≤ Cc := le_add_of_nonneg_right (by positivity)
  set ε : ℝ := min 1 ((ηp / 3) ^ 2 / 3) with hεdef
  have hε : 0 < ε := lt_min one_pos (by positivity)
  set θ : ℝ := min 1 (ηp / (3 * (6 * Kp + 6))) with hθdef
  have hθ : 0 < θ := lt_min one_pos (by positivity)
  have hWtend : Tendsto (fun X => (primorial (w X) : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono (fun X => ?_) (tendsto_natCast_atTop_atTop.comp hw)
    show (w X : ℝ) ≤ _
    exact_mod_cast (le_primorial_self (n := w X))
  have hD2 : (2 : ℝ) ≤ K.Dstar := by exact_mod_cast K.two_le_Dstar
  have hDk : 0 < (K.Dstar : ℝ) / κ := div_pos (by linarith) hκ
  have hδ : Tendsto (fun X => (primorial (w X) : ℝ) ^ (-((K.Dstar : ℝ) / κ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hDk).comp hWtend
  filter_upwards [m4At_of (hM Cc hCc2) ε hε,
    r9Params K κ hκ Cbox hCbox d k hk hkd η hη w hw hWlog 1 one_pos,
    r9Params K κ hκ (Cbox + (Kp + 1)) (by omega) d k hk hkd η hη w hw hWlog 1 one_pos,
    (tendsto_order.1 hδ).2 (θ / 2) (by positivity)] with X hMX hP hP' hδX
  intro H b r hv y hy u hu j hj
  obtain ⟨hR1, -, hL1, -, -, hL30, hNs, hN1, hqf⟩ := hP H b r hv
  obtain ⟨-, -, hT1, -, hTs, -, -, -, -⟩ := hP' H b r hv
  have hjd : j ≤ d := mem_Jk_le hj
  set N := Ns d (w X) H with hNdef
  set L := L3 K κ Cbox k (w X) H with hLdef
  set T := L3 K κ (Cbox + (Kp + 1)) k (w X) H with hTdef
  set W : ℝ := (primorial (w X) : ℝ) with hWdef
  have hqM1 := one_le_qMax K κ hκ (w X)
  have hLN : L ≤ N := by
    have h := (hqf 1 (by rw [Nat.cast_one]; exact hqM1)).2
    rw [one_mul] at h
    exact hL30.trans h
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL1
  have hLNr : (L : ℝ) ≤ N := by exact_mod_cast hLN
  refine ⟨fun φ hφ n _ => ?_, fun k' hk' c hc => ?_⟩
  · obtain ⟨q, s, -, -, hs, rfl⟩ := hφ
    exact abs_u1Dual_le _ _ _ s hs n
  choose q s hq1 hqM hs hceq using hc
  set Q : ℕ := ∏ l, q l with hQdef
  have hQ1 : 1 ≤ Q := Nat.one_le_iff_ne_zero.mpr
    (Finset.prod_ne_zero_iff.mpr fun l _ => by have := hq1 l; omega)
  have hQqM : (Q : ℝ) ≤ qMax K κ (w X) ^ Kp := by
    rw [hQdef, Nat.cast_prod]
    calc ∏ l, (q l : ℝ) ≤ ∏ _l : Fin k', qMax K κ (w X) :=
          Finset.prod_le_prod₀ (fun l _ => Nat.cast_nonneg _) fun l _ => hqM l
      _ = qMax K κ (w X) ^ k' := by rw [prod_const, card_univ, Fintype.card_fin]
      _ ≤ qMax K κ (w X) ^ Kp := pow_le_pow_right₀ hqM1 hk'
  have hQT := QT_le K κ hκ Cbox k (w X) H Kp Q hQqM hL1
  have hQTL : (Q : ℝ) * T ≤ θ * L := by
    rw [← hTdef] at hQT
    calc (Q : ℝ) * T ≤ 2 * W ^ (-((K.Dstar : ℝ) / κ)) * L := hQT
      _ ≤ θ * L := mul_le_mul_of_nonneg_right (by linarith) hL0.le
  have hθ1 : θ ≤ 1 := min_le_left _ _
  have hQTNr : ((Q * T : ℕ) : ℝ) ≤ N := by
    push_cast
    calc (Q : ℝ) * T ≤ θ * L := hQTL
      _ ≤ 1 * L := mul_le_mul_of_nonneg_right hθ1 hL0.le
      _ ≤ N := by rw [one_mul]; exact hLNr
  have hQTN : Q * T ≤ N := by exact_mod_cast hQTNr
  have hQA : (Q : ℝ) ≤ Apar κ (w X) ^ Cc := by
    have hA1 : (1 : ℝ) ≤ Apar κ (w X) := by
      unfold Apar
      exact Real.one_le_rpow (Nat.one_le_cast.mpr (HL2a.primorial_pos (w X))) (by positivity)
    have hq : qMax K κ (w X) ^ Kp = Apar κ (w X) ^ ((K.Dstar : ℝ) * Kp) := by
      have hA0 : (0 : ℝ) ≤ Apar κ (w X) := by linarith
      show (Apar κ (w X) ^ (K.Dstar : ℝ)) ^ Kp = _
      rw [← Real.rpow_natCast, ← Real.rpow_mul hA0]
    rw [hq] at hQqM
    exact hQqM.trans (Real.rpow_le_rpow_of_exponent_le hA1 (by rw [hCcdef]; linarith))
  -- the product and its almost-periodicity
  have hcb : ∀ l n, |c l n| ≤ 1 := fun l n => by rw [hceq l]; exact abs_u1Dual_le _ _ _ _ (hs l) n
  set Pr : ℤ → ℝ := fun n => ∏ l, c l n with hPrdef
  have hPr : ∀ n, |Pr n| ≤ 1 := fun n => by
    simp only [Pr]
    rw [Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun l _ => hcb l n
  set ρ : ℝ := (k' : ℝ) * (2 * ((Q : ℝ) * T) / L) with hρdef
  have hρ : ∀ n : ℤ, ∀ c0 ∈ Icc 1 T, |Pr (n - (Q : ℤ) * c0) - Pr n| ≤ ρ := by
    intro n c0 hc0
    rw [mem_Icc] at hc0
    refine (prod_sub_prod_le_r9d k' c hcb _ n).trans ?_
    have hρs : ∑ _l : Fin k', 2 * ((Q : ℝ) * T) / L = ρ := by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← hρs]
    refine sum_le_sum fun l _ => ?_
    set m : ℕ := ∏ l' ∈ univ.erase l, q l' with hm
    have hQm : Q = q l * m := (Finset.mul_prod_erase univ q (mem_univ l)).symm
    have hmQ : m ≤ Q := by rw [hQm]; exact Nat.le_mul_of_pos_left m (hq1 l)
    have hsh : n - (Q : ℤ) * c0 = n - (q l : ℤ) * ((m * c0 : ℕ) : ℤ) := by
      rw [hQm]; push_cast; ring
    rw [hsh, hceq l]
    refine (u1Dual_shift N (q l) L (s l) (hs l) n (m * c0)).trans ?_
    refine div_le_div_of_nonneg_right ?_ hL0.le
    have : ((m * c0 : ℕ) : ℝ) ≤ (Q : ℝ) * T := by
      push_cast
      exact mul_le_mul (by exact_mod_cast hmQ) (by exact_mod_cast hc0.2) (Nat.cast_nonneg _)
        (Nat.cast_nonneg _)
    linarith
  set μ : ℤ → ℝ := fun n => mu χ κ (w X) H b r j y u n with hμdef
  have hμ0 : ∀ n, 0 ≤ μ n := fun n => by
    have := muP_ge χ (w X) (Rpar κ (w X) H) hR1 (bJ b r j) y (u + n)
    simp only [μ, mu]; linarith
  have hcl := clear_bound N Q T hT1 μ Pr hμ0 hPr ρ hρ
  -- the forms inputs
  obtain ⟨p, hp, hp1, hp2⟩ := Nat.exists_prime_lt_and_le_two_mul (8 * N) (by omega)
  have hMXy := hMX H b r hv y hy u hu
  have hcardN : #(Icc (1 : ℤ) N) = N := by simp [Int.card_Icc]
  have hsumN : ∑ n ∈ Icc (1 : ℤ) N, (μ n + 1) ≤ 3 * N := by
    have h := mean_le_r9d hd hMXy (by linarith) (by linarith) hκ hp hp1.le (by omega) hNs hN1
      hjd 1 N le_rfl (by rw [hcardN]; exact hNs)
    rw [hcardN] at h
    rw [sum_add_distrib, sum_const, hcardN, nsmul_eq_mul, mul_one]
    have : ε ≤ 1 := min_le_left _ _
    nlinarith
  have hstrip1 : ∀ a₁ a₂ : ℤ, Icc a₁ a₂ ⊆ Icc 1 (N : ℤ) → #(Icc a₁ a₂) = Q * T →
      ∑ n ∈ Icc a₁ a₂, (μ n + 1) ≤ 3 * ((Q : ℝ) * T) := by
    intro a₁ a₂ hsub hcard
    have hcs : (2 * (Hp (w X) H : ℝ)) ^ (1 / 2 : ℝ) ≤ (#(Icc a₁ a₂) : ℝ) := by
      rw [hcard]; push_cast
      calc (2 * (Hp (w X) H : ℝ)) ^ (1 / 2 : ℝ) ≤ T := hTs
        _ = 1 * T := (one_mul _).symm
        _ ≤ (Q : ℝ) * T := mul_le_mul_of_nonneg_right (by exact_mod_cast hQ1) (Nat.cast_nonneg _)
    have h := mean_le_r9d hd hMXy (by linarith) (by linarith) hκ hp hp1.le (by omega) hNs hN1
      hjd a₁ a₂ hsub hcs
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one]
    rw [hcard] at h ⊢
    push_cast at h ⊢
    have : ε ≤ 1 := min_le_left _ _
    have : (0 : ℝ) ≤ (Q : ℝ) * T := by positivity
    nlinarith
  have hQTz : (0 : ℤ) ≤ ((Q * T : ℕ) : ℤ) := by positivity
  have hQTNz : ((Q * T : ℕ) : ℤ) ≤ (N : ℤ) := by exact_mod_cast hQTN
  have hstrips : ∑ n ∈ stripsQ N Q T, (μ n + 1) ≤ 6 * ((Q : ℝ) * T) := by
    unfold stripsQ
    have hu := Finset.sum_union_inter (s₁ := Icc 1 ((Q * T : ℕ) : ℤ))
      (s₂ := Icc ((N : ℤ) - ((Q * T : ℕ) : ℤ) + 1) N) (f := fun n => μ n + 1)
    have hinter : 0 ≤ ∑ n ∈ Icc 1 ((Q * T : ℕ) : ℤ) ∩ Icc ((N : ℤ) - ((Q * T : ℕ) : ℤ) + 1) N,
        (μ n + 1) := sum_nonneg fun n _ => by linarith [hμ0 n]
    have h1 := hstrip1 1 ((Q * T : ℕ) : ℤ) (Icc_subset_Icc le_rfl hQTNz)
      (by rw [Int.card_Icc]; omega)
    have h2 := hstrip1 ((N : ℤ) - ((Q * T : ℕ) : ℤ) + 1) N
      (Icc_subset_Icc (by omega) le_rfl) (by rw [Int.card_Icc]; omega)
    linarith
  have hmom := moment_le_r9d hd hMXy hL2 hCc2 hκ hR1 hp hp1.le (by omega) hNs hN1 hjd Q T hQ1
    hQA hTs hT1 hQTN
  have hsq : ∑ x ∈ intW N Q T, |avgL Q T μ x - 1| ≤ N * Real.sqrt (3 * ε) := by
    refine (sum_abs_le_sqrt _ _).trans ?_
    have hcardW : (#(intW N Q T) : ℝ) ≤ N := by
      have := card_le_card (intW_subset N Q T)
      rw [hcardN] at this; exact_mod_cast this
    calc Real.sqrt (#(intW N Q T) * ∑ x ∈ intW N Q T, (avgL Q T μ x - 1) ^ 2)
        ≤ Real.sqrt ((N : ℝ) ^ 2 * (3 * ε)) := by
          apply Real.sqrt_le_sqrt
          have h0 : 0 ≤ ∑ x ∈ intW N Q T, (avgL Q T μ x - 1) ^ 2 :=
            sum_nonneg fun _ _ => sq_nonneg _
          calc (#(intW N Q T) : ℝ) * ∑ x ∈ intW N Q T, (avgL Q T μ x - 1) ^ 2
              ≤ N * (3 * ε * N) := mul_le_mul hcardW hmom h0 hN0.le
            _ = (N : ℝ) ^ 2 * (3 * ε) := by ring
      _ = N * Real.sqrt (3 * ε) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hN0.le]
  -- assemble
  have hρle : ρ ≤ Kp * (2 * θ) := by
    rw [hρdef]
    have h1 : 2 * ((Q : ℝ) * T) / L ≤ 2 * θ := by
      rw [div_le_iff₀ hL0]; linarith
    exact mul_le_mul (by exact_mod_cast hk') h1 (by positivity) (by positivity)
  have hρ0 : 0 ≤ ρ := by rw [hρdef]; positivity
  have hθη : (6 * (Kp : ℝ) + 6) * θ ≤ ηp / 3 := by
    have := min_le_right 1 (ηp / (3 * (6 * (Kp : ℝ) + 6)))
    rw [← hθdef] at this
    have hpos : (0 : ℝ) < 6 * Kp + 6 := by positivity
    calc (6 * (Kp : ℝ) + 6) * θ ≤ (6 * Kp + 6) * (ηp / (3 * (6 * Kp + 6))) :=
          mul_le_mul_of_nonneg_left this hpos.le
      _ = ηp / 3 := by field_simp
  have hsqε : Real.sqrt (3 * ε) ≤ ηp / 3 := by
    rw [Real.sqrt_le_left (by positivity)]
    have := min_le_right 1 ((ηp / 3) ^ 2 / 3)
    rw [← hεdef] at this
    linarith
  have hQTθN : (Q : ℝ) * T ≤ θ * N := hQTL.trans (mul_le_mul_of_nonneg_left hLNr hθ.le)
  unfold EN
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / N)]
  have hbig : |∑ n ∈ Icc (1 : ℤ) N, (μ n - 1) * Pr n| ≤ ηp * N := by
    refine hcl.trans ?_
    have e1 : ρ * ∑ n ∈ Icc (1 : ℤ) N, (μ n + 1) ≤ Kp * (2 * θ) * (3 * N) :=
      mul_le_mul hρle hsumN (sum_nonneg fun n _ => by linarith [hμ0 n]) (by positivity)
    have e2 : 6 * ((Q : ℝ) * T) ≤ 6 * (θ * N) := by linarith
    have e3 : (N : ℝ) * Real.sqrt (3 * ε) ≤ N * (ηp / 3) := mul_le_mul_of_nonneg_left hsqε hN0.le
    have e4 : (6 * (Kp : ℝ) + 6) * θ * N ≤ ηp / 3 * N := mul_le_mul_of_nonneg_right hθη hN0.le
    have e5 : (Kp : ℝ) * (2 * θ) * (3 * N) + 6 * (θ * N) = (6 * (Kp : ℝ) + 6) * θ * N := by ring
    have e6 : ηp / 3 * N + N * (ηp / 3) ≤ ηp * N := by
      have : 0 ≤ ηp * N := by positivity
      linarith only [this]
    linarith only [hstrips, hsq, e1, e2, e3, e4, e5, e6]
  calc 1 / (N : ℝ) * |∑ n ∈ Icc (1 : ℤ) N, (mu χ κ (w X) H b r j y u n - 1) * ∏ l, c l n|
      = 1 / (N : ℝ) * |∑ n ∈ Icc (1 : ℤ) N, (μ n - 1) * Pr n| := rfl
    _ ≤ 1 / (N : ℝ) * (ηp * N) := mul_le_mul_of_nonneg_left hbig (by positivity)
    _ = ηp := by field_simp

end H4P.HL.E.R9
