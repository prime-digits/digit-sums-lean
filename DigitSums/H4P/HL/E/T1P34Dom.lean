import DigitSums.H4P.HL.E.T1P34TZ

/-!
# T1P34 (from `[1, N_*] ⊂ ℤ` to `ℤ/N_TZℤ`)

* `EN_eq_avg` : `E_{n ∈ [N]} ψ(n) = (N_t/N) E_{z ∈ ℤ/N_tℤ} 1_{[N]}(z) ψ(z)`.
* `u1Dual_eq` : on `[1, N]`, the interior-restricted `U¹_{q[L]}` dual `u1Dual N q L s` is the
  lifted `U¹` generalized dual of `s' = 1_{intW} s` on `ℤ/N_tℤ` (`N < N_t`).
* `abs_ind_sub_smooth_le` : `|1_{[N]} - E_{t ∈ [L]} 1_{[N]}(· - t)| ≤ 1_{[1,L]} + 1_{[N+1,N+L]}`.
* `strip_bound` : `E_z 1_I(z) (μ(z) + 1) ≤ (2 + ε)|I|/N_t` for an interval `I ⊆ [1, N_t]` of
  length `≥ (H_*')^{1/2}`, from `MajorantM4` with one form.
-/

open Finset MvPolynomial
open H4P.SpecHL H4P.HL2a H4P.HL H4P.HL.C3 H4P.HL.D.R15 H4P.HL.D.R8 H4P.HL.E.R9

namespace H4P.HL.E.T1Dens

open H4P.HL.E.R9f.CFZBox
open T1Core (aOf SOf hBox)

/-- `1_I` on `ℤ/N_tℤ ≅ [0, N_t)`. -/
noncomputable def indZ (Nt : ℕ) (I : Finset ℤ) (z : ZMod Nt) : ℝ :=
  if ((z.val : ℕ) : ℤ) ∈ I then 1 else 0

theorem indZ_cast {Nt : ℕ} [NeZero Nt] (I : Finset ℤ) (n : ℤ) (hn : 0 ≤ n) (hn' : n < Nt) :
    indZ Nt I (n : ZMod Nt) = if n ∈ I then 1 else 0 := by
  unfold indZ
  rw [ZMod.val_intCast, Int.emod_eq_of_lt hn (by exact_mod_cast hn')]

theorem avg_indZ_mul {Nt : ℕ} [NeZero Nt] (N0 : ℕ) (hN0 : N0 < Nt) (I : Finset ℤ)
    (hI : I ⊆ Icc (1 : ℤ) N0) (ψ : ZMod Nt → ℝ) :
    avg univ (fun z => indZ Nt I z * ψ z) = (1 / (Nt : ℝ)) * ∑ n ∈ I, ψ (n : ZMod Nt) := by
  have h := T1Core.avg_emb_mul N0 hN0 (fun n => if n ∈ I then 1 else 0)
    (fun n hn => by rw [if_neg (fun h => hn (hI h))]) ψ
  have e : (fun z => T1Core.emb Nt (fun n => if n ∈ I then (1 : ℝ) else 0) z * ψ z) =
      fun z => indZ Nt I z * ψ z := rfl
  rw [e] at h
  rw [h]
  congr 1
  rw [← sum_filter_add_sum_filter_not (Icc (1 : ℤ) N0) (· ∈ I)]
  rw [sum_eq_zero (s := (Icc (1 : ℤ) N0).filter (fun n => n ∉ I))
    (fun n hn => by rw [if_neg (mem_filter.1 hn).2, zero_mul]), add_zero]
  rw [show (Icc (1 : ℤ) N0).filter (· ∈ I) = I from by
    ext n; simp only [mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hI h, h⟩⟩]
  exact sum_congr rfl fun n hn => by rw [if_pos hn, one_mul]

/-- `E_{n ∈ [N]} ψ(n) = (N_t/N) E_z 1_{[N]}(z) ψ(z)`. -/
theorem EN_eq_avg {Nt : ℕ} [NeZero Nt] (N : ℕ) (hN : N < Nt) (hN1 : 1 ≤ N) (g : ℤ → ℝ)
    (ψ : ZMod Nt → ℝ) (hg : ∀ n ∈ Icc (1 : ℤ) N, g n = ψ (n : ZMod Nt)) :
    EN N g = ((Nt : ℝ) / N) * avg univ (fun z => indZ Nt (Icc (1 : ℤ) N) z * ψ z) := by
  rw [avg_indZ_mul N hN _ subset_rfl, EN, sum_congr rfl hg]
  have h1 : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have h2 : (Nt : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne Nt)
  field_simp

/-! ## `U¹` duals -/

/-- `s' = 1_{intW} s` on `ℤ/N_tℤ`. -/
noncomputable def sU1 (N q L Nt : ℕ) (s : ℤ → ℝ) (z : ZMod Nt) : ℝ :=
  if wrapN Nt ((z.val : ℕ) : ℤ) ∈ intW N q L then s (wrapN Nt ((z.val : ℕ) : ℤ)) else 0

theorem abs_sU1_le {N q L Nt : ℕ} (s : ℤ → ℝ) (hs : ∀ x, |s x| ≤ 1) (z : ZMod Nt) :
    |sU1 N q L Nt s z| ≤ 1 := by
  unfold sU1; split_ifs
  · exact hs _
  · simp

theorem sU1_cast {N q L Nt : ℕ} [NeZero Nt] (hN : N < Nt) (s : ℤ → ℝ) (x : ℤ)
    (hx1 : 1 - ((q * L : ℕ) : ℤ) ≤ x) (hx2 : x ≤ N) :
    sU1 N q L Nt s (x : ZMod Nt) = if x ∈ intW N q L then s x else 0 := by
  unfold sU1
  rw [wrapN_val]
  by_cases hx : x ∈ intW N q L
  · have h := mem_intW.1 hx
    have hqL : (0 : ℤ) ≤ ((q * L : ℕ) : ℤ) := by positivity
    rw [T1Core.wrapN_of_mem h.1 (by omega), if_pos hx]
  · rw [if_neg hx, if_neg]
    intro hw
    apply hx
    have h := mem_intW.1 hw
    have hqL : (0 : ℤ) ≤ ((q * L : ℕ) : ℤ) := by positivity
    have hNt : (0 : ℤ) < Nt := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Nt)
    have hw' : wrapN Nt x = x - Nt * ((x - 1) / Nt) := by
      unfold wrapN; rw [Int.emod_def]; ring
    set qd := (x - 1) / Nt
    have hq0 : qd = 0 := by
      rcases lt_trichotomy qd 0 with hq | hq | hq
      · have : (Nt : ℤ) * qd ≤ -Nt := by nlinarith
        omega
      · exact hq
      · have : (Nt : ℤ) ≤ Nt * qd := by nlinarith
        omega
    rw [hw', hq0, mul_zero, sub_zero] at h
    exact mem_intW.2 h

/-- **`U¹` duals on `[1, N]` are lifted generalized duals on `ℤ/N_tℤ`.** -/
theorem u1Dual_eq {N q L Nt m : ℕ} [NeZero Nt] (hm : 1 ≤ m) (hL : 1 ≤ L) (hN : N < Nt)
    (s : ℤ → ℝ) (n : ℤ) (hn : n ∈ Icc (1 : ℤ) N) :
    u1Dual N q L s n = (UD.U1 m q L (sU1 N q L Nt s)).ev (n : ZMod Nt) := by
  rw [mem_Icc] at hn
  show _ = gDual (ThL m L) (VU1 (q : ℤ)) (fU1 (sU1 N q L Nt s)) (n : ZMod Nt)
  rw [gDual_U1 hm hL]
  unfold u1Dual avg
  rw [Int.card_Icc, one_div]
  have hcard : ((L + 1 - 1 : ℤ).toNat : ℝ) = L := by simp
  rw [show ((L : ℤ) + 1 - 1).toNat = L by omega]
  congr 1
  refine sum_nbij' (fun t : ℕ => (t : ℤ)) (fun t : ℤ => t.toNat) (fun t ht => ?_) (fun t ht => ?_)
    (fun t _ => by simp) (fun t ht => ?_) (fun t ht => ?_)
  · simp only [mem_Icc] at ht ⊢; omega
  · simp only [mem_Icc] at ht ⊢; omega
  · simp only [mem_Icc] at ht; omega
  · simp only [mem_Icc] at ht
    have e : (n : ZMod Nt) - (((q : ℤ) * (t : ℤ) : ℤ) : ZMod Nt) =
        ((n - (q : ℤ) * t : ℤ) : ZMod Nt) := by push_cast; ring
    rw [e, sU1_cast hN s _ (by push_cast; nlinarith) (by nlinarith)]

/-! ## Smoothing the cutoff -/

/-- `E_{t ∈ [L]} 1_{[N]}(z - t)` as a lifted `U¹` dual. -/
noncomputable def smoothInd (Nt N m L : ℕ) : UD Nt m := UD.U1 m 1 L (indZ Nt (Icc (1 : ℤ) N))

theorem abs_indZ_le (Nt : ℕ) (I : Finset ℤ) (z : ZMod Nt) : |indZ Nt I z| ≤ 1 := by
  unfold indZ; split_ifs <;> simp

theorem indZ_nonneg (Nt : ℕ) (I : Finset ℤ) (z : ZMod Nt) : 0 ≤ indZ Nt I z := by
  unfold indZ; split_ifs <;> simp

theorem abs_ind_sub_smooth_le {Nt N m L : ℕ} [NeZero Nt] (hm : 1 ≤ m) (hL : 1 ≤ L)
    (hNL : N + L < Nt) (z : ZMod Nt) :
    |indZ Nt (Icc (1 : ℤ) N) z - (smoothInd Nt N m L).ev z| ≤
      indZ Nt (Icc (1 : ℤ) L) z + indZ Nt (Icc ((N : ℤ) + 1) (N + L)) z := by
  have hS : (smoothInd Nt N m L).ev z =
      avg (Icc (1 : ℤ) L) (fun t => indZ Nt (Icc (1 : ℤ) N) (z - (((1 : ℕ) : ℤ) * t : ℤ))) :=
    gDual_U1 hm hL _ _ z
  set v : ℤ := ((z.val : ℕ) : ℤ)
  have hzv : z = (v : ZMod Nt) := by simp [v]
  have hv0 : 0 ≤ v := by positivity
  have hvN : v < Nt := by have := ZMod.val_lt z; simp only [v]; exact_mod_cast this
  have hshift : ∀ t ∈ Icc (1 : ℤ) L, indZ Nt (Icc (1 : ℤ) N) (z - (((1 : ℕ) : ℤ) * t : ℤ)) =
      if 1 ≤ (v - t) % Nt ∧ (v - t) % Nt ≤ N then 1 else 0 := by
    intro t _
    rw [hzv]
    have : (v : ZMod Nt) - (((1 : ℕ) : ℤ) * t : ℤ) = ((v - t : ℤ) : ZMod Nt) := by push_cast; ring
    rw [this]; unfold indZ
    rw [ZMod.val_intCast]
    simp only [mem_Icc]
  have hS01 : 0 ≤ (smoothInd Nt N m L).ev z ∧ (smoothInd Nt N m L).ev z ≤ 1 := by
    rw [hS]
    exact ⟨avg_nonneg fun t _ => indZ_nonneg _ _ _,
      (avg_le_avg fun t _ => (le_abs_self _).trans (abs_indZ_le _ _ _)).trans
        (avg_const_le_one _)⟩
  have hI : indZ Nt (Icc (1 : ℤ) N) z = if 1 ≤ v ∧ v ≤ N then 1 else 0 := by
    unfold indZ; simp [v]
  have hI1 : indZ Nt (Icc (1 : ℤ) L) z = if 1 ≤ v ∧ v ≤ L then 1 else 0 := by
    unfold indZ; simp [v]
  have hI2 : indZ Nt (Icc ((N : ℤ) + 1) (N + L)) z = if N + 1 ≤ v ∧ v ≤ N + L then 1 else 0 := by
    unfold indZ; simp [v]
  have hNt : (0 : ℤ) < Nt := by omega
  by_cases hA : (1 ≤ v ∧ v ≤ L) ∨ (N + 1 ≤ v ∧ v ≤ N + L)
  · have hb : |indZ Nt (Icc (1 : ℤ) N) z - (smoothInd Nt N m L).ev z| ≤ 1 := by
      have := indZ_nonneg Nt (Icc (1 : ℤ) N) z
      have := (le_abs_self _).trans (abs_indZ_le Nt (Icc (1 : ℤ) N) z)
      rw [abs_le]; constructor <;> linarith [hS01.1, hS01.2]
    refine hb.trans ?_
    rcases hA with hA | hA
    · rw [hI1, if_pos hA]; linarith [indZ_nonneg Nt (Icc ((N : ℤ) + 1) (N + L)) z]
    · rw [hI2, if_pos hA]; linarith [indZ_nonneg Nt (Icc (1 : ℤ) L) z]
  · push Not at hA
    refine le_trans (le_of_eq ?_) (add_nonneg (indZ_nonneg _ _ _) (indZ_nonneg _ _ _))
    rw [abs_eq_zero, sub_eq_zero, hS]
    by_cases hin : L + 1 ≤ v ∧ v ≤ N
    · rw [hI, if_pos ⟨by omega, hin.2⟩]
      rw [avg_congr (g := fun _ => (1 : ℝ)) fun t ht => (hshift t ht).trans (by
        rw [mem_Icc] at ht
        rw [Int.emod_eq_of_lt (by omega) (by omega), if_pos ⟨by omega, by omega⟩])]
      exact (avg_const (nonempty_Icc.2 (by exact_mod_cast hL : (1 : ℤ) ≤ L)) 1).symm
    · have hout : v = 0 ∨ N + L + 1 ≤ v := by
        by_contra hc; push Not at hc
        rcases le_or_gt v L with h1 | h1
        · exact absurd (hA.1 (by omega)) (by omega)
        · rcases le_or_gt v N with h2 | h2
          · exact hin ⟨by omega, h2⟩
          · exact absurd (hA.2 (by omega)) (by omega)
      rw [hI, if_neg (by omega)]
      rw [avg_congr (g := fun _ => (0 : ℝ)) fun t ht => (hshift t ht).trans (by
        rw [mem_Icc] at ht
        rcases hout with h0 | h0
        · rw [h0, zero_sub]
          have : (-t) % (Nt : ℤ) = Nt - t := by
            rw [show -t = (Nt - t) + (-1) * Nt by ring, Int.add_mul_emod_self_right,
              Int.emod_eq_of_lt (by omega) (by omega)]
          rw [this, if_neg (by omega)]
        · rw [Int.emod_eq_of_lt (by omega) (by omega), if_neg (by omega)])]
      exact (avg_const (nonempty_Icc.2 (by exact_mod_cast hL : (1 : ℤ) ≤ L)) 0).symm

/-! ## The strip -/

set_option maxHeartbeats 800000 in
/-- `E_z 1_I(z)(μ(z) + 1) ≤ (2 + ε)|I|/N_t` from `MajorantM4` with one form. -/
theorem strip_bound {d : ℕ} {Lmax Cc : ℝ} {χ : ℝ → ℝ} {w : ℕ} {Rr : ℝ} {b r j : ℕ} {y u : ℤ}
    {Nt : ℕ} [NeZero Nt] {Hr AC ε : ℝ} (hM : MPt d Lmax Cc χ w Rr b r y u Nt Hr AC ε)
    (hj : j ≤ d) (hL1 : 1 ≤ Lmax) (hC1 : 1 ≤ Cc) (hAC : 0 ≤ AC) (hNt : Hr ≤ Nt)
    (a1 a2 : ℤ) (N0 : ℕ) (hN0 : N0 < Nt) (hI : Icc a1 a2 ⊆ Icc (1 : ℤ) N0)
    (hIr : Hr ≤ (#(Icc a1 a2) : ℝ)) (ha : a1 ≤ a2) :
    avg univ (fun z => indZ Nt (Icc a1 a2) z * (mT χ w Rr (bJ b r j) y u Nt z + 1)) ≤
      (2 + ε) * #(Icc a1 a2) / Nt := by
  have hI' : Icc a1 a2 ⊆ Icc (1 : ℤ) Nt := fun x hx => by
    have := mem_Icc.1 (hI hx); rw [mem_Icc]; omega
  have hNt1 : 1 ≤ Nt := Nat.pos_of_ne_zero (NeZero.ne Nt)
  have key := hM 1 1 le_rfl (by exact_mod_cast hL1) le_rfl (by exact_mod_cast hC1) (fun _ => j)
    (fun _ => hj) (fun _ => 0) (fun _ => Nt) (fun _ => ⟨hNt, le_rfl⟩) (Icc a1 a2) ⟨a1, a2, rfl⟩
    hI' hIr (fun _ => 0)
    { deg := fun _ => by simp
      coeff := fun _ s _ => by simpa using hAC
      nonconst := fun i i' h => absurd (Subsingleton.elim i i') h
      range := fun _ _ _ => by simp; positivity }
  have hbox : (boxM (fun _ : Fin 1 => (0 : ℤ)) (fun _ => Nt)).Nonempty :=
    ⟨fun _ => 1, by simp [boxM, Fintype.mem_piFinset]; omega⟩
  have hIne : (Icc a1 a2).Nonempty := nonempty_Icc.2 ha
  have hfa : formsAvg (L := 1) χ w Rr b r y u Nt (Icc a1 a2) (fun _ : Fin 1 => (0 : ℤ))
      (fun _ => Nt) (fun _ : Fin 1 => (0 : MvPolynomial (Fin 1) ℤ)) (fun _ : Fin 1 => j) =
      (1 / (#(Icc a1 a2) : ℝ)) * ∑ x ∈ Icc a1 a2, muP χ w Rr (bJ b r j) y (u + wrapN Nt x) := by
    unfold formsAvg
    simp only [map_zero, add_zero, Fin.prod_univ_one, sum_const, nsmul_eq_mul]
    rw [← mul_sum]
    have : (#(boxM (fun _ : Fin 1 => (0 : ℤ)) (fun _ => Nt)) : ℝ) ≠ 0 := by
      exact_mod_cast hbox.card_pos.ne'
    field_simp
  rw [hfa] at key
  rw [avg_indZ_mul N0 hN0 _ hI]
  have hc : (0 : ℝ) < #(Icc a1 a2) := by exact_mod_cast hIne.card_pos
  have hsum : ∑ x ∈ Icc a1 a2, muP χ w Rr (bJ b r j) y (u + wrapN Nt x) ≤
      (1 + ε) * #(Icc a1 a2) := by
    have := (abs_le.1 key).2
    have h2 : (1 / (#(Icc a1 a2) : ℝ)) * ∑ x ∈ Icc a1 a2, muP χ w Rr (bJ b r j) y (u + wrapN Nt x)
        ≤ 1 + ε := by linarith
    rw [one_div, inv_mul_le_iff₀ hc] at h2
    linarith
  have e : ∑ n ∈ Icc a1 a2, (mT χ w Rr (bJ b r j) y u Nt (n : ZMod Nt) + 1) =
      ∑ x ∈ Icc a1 a2, muP χ w Rr (bJ b r j) y (u + wrapN Nt x) + #(Icc a1 a2) := by
    rw [sum_add_distrib]
    simp only [mT_cast, sum_const, nsmul_eq_mul, mul_one]
  rw [e]
  have hNt0 : (0 : ℝ) < Nt := by exact_mod_cast hNt1
  rw [div_eq_mul_inv, one_mul, mul_comm ((Nt : ℝ)⁻¹)]
  have h2 : (2 + ε) * (#(Icc a1 a2) : ℝ) = (1 + ε) * #(Icc a1 a2) + #(Icc a1 a2) := by ring
  have h3 : ∑ x ∈ Icc a1 a2, muP χ w Rr (bJ b r j) y (u + wrapN Nt x) + (#(Icc a1 a2) : ℝ) ≤
      (2 + ε) * #(Icc a1 a2) := by rw [h2]; linarith
  exact mul_le_mul_of_nonneg_right h3 (by positivity)

end H4P.HL.E.T1Dens
