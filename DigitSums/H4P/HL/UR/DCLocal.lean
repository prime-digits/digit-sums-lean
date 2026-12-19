import DigitSums.H4P.HL.UR.H4P_UrDualElim

/-!
# DCLocal — dual functions at dilated arguments are removed by the local Fejér cube

Paper 4 v7.6, Section 4, `lem:dual-insert` (l.426–452): the physical-space elimination of
`1`-bounded `U^r` dual functions.  This file packages the (already proved, audited)
`H4P.HL.UR.dual_insert_simultaneous_elim` for sums over an integer interval `[a, a')` with dual
functions evaluated at dilated arguments `k_i x (mod M)`:

  `‖∑_{x ∈ [a,a')} F(x) ∏_i 𝒞^{ε_i} D_i(k_i x)‖^{2^r} ≤ 2^{2^r} · Y^{2^r} · locCube r (win F a Y) Y J`

for every `1 ≤ J ≤ Y`, `Y = a' - a`, where `locCube` is the Fejér-weighted local `r`-cube average of
absolute inner means of `F` on `[a, a')`.  The right side does not involve `M`, `g` or the dilates
`k_i` other than through `F`.  Single dilate (`elim_single`) and pair of dilates (`elim_pair`) are
the two cases used by Proposition `box` / `lem:dual-insert`.

No `sorry`, no axioms beyond the standard three.
-/

open Finset BigOperators

namespace H4P.HL.UR.DC

open H4P.SpecHL H4P.HL.UR

/-- The window of `F : ℕ → ℂ` on `[a, a + Y)`, moved to `[0, Y) ⊆ ℤ`, zero elsewhere. -/
noncomputable def win (F : ℕ → ℂ) (a Y : ℕ) (y : ℤ) : ℂ :=
  if 0 ≤ y ∧ y < (Y : ℤ) then F (a + y.toNat) else 0

/-- Fejér-weighted local `r`-cube average of absolute inner means of `A` on `[0, Y)`, with
directions `s ∈ (-J, J)^r` weighted by `∏_j w_J(s_j)` (`w_J(s) = J⁻²(J - |s|)_+`). -/
noncomputable def locCube (r : ℕ) (A : ℤ → ℂ) (Y J : ℕ) : ℝ :=
  ∑ s ∈ Fintype.piFinset (fun _ : Fin r => Ioo (-(J : ℤ)) J),
    (∏ j : Fin r, fejerWeight J (s j)) *
      ‖((Y : ℂ)⁻¹) * ∑ y ∈ Ico (0 : ℤ) Y, cubeProdZ A y s‖

lemma locCube_nonneg (r : ℕ) (A : ℤ → ℂ) (Y J : ℕ) : 0 ≤ locCube r A Y J := by
  unfold locCube
  exact Finset.sum_nonneg fun s _ =>
    mul_nonneg (Finset.prod_nonneg fun j _ => fejerWeight_nonneg J (s j)) (norm_nonneg _)

lemma win_supp (F : ℕ → ℂ) (a Y : ℕ) : ∀ y : ℤ, y ∉ Ico (0 : ℤ) Y → win F a Y y = 0 := by
  intro y hy
  unfold win
  rw [if_neg]
  intro h
  exact hy (Finset.mem_Ico.2 h)

lemma sum_Ico_int_eq_range (Y : ℕ) (G : ℤ → ℂ) :
    ∑ y ∈ Ico (0 : ℤ) Y, G y = ∑ n ∈ range Y, G (n : ℤ) := by
  refine Finset.sum_nbij' (fun y => y.toNat) (fun n => (n : ℤ)) ?_ ?_ ?_ ?_ ?_
  · intro y hy
    simp only [Finset.mem_coe, Finset.mem_Ico, Finset.mem_range] at hy ⊢
    omega
  · intro n hn
    simp only [Finset.mem_coe, Finset.mem_Ico, Finset.mem_range] at hn ⊢
    omega
  · intro y hy
    simp only [Finset.mem_coe, Finset.mem_Ico] at hy
    omega
  · intro n _
    simp
  · intro y hy
    simp only [Finset.mem_coe, Finset.mem_Ico] at hy
    congr 1
    omega

/-- The interval sum with dual functions at dilated arguments, as a `y`-sum over `[0, Y)`. -/
lemma interval_sum_eq_dualProd (r M m : ℕ) [NeZero M] (g : Fin m → ZMod M → ℂ) (ε : Fin m → ℕ)
    (kk : Fin m → ℕ) (F : ℕ → ℂ) (a a' : ℕ) (haa : a ≤ a') :
    ∑ x ∈ Ico a a', F x * ∏ i : Fin m, conjPow (ε i) (dualFn r M (g i) ((kk i * x : ℕ) : ZMod M))
      = ∑ y ∈ Ico (0 : ℤ) (a' - a : ℕ),
          win F a (a' - a) y *
            dualProd r M m g ε (fun i => ((kk i * a : ℕ) : ZMod M)) (fun i => ((kk i : ℕ) : ZMod M)) y := by
  rw [sum_Ico_int_eq_range, Finset.sum_Ico_eq_sum_range]
  refine Finset.sum_congr rfl fun n hn => ?_
  simp only [Finset.mem_range] at hn
  have hw : win F a (a' - a) (n : ℤ) = F (a + n) := by
    unfold win
    rw [if_pos ⟨by omega, by exact_mod_cast hn⟩]
    simp
  rw [hw]
  unfold dualProd
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  congr 2
  push_cast
  ring

/-- `(1 + (J - 1)/Y)^{2^r - 1} ≤ 2^{2^r}` for `1 ≤ J ≤ Y`. -/
lemma factor_le (r Y J : ℕ) (hY : 1 ≤ Y) (hJ : 1 ≤ J) (hJY : J ≤ Y) :
    (1 + ((J : ℝ) - 1) / (Y : ℝ)) ^ (2 ^ r - 1) ≤ (2 : ℝ) ^ (2 ^ r) := by
  have hY0 : (0 : ℝ) < Y := by exact_mod_cast hY
  have h0 : 0 ≤ ((J : ℝ) - 1) / (Y : ℝ) := by
    apply div_nonneg _ hY0.le
    have : (1 : ℝ) ≤ J := by exact_mod_cast hJ
    linarith
  have h1 : ((J : ℝ) - 1) / (Y : ℝ) ≤ 1 := by
    rw [div_le_one hY0]
    have : (J : ℝ) ≤ Y := by exact_mod_cast hJY
    linarith
  calc (1 + ((J : ℝ) - 1) / (Y : ℝ)) ^ (2 ^ r - 1) ≤ (2 : ℝ) ^ (2 ^ r - 1) :=
        pow_le_pow_left₀ (by linarith) (by linarith) _
    _ ≤ (2 : ℝ) ^ (2 ^ r) := pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)

/-- **General dilated elimination.** For `m` copies of `1`-bounded `U^r` dual functions on `ℤ/Mℤ`
at dilated arguments `k_i x`, any `F : ℕ → ℂ`, any `a < a'` and any `1 ≤ J ≤ Y = a' - a`:
`‖∑_{x∈[a,a')} F(x) ∏_i 𝒞^{ε_i} D_i(k_i x)‖^{2^r} ≤ 2^{2^r} Y^{2^r} locCube r (win F a Y) Y J`.
The bound is independent of `M`, `g`, `ε` and `k`. -/
theorem elim_dilated (r M m : ℕ) [NeZero M] (g : Fin m → ZMod M → ℂ) (hg : ∀ i x, ‖g i x‖ ≤ 1)
    (ε : Fin m → ℕ) (kk : Fin m → ℕ) (F : ℕ → ℂ) (a a' : ℕ) (haa : a < a') (J : ℕ) (hJ : 1 ≤ J)
    (hJY : J ≤ a' - a) :
    ‖∑ x ∈ Ico a a', F x * ∏ i : Fin m, conjPow (ε i) (dualFn r M (g i) ((kk i * x : ℕ) : ZMod M))‖
        ^ (2 ^ r)
      ≤ (2 : ℝ) ^ (2 ^ r) * (((a' - a : ℕ) : ℝ) ^ (2 ^ r) * locCube r (win F a (a' - a)) (a' - a) J) := by
  set Y := a' - a with hYdef
  have hY : 1 ≤ Y := by omega
  have hY0 : (0 : ℝ) < Y := by exact_mod_cast hY
  rw [interval_sum_eq_dualProd r M m g ε kk F a a' haa.le]
  set S := ∑ y ∈ Ico (0 : ℤ) Y, win F a Y y *
    dualProd r M m g ε (fun i => ((kk i * a : ℕ) : ZMod M)) (fun i => ((kk i : ℕ) : ZMod M)) y
    with hSdef
  have hel := dual_insert_simultaneous_elim r M m Y J hY hJ (win F a Y) (win_supp F a Y) g hg ε
    (fun i => ((kk i * a : ℕ) : ZMod M)) (fun i => ((kk i : ℕ) : ZMod M))
  rw [← hSdef] at hel
  have hnorm : ‖((Y : ℂ)⁻¹) * S‖ = (Y : ℝ)⁻¹ * ‖S‖ := by
    rw [norm_mul, norm_inv, Complex.norm_natCast]
  rw [hnorm] at hel
  have hS : ‖S‖ = (Y : ℝ) * ((Y : ℝ)⁻¹ * ‖S‖) := by
    field_simp
  have hfac := factor_le r Y J hY hJ hJY
  have hlc := locCube_nonneg r (win F a Y) Y J
  have hel' : ((Y : ℝ)⁻¹ * ‖S‖) ^ (2 ^ r) ≤ (2 : ℝ) ^ (2 ^ r) * locCube r (win F a Y) Y J := by
    refine hel.trans ?_
    unfold locCube at hlc ⊢
    exact mul_le_mul_of_nonneg_right hfac hlc
  calc ‖S‖ ^ (2 ^ r) = (Y : ℝ) ^ (2 ^ r) * ((Y : ℝ)⁻¹ * ‖S‖) ^ (2 ^ r) := by
        rw [← mul_pow, ← hS]
    _ ≤ (Y : ℝ) ^ (2 ^ r) * ((2 : ℝ) ^ (2 ^ r) * locCube r (win F a Y) Y J) :=
        mul_le_mul_of_nonneg_left hel' (by positivity)
    _ = (2 : ℝ) ^ (2 ^ r) * ((Y : ℝ) ^ (2 ^ r) * locCube r (win F a Y) Y J) := by ring

/-- **Single dilate** (`lem:dual-insert`, single-dilate case): `D(kx)` inserted. -/
theorem elim_single (r M : ℕ) [NeZero M] (g : ZMod M → ℂ) (hg : ∀ x, ‖g x‖ ≤ 1) (k : ℕ)
    (F : ℕ → ℂ) (a a' : ℕ) (haa : a < a') (J : ℕ) (hJ : 1 ≤ J) (hJY : J ≤ a' - a) :
    ‖∑ x ∈ Ico a a', F x * dualFn r M g ((k * x : ℕ) : ZMod M)‖ ^ (2 ^ r)
      ≤ (2 : ℝ) ^ (2 ^ r) * (((a' - a : ℕ) : ℝ) ^ (2 ^ r) * locCube r (win F a (a' - a)) (a' - a) J) := by
  have h := elim_dilated r M 1 (fun _ => g) (fun _ x => hg x) (fun _ => 0) (fun _ => k) F a a' haa
    J hJ hJY
  have he : ∀ x : ℕ, (∏ i : Fin 1, conjPow ((fun _ => 0) i)
      (dualFn r M ((fun _ => g) i) ((((fun _ => k) i) * x : ℕ) : ZMod M)))
      = dualFn r M g ((k * x : ℕ) : ZMod M) := by
    intro x
    simp [conjPow]
  simp_rw [he] at h
  exact h

/-- **Pair of dilates** (`lem:dual-insert`, pair-dilate case): `D₁(k₁x) · conj D₂(k₂x)` inserted. -/
theorem elim_pair (r M : ℕ) [NeZero M] (g₁ g₂ : ZMod M → ℂ) (hg₁ : ∀ x, ‖g₁ x‖ ≤ 1)
    (hg₂ : ∀ x, ‖g₂ x‖ ≤ 1) (k₁ k₂ : ℕ)
    (F : ℕ → ℂ) (a a' : ℕ) (haa : a < a') (J : ℕ) (hJ : 1 ≤ J) (hJY : J ≤ a' - a) :
    ‖∑ x ∈ Ico a a', F x * (dualFn r M g₁ ((k₁ * x : ℕ) : ZMod M) *
        starRingEnd ℂ (dualFn r M g₂ ((k₂ * x : ℕ) : ZMod M)))‖ ^ (2 ^ r)
      ≤ (2 : ℝ) ^ (2 ^ r) * (((a' - a : ℕ) : ℝ) ^ (2 ^ r) * locCube r (win F a (a' - a)) (a' - a) J) := by
  have h := elim_dilated r M 2 ![g₁, g₂] (by intro i x; fin_cases i <;> simp [hg₁, hg₂]) ![0, 1]
    ![k₁, k₂] F a a' haa J hJ hJY
  have he : ∀ x : ℕ, (∏ i : Fin 2, conjPow (![0, 1] i)
      (dualFn r M (![g₁, g₂] i) (((![k₁, k₂] i) * x : ℕ) : ZMod M)))
      = dualFn r M g₁ ((k₁ * x : ℕ) : ZMod M) *
        starRingEnd ℂ (dualFn r M g₂ ((k₂ * x : ℕ) : ZMod M)) := by
    intro x
    rw [Fin.prod_univ_two]
    simp [conjPow]
  simp_rw [he] at h
  exact h

/-- Trivial bound: for `‖A‖ ≤ 1` the local cube average is at most `1`. -/
lemma locCube_le_one (r : ℕ) (A : ℤ → ℂ) (hA : ∀ y, ‖A y‖ ≤ 1) (Y J : ℕ) (hJ : 1 ≤ J) :
    locCube r A Y J ≤ 1 := by
  unfold locCube
  have hin : ∀ s : Fin r → ℤ, ‖((Y : ℂ)⁻¹) * ∑ y ∈ Ico (0 : ℤ) Y, cubeProdZ A y s‖ ≤ 1 := by
    intro s
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    rcases Nat.eq_zero_or_pos Y with h0 | hYp
    · subst h0; simp
    have hY0 : (0 : ℝ) < Y := by exact_mod_cast hYp
    have hsum : ‖∑ y ∈ Ico (0 : ℤ) Y, cubeProdZ A y s‖ ≤ Y := by
      refine (norm_sum_le _ _).trans ?_
      have : ∀ y ∈ Ico (0 : ℤ) Y, ‖cubeProdZ A y s‖ ≤ 1 := by
        intro y _
        unfold cubeProdZ
        exact prod_norm_le_one _ _ fun ω _ => by rw [norm_conjPow]; exact hA _
      refine (Finset.sum_le_sum this).trans ?_
      simp
    calc (Y : ℝ)⁻¹ * ‖∑ y ∈ Ico (0 : ℤ) Y, cubeProdZ A y s‖ ≤ (Y : ℝ)⁻¹ * Y :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 1 := inv_mul_cancel₀ hY0.ne'
  calc ∑ s ∈ Fintype.piFinset (fun _ : Fin r => Ioo (-(J : ℤ)) J),
        (∏ j : Fin r, fejerWeight J (s j)) * ‖((Y : ℂ)⁻¹) * ∑ y ∈ Ico (0 : ℤ) Y, cubeProdZ A y s‖
      ≤ ∑ s ∈ Fintype.piFinset (fun _ : Fin r => Ioo (-(J : ℤ)) J), (∏ j : Fin r, fejerWeight J (s j)) := by
        refine Finset.sum_le_sum fun s _ => ?_
        have h0 : 0 ≤ ∏ j : Fin r, fejerWeight J (s j) :=
          Finset.prod_nonneg fun j _ => fejerWeight_nonneg J (s j)
        calc (∏ j : Fin r, fejerWeight J (s j)) * ‖((Y : ℂ)⁻¹) * ∑ y ∈ Ico (0 : ℤ) Y, cubeProdZ A y s‖
            ≤ (∏ j : Fin r, fejerWeight J (s j)) * 1 := mul_le_mul_of_nonneg_left (hin s) h0
          _ = _ := mul_one _
    _ = ∏ _j : Fin r, ∑ t ∈ Ioo (-(J : ℤ)) J, fejerWeight J t := by
        rw [Finset.prod_univ_sum]
    _ = 1 := by
        rw [fejerWeight_sum_eq_one J hJ]
        simp

end H4P.HL.UR.DC

#print axioms H4P.HL.UR.DC.elim_dilated
#print axioms H4P.HL.UR.DC.elim_single
#print axioms H4P.HL.UR.DC.elim_pair
#print axioms H4P.HL.UR.DC.locCube_le_one
