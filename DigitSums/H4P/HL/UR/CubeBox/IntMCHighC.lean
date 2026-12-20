import DigitSums.H4P.HL.UR.CubeBox.IntMCHighB

/-!
# G5 (App. G plan): `HFinishMC` (after all steps only the digits below `2A` of every label remain)

Port of `H4.IntU.hFinishU_holds` (with `hRangeU_holds`) to the corner family.

* `ZRangeMC`, `zRangeMC_holds`: every sample position `z = z_ω + Q y` is within `X/2` of `x`
  (the displacement part of `hRangeU_holds`, verbatim).
* `MC.FdP_full`: when, for every label `ι`, the deleted words of `ι` tile `[2A, dν + C_P)` and
  `0 ≤ P(m z + ρ ι) < b^{dν + C_P}`, the phase `FdP` is the family low part `flowFam`
  (digit tiling `claim_high_bands_deleted_sb_tile`, label by label).
* The label arguments: `m z + ρ ι ∈ [X/4, 4bX]` for `1 ≤ m < b`, `|ρ| ≤ X^{1/2}`, `ν` large; this is
  where `C_P⁺` (`CPOKM`: `C_P` valid on `[0, 4bX]`, G3-CORNERS §12) is used.
* **`hFinishMC_holds : HFinishMC b d γ q`** (PROVED, `b ≥ 2`, `d ≥ 3`; `η = 1/2`).
-/

open Finset Polynomial

namespace H4P.HL.UR.DC.IntMC

open H4P.HL.UR.DC.CubeBox H4P.HL.UR.DC.MultiCorner
open H4.Int H4.IntU
open scoped Classical

/-- the sample positions are within `X/2` of the base point (no constants). -/
def ZRangeMC (b d : ℕ) : Prop :=
  RegimeU d (fun pr => ForPU b d pr (fun _ cts => ∀ Nmax : ℕ, ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
      ∀ N ≤ Nmax, ∀ s : Sched (cts ν).H N, ∀ x ∈ Finset.Ico ((cts ν).Xn : ℤ) (2 * (cts ν).Xn),
      ∀ M ∈ (cts ν).Mset, ∀ u ∈ (cts ν).ubox, ∀ t ∈ (cts ν).tbox s, ∀ t' ∈ (cts ν).tbox s,
      ∀ ω : Fin N → Bool, ∀ y < (cts ν).Y,
        |((((cts ν).zc s x M u t t' ω + ((cts ν).Q : ℤ) * y : ℤ)) : ℝ) - x| ≤ (b : ℝ) ^ ν / 2))

set_option maxHeartbeats 2000000 in
theorem zRangeMC_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) : ZRangeMC b d := by
  intro m E hE a0 c0 l' ha1 ha2 hc0 hs
  refine ⟨0, fun k _ _ => ⟨1 / 100, by norm_num, fun η1 hη1 hη1' =>
    ⟨1, one_pos, fun χ hχ hχ1 => ?_⟩⟩⟩
  intro P hPd hlead CP hCP ν1 bands hbands Nmax
  subst hPd
  dsimp (config := { zeta := false }) only [withCP] at hbands ⊢
  set pr : Prm := ⟨m, E, a0, k, CP, η1, χ⟩ with hpr
  set d := P.natDegree with hdd
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hE.1
  have hΔ : 0 < Dl d pr := by
    unfold Dl lam; simp only [hpr]; positivity
  set Hmax : ℕ := ⌈4 * ((d : ℝ) + 1) / Dl d pr⌉₊ with hHmax
  have hHb : ∀ ν, ν1 ≤ ν → CP ≤ ν → 1 ≤ ν → (bands ν).H ≤ Hmax := by
    intro ν hν hCPν hν1
    obtain ⟨hH1, hbot, htop, hcont, hlen⟩ := hbands ν hν
    have tele : ∀ n, n < (bands ν).H → ∑ h ∈ Finset.range (n + 1),
        (((bands ν).top h : ℝ) - (bands ν).bot h) = (bands ν).top n - (bands ν).bot 0 := by
      intro n
      induction n with
      | zero => intro _; simp
      | succ n ih =>
        intro hn
        rw [Finset.sum_range_succ, ih (by omega), hcont n (by omega)]
        ring
    have hsum := tele ((bands ν).H - 1) (by omega)
    rw [show (bands ν).H - 1 + 1 = (bands ν).H by omega, htop, hbot] at hsum
    have hlow : ∀ h ∈ Finset.range (bands ν).H,
        Dl d pr * ν / 4 ≤ ((bands ν).top h : ℝ) - (bands ν).bot h :=
      fun h hh => (hlen h (Finset.mem_range.1 hh)).1
    have hcn := Finset.card_nsmul_le_sum _ _ _ hlow
    rw [Finset.card_range, nsmul_eq_mul, hsum] at hcn
    have hνr : (1 : ℝ) ≤ ν := by exact_mod_cast hν1
    have hCPr : (CP : ℝ) ≤ ν := by exact_mod_cast hCPν
    have hA : (0 : ℝ) ≤ ((2 * Aex ν : ℕ) : ℝ) := by positivity
    push_cast at hcn hA
    have key : ((bands ν).H : ℝ) * (Dl d pr * ν) ≤ 4 * (((d : ℝ) + 1) * ν) := by
      nlinarith
    have hle : ((bands ν).H : ℝ) ≤ 4 * ((d : ℝ) + 1) / Dl d pr := by
      rw [le_div_iff₀ hΔ]
      have hν0 : (0 : ℝ) < ν := by linarith
      nlinarith
    exact Nat.cast_le.1 (hle.trans (Nat.le_ceil _))
  -- exponents
  have hlam : lam d ≤ 1 / 3000 := by
    unfold lam
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (3 : ℝ) ≤ d := by exact_mod_cast hd
    nlinarith
  have hlam0 : 0 ≤ lam d := by unfold lam; positivity
  have hmu : mu d ≤ 1 / 20 := by
    unfold mu; split_ifs
    · norm_num
    · linarith
  have hmu0 : 0 ≤ mu d := by unfold mu; split_ifs <;> [norm_num; exact hlam0]
  set e1 : ℝ := 3 * lam d + mu d with he1
  have he1le : e1 + η1 ≤ 0.91 := by rw [he1]; linarith
  have he2le : (0.9 : ℝ) + η1 ≤ 0.91 := by linarith
  set K : ℝ := 2 * (Hmax : ℝ) + 2 * Nmax + 1 with hK
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have ht1 : Filter.Tendsto (fun ν : ℕ => ((b : ℝ) ^ ν) ^ (0.09 : ℝ)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp (tendsto_pow_atTop_atTop_of_one_lt hb1)
  obtain ⟨νa, hνa⟩ := Filter.eventually_atTop.1 (ht1.eventually_ge_atTop (2 * K))
  obtain ⟨r0, hr0⟩ := claim_high_bands_deleted_P_nonneg P (by omega) hlead
  have ht2 : Filter.Tendsto (fun ν : ℕ => ((b : ℝ) ^ ν)) Filter.atTop Filter.atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hb1
  obtain ⟨νr, hνr⟩ := Filter.eventually_atTop.1 (ht2.eventually_ge_atTop (2 * |r0|))
  refine ⟨max (max ν1 (max CP 1)) (max νa νr), fun ν hν => ?_⟩
  have hν1 : ν1 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hν
  have hνCP : CP ≤ ν :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hν
  have hνone : 1 ≤ ν :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hν
  have hνa' : νa ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν
  have hνr' : νr ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hν
  have hH := hHb ν hν1 hνCP hνone
  set ct : Ctx := ⟨b, P, pr, ν, bands ν⟩ with hct
  intro N hN s x hx M hM u hu t ht t' ht' ω y hy
  set X : ℝ := (b : ℝ) ^ ν with hX
  have hX1 : 1 ≤ X := one_le_pow₀ hb1.le
  have hX0 : 0 < X := by linarith
  have hXr : ct.Xr = X := rfl
  have hBOK := hbands ν hν1
  -- the pieces
  have hq : ∀ h : Fin ct.H, (ct.q h M : ℝ) ≤ 2 * X ^ e1 := by
    intro h
    have ha := claim_high_bands_deleted_a_le P pr ν (bands ν) hE ha1 ha2 hBOK h h.2
    have hbp : (b : ℝ) ^ ((bands ν).a h) ≤ X ^ (3 * lam d) :=
      claim_high_bands_deleted_rpow_nat b (by omega) _ ν _ ha
    have hMle : (M : ℝ) ≤ 2 * X ^ (mu d) := by
      have := (Finset.mem_Icc.1 hM).2
      have h2 : (0 : ℝ) ≤ 2 * X ^ (mu d) := by positivity
      exact (Nat.cast_le.2 this).trans (Nat.floor_le h2)
    show (((b : ℤ) ^ ((bands ν).a h) * (M : ℤ) : ℤ) : ℝ) ≤ 2 * X ^ e1
    push_cast
    rw [he1, Real.rpow_add hX0]
    calc (b : ℝ) ^ ((bands ν).a h) * M ≤ X ^ (3 * lam d) * (2 * X ^ (mu d)) :=
          mul_le_mul hbp hMle (by positivity) (by positivity)
      _ = 2 * (X ^ (3 * lam d) * X ^ (mu d)) := by ring
  have hηh : ∀ h : ℕ, ct.η h ≤ η1 := by
    intro h
    show χ ^ (2 * h) * η1 ≤ η1
    have : χ ^ (2 * h) ≤ 1 := pow_le_one₀ hχ.le hχ1.le
    nlinarith
  have hηh0 : ∀ h : ℕ, 0 ≤ ct.η h := fun h => by
    show 0 ≤ χ ^ (2 * h) * η1
    positivity
  have hXrn : 0 ≤ ct.Xr := by rw [hXr]; exact hX0.le
  have hR : ∀ h : ℕ, (ct.R h : ℝ) ≤ X ^ η1 := by
    intro h
    refine (Nat.floor_le (Real.rpow_nonneg hXrn _)).trans ?_
    exact Real.rpow_le_rpow_of_exponent_le hX1 (hηh h)
  have hG : ∀ h : ℕ, (ct.G h : ℝ) ≤ X ^ η1 := by
    intro h
    refine (Nat.floor_le (Real.rpow_nonneg hXrn _)).trans ?_
    exact Real.rpow_le_rpow_of_exponent_le hX1 (by linarith [hηh h, hηh0 h])
  have hQ : (ct.Q : ℝ) ≤ X ^ (0.9 : ℝ) := by
    show ((b ^ Aex ν : ℕ) : ℝ) ≤ X ^ (0.9 : ℝ)
    push_cast
    apply claim_high_bands_deleted_rpow_nat b (by omega)
    exact Nat.floor_le (by positivity)
  have hE1 : X ^ (e1 + η1) ≤ X ^ (0.91 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 he1le
  have hE2 : X ^ ((0.9 : ℝ) + η1) ≤ X ^ (0.91 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 he2le
  -- the displacement
  have hS1 : |((∑ h : Fin ct.H, ct.q h M * (u h : ℤ) : ℤ) : ℝ)| ≤ Hmax * (2 * X ^ (0.91 : ℝ)) := by
    push_cast
    calc _ ≤ ∑ h : Fin ct.H, |(ct.q h M : ℝ) * (u h : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ h : Fin ct.H, 2 * X ^ (0.91 : ℝ) := by
          refine Finset.sum_le_sum fun h _ => ?_
          have hu' : (u h : ℝ) ≤ X ^ η1 := by
            have := (Fintype.mem_piFinset.1 hu) h
            exact (Nat.cast_le.2 (Finset.mem_range.1 this).le).trans (hR h)
          have hq0 : (0 : ℝ) ≤ ct.q h M := by
            show (0 : ℝ) ≤ (((b : ℤ) ^ ((bands ν).a h) * (M : ℤ) : ℤ) : ℝ)
            push_cast; positivity
          rw [abs_of_nonneg (mul_nonneg hq0 (Nat.cast_nonneg _))]
          calc (ct.q h M : ℝ) * u h ≤ 2 * X ^ e1 * X ^ η1 :=
                mul_le_mul (hq h) hu' (Nat.cast_nonneg _) (by positivity)
            _ = 2 * X ^ (e1 + η1) := by rw [mul_assoc, ← Real.rpow_add hX0]
            _ ≤ 2 * X ^ (0.91 : ℝ) := by linarith
      _ = ct.H * (2 * X ^ (0.91 : ℝ)) := by simp
      _ ≤ Hmax * (2 * X ^ (0.91 : ℝ)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast hH
  have hS2 : |((∑ i : Fin N, (if ω i then ct.q (s.band i) M * ((t i : ℤ) - t' i) else 0) : ℤ) : ℝ)|
      ≤ Nmax * (2 * X ^ (0.91 : ℝ)) := by
    push_cast
    calc _ ≤ ∑ i : Fin N, |(if ω i then (ct.q (s.band i) M : ℝ) * ((t i : ℝ) - t' i) else 0)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin N, 2 * X ^ (0.91 : ℝ) := by
          refine Finset.sum_le_sum fun i _ => ?_
          split_ifs
          · have hti : (t i : ℝ) ≤ X ^ η1 :=
              (Nat.cast_le.2 (Finset.mem_range.1 ((Fintype.mem_piFinset.1 ht) i)).le).trans (hG _)
            have hti' : (t' i : ℝ) ≤ X ^ η1 :=
              (Nat.cast_le.2 (Finset.mem_range.1 ((Fintype.mem_piFinset.1 ht') i)).le).trans (hG _)
            have hd' : |(t i : ℝ) - t' i| ≤ X ^ η1 := by
              rw [abs_le]; constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (t i),
                Nat.cast_nonneg (α := ℝ) (t' i)]
            have hq0 : (0 : ℝ) ≤ ct.q (s.band i) M := by
              show (0 : ℝ) ≤ (((b : ℤ) ^ ((bands ν).a (s.band i)) * (M : ℤ) : ℤ) : ℝ)
              push_cast; positivity
            rw [abs_mul, abs_of_nonneg hq0]
            calc (ct.q (s.band i) M : ℝ) * |(t i : ℝ) - t' i| ≤ 2 * X ^ e1 * X ^ η1 :=
                  mul_le_mul (hq _) hd' (abs_nonneg _) (by positivity)
              _ = 2 * X ^ (e1 + η1) := by rw [mul_assoc, ← Real.rpow_add hX0]
              _ ≤ 2 * X ^ (0.91 : ℝ) := by linarith
          · simp; positivity
      _ = N * (2 * X ^ (0.91 : ℝ)) := by simp
      _ ≤ Nmax * (2 * X ^ (0.91 : ℝ)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast hN
  have hS3 : |(((ct.Q : ℤ) * (y : ℤ) : ℤ) : ℝ)| ≤ X ^ (0.91 : ℝ) := by
    push_cast
    rw [abs_of_nonneg (by positivity)]
    have hy' : (y : ℝ) ≤ X ^ η1 := (Nat.cast_le.2 hy.le).trans (hR _)
    calc (ct.Q : ℝ) * y ≤ X ^ (0.9 : ℝ) * X ^ η1 :=
          mul_le_mul hQ hy' (Nat.cast_nonneg _) (by positivity)
      _ = X ^ ((0.9 : ℝ) + η1) := by rw [Real.rpow_add hX0]
      _ ≤ _ := hE2
  -- the position
  set n : ℤ := ct.zc s x M u t t' ω + (ct.Q : ℤ) * y with hn
  have hnx : |(n : ℝ) - x| ≤ K * X ^ (0.91 : ℝ) := by
    have e : (n : ℝ) - x = ((∑ h : Fin ct.H, ct.q h M * (u h : ℤ) : ℤ) : ℝ) +
        ((∑ i : Fin N, (if ω i then ct.q (s.band i) M * ((t i : ℤ) - t' i) else 0) : ℤ) : ℝ) +
        (((ct.Q : ℤ) * (y : ℤ) : ℤ) : ℝ) := by
      rw [hn]; unfold Ctx.zc; push_cast; ring
    rw [e]
    calc _ ≤ |((∑ h : Fin ct.H, ct.q h M * (u h : ℤ) : ℤ) : ℝ)| +
          |((∑ i : Fin N, (if ω i then ct.q (s.band i) M * ((t i : ℤ) - t' i) else 0) : ℤ) : ℝ)| +
          |(((ct.Q : ℤ) * (y : ℤ) : ℤ) : ℝ)| := abs_add_three _ _ _
      _ ≤ Hmax * (2 * X ^ (0.91 : ℝ)) + Nmax * (2 * X ^ (0.91 : ℝ)) + X ^ (0.91 : ℝ) := by
          linarith
      _ = K * X ^ (0.91 : ℝ) := by rw [hK]; ring
  have hsmall : K * X ^ (0.91 : ℝ) ≤ X / 2 := by
    have h1 := hνa ν hνa'
    have hsplit : X = X ^ (0.91 : ℝ) * X ^ (0.09 : ℝ) := by
      rw [← Real.rpow_add hX0]; norm_num
    have h91 : 0 ≤ X ^ (0.91 : ℝ) := by positivity
    have : K * X ^ (0.91 : ℝ) * 2 ≤ X ^ (0.91 : ℝ) * X ^ (0.09 : ℝ) := by
      nlinarith [mul_le_mul_of_nonneg_left h1 h91]
    rw [← hsplit] at this
    linarith
  have hxr : (ct.Xn : ℝ) = X := by show ((b ^ ν : ℕ) : ℝ) = X; push_cast; rfl
  have hx1 : X ≤ (x : ℝ) := by
    have := (Finset.mem_Ico.1 hx).1
    rw [← hxr]; exact_mod_cast this
  have hx2 : (x : ℝ) < 2 * X := by
    have := (Finset.mem_Ico.1 hx).2
    rw [← hxr]; exact_mod_cast this
  have hn1 : X / 2 ≤ (n : ℝ) := by
    have := (abs_le.1 hnx).1; linarith
  have hn2 : (n : ℝ) ≤ 4 * X := by
    have := (abs_le.1 hnx).2; linarith
  exact hnx.trans hsmall


theorem sb_cube_eq (b : ℕ) (n : ℤ) (hn : 0 ≤ n) : sb b n = H4.Spec.sb b n := by
  unfold sb H4.Spec.sb
  congr 2
  omega

namespace MC

variable (ct : Ctx) {q : ℕ} (m : ℕ) (ρ : (Fin q → Bool) → ℤ)

/-- all words deleted: the family phase is its low part. -/
theorem FdP_full (hb : 2 ≤ ct.b) {N : ℕ} (ms : MSched ct.H N q) (ω : Fin N → Bool)
    (ε : (Fin q → Bool) → ℕ) (γ : ℝ) (Rp : ℝ[X]) (z : ℤ) (hz : 0 ≤ z)
    (hW1 : ∀ ι, ∀ w ∈ delsP ct ms N ω ι,
      2 * ct.A ≤ w.1 ∧ w.1 < w.2 ∧ w.2 ≤ ct.d * ct.ν + ct.pr.CP)
    (hW2 : ∀ ι, ∀ n : ℕ, 2 * ct.A ≤ n → n < ct.d * ct.ν + ct.pr.CP →
      ∃! w : ℕ × ℕ, w ∈ delsP ct ms N ω ι ∧ w.1 ≤ n ∧ n < w.2)
    (hV : ∀ ι, 0 ≤ ct.P.eval ((m : ℤ) * z + ρ ι) ∧
      ct.P.eval ((m : ℤ) * z + ρ ι) < (ct.b : ℤ) ^ (ct.d * ct.ν + ct.pr.CP)) :
    FdP ct m ρ ms N ω ε γ Rp z = flowFam ct m ρ ε γ Rp z := by
  have hz' : ((z.toNat : ℕ) : ℤ) = z := Int.toNat_of_nonneg hz
  have hzr : ((z.toNat : ℕ) : ℝ) = (z : ℝ) := by
    rw [show ((z.toNat : ℕ) : ℝ) = (((z.toNat : ℕ) : ℤ) : ℝ) by push_cast; rfl, hz']
  unfold FdP famF flowFam
  rw [hz', hzr, mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun ι _ => ?_
  rw [← conjPow_mul]
  congr 1
  obtain ⟨h0, h1⟩ := hV ι
  have hmod : 0 ≤ ct.P.eval ((m : ℤ) * z + ρ ι) % (ct.b : ℤ) ^ (2 * ct.A) :=
    Int.emod_nonneg _ (pow_ne_zero _ (by exact_mod_cast (by omega : ct.b ≠ 0)))
  have tile := claim_high_bands_deleted_sb_tile ct.b hb _ h0 (2 * ct.A) _ h1 _ (hW1 ι) (hW2 ι)
  rw [e_eq_spec, e_eq_spec, claim_high_bands_deleted_e_add, sb_cube_eq _ _ h0,
    sb_cube_eq _ _ hmod, tile]
  congr 1; ring

end MC

set_option maxHeartbeats 2000000 in
/-- **`HFinishMC` PROVED** (`η = 1/2`). -/
theorem hFinishMC_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (γ : ℝ) (q : ℕ) :
    HFinishMC b d γ q := by
  intro mm E hE a0 c0 l' ha1 ha2 hc0 hs
  obtain ⟨k0, hk⟩ := zRangeMC_holds b hb d hd mm E hE a0 c0 l' ha1 ha2 hc0 hs
  refine ⟨k0, fun k hk1 hk2 => ?_⟩
  obtain ⟨η0, hη0, H⟩ := hk k hk1 hk2
  refine ⟨η0, hη0, fun η1 hη1a hη1b => ?_⟩
  obtain ⟨χ0, hχ0, G⟩ := H η1 hη1a hη1b
  refine ⟨χ0, hχ0, fun χ hχa hχb => ?_⟩
  refine ⟨1 / 2, by norm_num, ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands hCPM Nmax
  obtain ⟨νR, hR⟩ := G χ hχa hχb P hPd hlead CP hCP ν1 bands hbands Nmax
  dsimp (config := { zeta := false }) only [withCP] at hR hCPM ⊢
  set pr : Prm := ⟨mm, E, a0, k, CP, η1, χ⟩ with hpr
  have hd1 : 1 ≤ P.natDegree := by omega
  obtain ⟨r0, hr0⟩ := claim_high_bands_deleted_P_nonneg P hd1 hlead
  obtain ⟨νs, hνs⟩ := tend_pow b hb (1 / 2) (by norm_num) (4 + |r0|)
  refine ⟨max νR νs, fun ν hν => ?_⟩
  have hνR : νR ≤ ν := le_trans (le_max_left _ _) hν
  have hνs' : νs ≤ ν := le_trans (le_max_right _ _) hν
  set ct : Ctx := ⟨b, P, pr, ν, bands ν⟩ with hct
  intro Rp m ρ hFam ε N hN ms _ hsINT
  obtain ⟨hm1, hm2, _, hρb⟩ := hFam
  apply le_of_eq
  have hbct : 2 ≤ ct.b := hb
  set X : ℝ := (b : ℝ) ^ ν with hX
  have hX1 : 1 ≤ X := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ b))
  have hX0 : 0 < X := by linarith
  have hsq : X = X ^ (1 / 2 : ℝ) * X ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add hX0]; norm_num
  have hs4 := hνs ν hνs'
  have hsqrt0 : 0 ≤ X ^ (1 / 2 : ℝ) := by positivity
  have hρ4 : X ^ (1 / 2 : ℝ) ≤ X / 4 := by nlinarith [abs_nonneg r0]
  have hr4 : r0 ≤ X / 4 := by nlinarith [le_abs_self r0, abs_nonneg r0]
  -- the label arguments at a sample position
  have hlab : ∀ z : ℤ, X / 2 ≤ (z : ℝ) → (z : ℝ) ≤ 5 * X / 2 → ∀ ι,
      0 ≤ ct.P.eval ((m : ℤ) * z + ρ ι) ∧
        ct.P.eval ((m : ℤ) * z + ρ ι) < (ct.b : ℤ) ^ (ct.d * ct.ν + ct.pr.CP) := by
    intro z hz1 hz2 ι
    have hmr1 : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    have hmr2 : (m : ℝ) + 1 ≤ b := by exact_mod_cast hm2
    have hρι : |(ρ ι : ℝ)| ≤ X / 4 := by
      have := hρb ι
      rw [Int.cast_abs] at this
      exact this.trans hρ4
    set n : ℤ := (m : ℤ) * z + ρ ι with hn
    have hnr : (n : ℝ) = (m : ℝ) * z + ρ ι := by rw [hn]; push_cast; ring
    have hn1 : X / 4 ≤ (n : ℝ) := by
      have := (abs_le.1 hρι).1
      nlinarith
    have hn2 : (n : ℝ) ≤ 4 * ((b : ℝ) * X) := by
      have := (abs_le.1 hρι).2
      nlinarith
    have hn0 : 0 ≤ n := by
      have : (0 : ℝ) ≤ n := by linarith
      exact_mod_cast this
    have hn4 : n ≤ 4 * (b : ℤ) ^ (ν + 1) := by
      have : (n : ℝ) ≤ ((4 * (b : ℤ) ^ (ν + 1) : ℤ) : ℝ) := by
        push_cast; rw [pow_succ]; rw [hX] at hn2; linarith
      exact_mod_cast this
    refine ⟨hr0 n (by linarith), ?_⟩
    have := hCPM ν n hn0 hn4
    exact lt_of_le_of_lt (le_abs_self _) this
  unfold MC.PhiP MC.termP
  rw [show (2 * (ct.Xn : ℤ)) = ((2 * ct.Xn : ℕ) : ℤ) by push_cast; ring,
    claim_high_bands_deleted_Ico_cast]
  apply Finset.sum_congr rfl; intro x hx'
  have hx : (x : ℤ) ∈ Finset.Ico (ct.Xn : ℤ) (2 * ct.Xn) := by
    rw [Finset.mem_Ico] at hx' ⊢
    exact ⟨by exact_mod_cast hx'.1, by push_cast at hx'; exact_mod_cast hx'.2⟩
  have hxr : (ct.Xn : ℝ) = X := by show ((b ^ ν : ℕ) : ℝ) = X; push_cast; rfl
  have hx1 : X ≤ ((x : ℤ) : ℝ) := by
    have := (Finset.mem_Ico.1 hx).1
    rw [← hxr]; exact_mod_cast this
  have hx2 : ((x : ℤ) : ℝ) < 2 * X := by
    have := (Finset.mem_Ico.1 hx).2
    rw [← hxr]; exact_mod_cast this
  apply Finset.sum_congr rfl; intro M hM
  apply Finset.sum_congr rfl; intro u hu
  apply Finset.sum_congr rfl; intro t ht
  apply Finset.sum_congr rfl; intro t' ht'
  have hlaw : MC.lawKP ct m ρ ms N x M u t t' = MC.lawWP ct m ρ ms x M u t t' := by
    unfold MC.lawKP MC.lawWP
    exact congrArg (HMul.hMul _) (Finset.prod_congr rfl fun i _ => if_pos i.2)
  have hT : claim_high_bands_deleted_T ct ct.H u = {u} := by
    rw [claim_high_bands_deleted_T_eq ct ct.H u hu]
    rw [show (fun h : Fin ct.H => if (h : ℕ) < ct.H then ({u h} : Finset ℕ) else Finset.range (ct.R h))
        = fun h => {u h} from funext fun h => if_pos h.2]
    exact Fintype.piFinset_singleton u
  have hPc : claim_high_bands_deleted_Pc ct ct.H = 1 := by
    unfold claim_high_bands_deleted_Pc
    exact Finset.prod_eq_one fun h _ => if_neg (by have := h.2; omega)
  have hω : (Finset.univ.filter fun ω : Fin N → Bool => ∀ i : Fin N, N ≤ (i : ℕ) → ω i = false)
      = Finset.univ := Finset.filter_true_of_mem fun ω _ i hi => absurd i.2 (by omega)
  have hinner : MC.innerP ct m ρ ms N N ct.H ε γ Rp x M u t t' =
      ((ct.Y : ℂ))⁻¹ * ∑ y ∈ Finset.range ct.Y,
        ∏ ω : Fin N → Bool, H4.cpow ω
          (MC.flowFam ct m ρ ε γ Rp (ct.zc ms.s x M u t t' ω + (ct.Q : ℤ) * y)) := by
    rw [MC.innerP_eq, hT, Finset.sum_singleton, hPc, one_mul]
    unfold MC.SP
    rw [hω]
    push_cast
    refine congrArg (HMul.hMul _) (Finset.sum_congr rfl fun y hy => Finset.prod_congr rfl fun ω _ => ?_)
    have hr := hR ν hνR N hN ms.s x hx M hM u hu t ht t' ht' ω y (Finset.mem_range.1 hy)
    set z : ℤ := ct.zc ms.s x M u t t' ω + (ct.Q : ℤ) * y with hz
    have hz1 : X / 2 ≤ (z : ℝ) := by have := (abs_le.1 hr).1; linarith
    have hz2 : (z : ℝ) ≤ 5 * X / 2 := by have := (abs_le.1 hr).2; linarith
    have hz0 : 0 ≤ z := by
      have : (0 : ℝ) ≤ z := by linarith
      exact_mod_cast this
    rw [MC.FdP_full ct m ρ hbct ms ω ε γ Rp z hz0 (fun ι => (hsINT.2.2 ω ι).1)
      (fun ι => (hsINT.2.2 ω ι).2) (hlab z hz1 hz2)]
  rw [hlaw, hinner]
  rfl

end H4P.HL.UR.DC.IntMC

#print axioms H4P.HL.UR.DC.IntMC.zRangeMC_holds
#print axioms H4P.HL.UR.DC.IntMC.sb_cube_eq
#print axioms H4P.HL.UR.DC.IntMC.MC.FdP_full
#print axioms H4P.HL.UR.DC.IntMC.hFinishMC_holds
