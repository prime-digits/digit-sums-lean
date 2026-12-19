import DigitSums.H4P.HL.E.MajFullSieve
import DigitSums.H4P.HL.E.R8c_Sieve4

/-!
# `lem:majorant-m4` (v7.6): the sieve reduction for general polynomial forms (II)

The statement `SieveReductionAllG` is seat r8's `R8b.SieveReductionAll` (R8.4) for an arbitrary
system of integer polynomial forms `G_i(x, m)` of total degree `≤ d` with
`|G_i(x, m) − x| ≤ A^C N_TZ` on `I × (t + ∏[M_a])` (`SysOKG`); `sieveReductionAllG_of` is seat
r8c's proof (`R8c.sieveReductionAll_of`) with `nuAvg_decomp` replaced by its general-forms copy
`nuAvg_decompG`. No Input; hypotheses `κ ≤ (32 L_max)⁻¹`, `w → ∞`, `W ≤ log X`.
-/

open Finset Filter Real
open H4P.SpecHL H4P.HL2a H4P.HL H4P.HL.C3 H4P.HL.D.R15 H4P.HL.D.R8 H4P.HL.E.R8 H4P.HL.E.R8c

namespace H4P.HL.E.MajFull

/-- The data of `lem:majorant-m4` for a general system `G` of `L` forms in `(x, m) ∈ ℤ^{1+m}`. -/
structure SysOKG (d : ℕ) (Lmax Cc κ : ℝ) (w : ℕ) (X : ℝ) (H : ℕ) (u : ℤ) (Ntz : ℕ) {L m : ℕ}
    (jj : Fin L → ℕ) (t : Fin m → ℤ) (M : Fin m → ℕ) (I : Finset ℤ)
    (G : Fin L → MvPolynomial (Fin (m + 1)) ℤ) : Prop where
  hu : u ∈ uWin (Xp w X) (Ns d w H)
  hN : Ntz.Prime
  hN8 : 8 * Ns d w H ≤ Ntz
  hN16 : Ntz ≤ 16 * Ns d w H
  hL1 : 1 ≤ L
  hL : (L : ℝ) ≤ Lmax
  hm1 : 1 ≤ m
  hm : (m : ℝ) ≤ Cc
  hjj : ∀ i, jj i ≤ d
  hM : ∀ a, (2 * (Hp w H : ℝ)) ^ (1 / 2 : ℝ) ≤ M a ∧ M a ≤ Ntz
  hI : ∃ a₁ a₂ : ℤ, I = Icc a₁ a₂
  hIsub : I ⊆ Icc 1 (Ntz : ℤ)
  hIcard : (2 * (Hp w H : ℝ)) ^ (1 / 2 : ℝ) ≤ (#I : ℝ)
  deg : ∀ i, (G i).totalDegree ≤ d
  range : ∀ i, ∀ x ∈ I, ∀ mv ∈ boxM t M,
    |((GzG G i (Fin.cons x mv) - x : ℤ) : ℝ)| ≤ Apar κ w ^ Cc * Ntz

/-- **R8.4 for general forms** (the statement of `R8b.SieveReductionAll` with `SysOKG`). -/
def SieveReductionAllG (d : ℕ) (η Lmax Cc κ : ℝ) (χ : ℝ → ℝ) (w : ℝ → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → EvU d η w fun X H b r =>
    ∀ y ∈ yWin (Xp (w X) X),
    ∀ (u : ℤ) (Ntz L m : ℕ) (jj : Fin L → ℕ) (t : Fin m → ℤ) (M : Fin m → ℕ) (I : Finset ℤ)
      (G : Fin L → MvPolynomial (Fin (m + 1)) ℤ),
      SysOKG d Lmax Cc κ (w X) X H u Ntz jj t M I G →
      ∀ S : Finset (Fin L × Bool),
        (∀ hi : ℝ, 0 ≤ hi →
          (∀ c : Fin L → ℤ,
            GYSum χ (Rpar κ (w X) H) (w X) (omegaSysG (w X) b r y u Ntz G jj c S) ≤ hi) →
          nuAvgG χ (w X) (Rpar κ (w X) H) b r y u Ntz I t M G jj S ≤ hi + ε) ∧
        (∀ lo : ℝ, 0 ≤ lo →
          (∀ c : Fin L → ℤ,
            lo ≤ GYSum χ (Rpar κ (w X) H) (w X) (omegaSysG (w X) b r y u Ntz G jj c S)) →
          (1 - ε) * lo - ε ≤ nuAvgG χ (w X) (Rpar κ (w X) H) b r y u Ntz I t M G jj S)

/-- **R8.4 (`SieveReductionAll`), PROVED** (no Input) under the paper's `κ ≤ (32 L_max)⁻¹`
(l.296), with `w → ∞` and `W ≤ log X`. -/
theorem sieveReductionAllG_of {d : ℕ} (hd : 1 ≤ d) {η Lmax Cc κ : ℝ} (hη : 0 < η) (hκ : 0 < κ)
    (hκL : κ ≤ (32 * Lmax)⁻¹) (hCc : 0 ≤ Cc) {χ : ℝ → ℝ} (hχ : ChiAdm χ) {w : ℝ → ℕ}
    (hw : Tendsto w atTop atTop)
    (hWlog : ∀ᶠ X : ℝ in atTop, (primorial (w X) : ℝ) ≤ Real.log X) :
    SieveReductionAllG d η Lmax Cc κ χ w := by
  obtain ⟨Cχ, hC1, hCχ⟩ := chi_bound hχ
  intro ε hε
  set L0 : ℕ := ⌈Lmax⌉₊ with hL0def
  set E : ℝ := (2 * L0 : ℝ) + Cc / κ * L0 with hEdef
  set C0 : ℝ := 2 * 3 ^ (2 * L0) * Cχ ^ (4 * L0) * 5 ^ L0 * (Cc + 1) * (1 + 2 * L0 * (d + 1))
    with hC0def
  have hC0pos : 0 < C0 := by positivity
  filter_upwards [hw.eventually_ge_atTop 2, hWlog, ev_logs η hη 0,
    ev_logs (η / 2) (by positivity) 0, ev_logs (η / 8) (by positivity) E,
    tendsto_log_atTop.eventually_ge_atTop (C0 / ε)] with X hw2 hWX hl1 hl2 hl3 hlogC
  intro H b r hv y _ u Ntz L m jj t M I G hsys S
  obtain ⟨hlog, hsq2, h3⟩ := hl1
  obtain ⟨-, -, h3'⟩ := hl2
  obtain ⟨-, -, h8'⟩ := hl3
  obtain ⟨hH1, hH2, hadm⟩ := hv
  obtain ⟨hX0, -, -, hHp3, -, -, -⟩ :=
    inst_facts d hd X η 0 le_rfl (w X) H hlog hsq2 h3 hWX hH1 hH2
  have hlogX : Real.log X ≤ X ^ (η / 2) := R8b.log_le_of_ev hlog h3'
  have h2Hp := R8b.twoHp_ge hX0 hWX hlogX hH1 (by omega)
  set T : ℝ := 2 * (Hp (w X) H : ℝ) with hTdef
  have hT1 : 1 ≤ T := by
    have : (3 : ℝ) ≤ Hp (w X) H := by exact_mod_cast hHp3
    linarith
  have hT0 : 0 < T := lt_of_lt_of_le one_pos hT1
  set R := Rpar κ (w X) H with hRdef
  have hR : R = T ^ κ := rfl
  have hR1 : 1 < R := by
    rw [hR]; exact Real.one_lt_rpow (by have : (3 : ℝ) ≤ Hp (w X) H := by exact_mod_cast hHp3
                                        linarith) hκ
  have hW1 : 1 < primorial (w X) := lt_of_lt_of_le (by omega : 1 < 2) (hw2.trans le_primorial_self)
  have hWpos : (0 : ℝ) < primorial (w X) := by exact_mod_cast (by omega : 0 < primorial (w X))
  -- parameters of the system
  have hLmax : (1 : ℝ) ≤ Lmax := le_trans (by exact_mod_cast hsys.hL1) hsys.hL
  have hκ1 : κ ≤ 1 := hκL.trans (inv_le_one_of_one_le₀ (by linarith))
  have hκLm : κ * (32 * Lmax) ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right hκL (by linarith : (0 : ℝ) ≤ 32 * Lmax)
    rwa [inv_mul_cancel₀ (by linarith)] at h
  have h8 : 8 * κ * L ≤ 1 / 4 := by
    have := hsys.hL
    nlinarith
  have hρ : #S ≤ 2 * L := by
    have := Finset.card_le_univ S
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at this
    omega
  have hLL0 : L ≤ L0 := by
    have : (L : ℝ) ≤ L0 := hsys.hL.trans (Nat.le_ceil Lmax)
    exact_mod_cast this
  have hX1 : 1 ≤ X := by
    have := Real.log_le_sub_one_of_pos hX0
    linarith
  have hlogT : Real.log T ≤ 2 * Real.log X := by
    have hHp : (Hp (w X) H : ℝ) ≤ H := by
      unfold Hp
      refine (Nat.floor_le (by positivity)).trans ?_
      exact div_le_self (Nat.cast_nonneg _) (by exact_mod_cast HL2a.primorial_pos (w X))
    have hHX : (H : ℝ) ≤ X := by
      refine hH2.trans ?_
      calc X ^ (1 / (d : ℝ)) ≤ X ^ (1 : ℝ) := by
            refine Real.rpow_le_rpow_of_exponent_le hX1 ?_
            rw [div_le_one (by exact_mod_cast hd)]
            exact_mod_cast hd
        _ = X := Real.rpow_one X
    have hT2X : T ≤ 2 * X := by rw [hTdef]; linarith
    calc Real.log T ≤ Real.log (2 * X) := Real.log_le_log hT0 hT2X
      _ = Real.log 2 + Real.log X := Real.log_mul (by norm_num) hX0.ne'
      _ ≤ 2 * Real.log X := by
        have := Real.log_two_lt_d9
        linarith
  -- the wrap range `K`
  set AC := Apar κ (w X) ^ Cc with hACdef
  have hAC : AC = (primorial (w X) : ℝ) ^ (Cc / κ) := by
    rw [hACdef, Apar, ← Real.rpow_mul hWpos.le]
    congr 1; ring
  have hAC1 : 1 ≤ AC := by
    rw [hAC]
    exact Real.one_le_rpow (by exact_mod_cast hW1.le) (by positivity)
  set K : ℕ := ⌈AC⌉₊ with hKdef
  have hK : ((2 * K + 1 : ℕ) : ℝ) ≤ 5 * Real.log X ^ (Cc / κ) := by
    have hKlt : (K : ℝ) < AC + 1 := Nat.ceil_lt_add_one (by linarith)
    have hACl : AC ≤ Real.log X ^ (Cc / κ) := by
      rw [hAC]; exact Real.rpow_le_rpow hWpos.le hWX (by positivity)
    push_cast
    linarith
  have hNc0 : 0 ≤ (Nat.totient (primorial (w X)) : ℝ) / primorial (w X) * Real.log R := by
    have : 0 ≤ Real.log R := Real.log_nonneg hR1.le
    positivity
  have hNc : (Nat.totient (primorial (w X)) : ℝ) / primorial (w X) * Real.log R ≤
      Real.log R := by
    have h1 : (Nat.totient (primorial (w X)) : ℝ) / primorial (w X) ≤ 1 := by
      rw [div_le_one hWpos]; exact_mod_cast Nat.totient_le _
    have : 0 ≤ Real.log R := Real.log_nonneg hR1.le
    nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.totient (primorial (w X)))]
  -- the system
  obtain ⟨a₁, a₂, hIeq⟩ := hsys.hI
  subst hIeq
  have hms : 0 < T ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hT0 _
  have hms1 : 1 ≤ T ^ (1 / 2 : ℝ) := Real.one_le_rpow hT1 (by norm_num)
  have hmsI : T ^ (1 / 2 : ℝ) ≤ #(Icc a₁ a₂) := hsys.hIcard
  have h12 : a₁ ≤ a₂ := by
    have : 0 < #(Icc a₁ a₂) := by
      have : (0 : ℝ) < #(Icc a₁ a₂) := lt_of_lt_of_le hms hmsI
      exact_mod_cast this
    exact Finset.nonempty_Icc.mp (card_pos.mp this)
  have hmsM : ∀ j, T ^ (1 / 2 : ℝ) ≤ M j := fun j => (hsys.hM j).1
  have hM1 : ∀ j, 1 ≤ M j := fun j => by
    have : (1 : ℝ) ≤ M j := hms1.trans (hmsM j)
    exact_mod_cast this
  have hNpos : 0 < Ntz := hsys.hN.pos
  have hPK : ∀ i, ∀ x ∈ Icc a₁ a₂, ∀ mv ∈ boxM t M,
      |GzG G i (Fin.cons x mv) - x| ≤ K * Ntz := by
    intro i x hx mv hmv
    have h1 := hsys.range i x hx mv hmv
    have h2 : AC * Ntz ≤ K * Ntz :=
      mul_le_mul_of_nonneg_right (Nat.le_ceil AC) (Nat.cast_nonneg _)
    have h3 : |((GzG G i (Fin.cons x mv) - x : ℤ) : ℝ)| ≤ (K : ℝ) * Ntz := h1.trans h2
    exact_mod_cast h3
  have hb : ∀ i, Nat.Coprime (bJ b r (jj i)) (primorial (w X)) :=
    fun i => bJ_coprime hadm (hsys.hjj i)
  obtain ⟨wt, hwt0, hwt1, hbound⟩ := nuAvg_decompG (w X) b r y u Ntz G jj χ hχ.supp hCχ hR1 hW1
    hb hNpos hsys.deg a₁ a₂ h12 hsys.hIsub t M hM1 hms hmsI hmsM K hPK S
  have heb := ebound_le (d := d) hT1 hκ hκ1 h8 hρ hLL0 hsys.hm hC1 hlog hlogT hCc hK hR hNc0 hNc
  -- the error is at most `ε`
  have hsmall : C0 * Real.log X ^ E / T ^ (1 / 4 : ℝ) ≤ ε := by
    have hT14 : X ^ (η / 8) ≤ T ^ (1 / 4 : ℝ) := by
      calc X ^ (η / 8) = (X ^ (η / 2)) ^ (1 / 4 : ℝ) := by
            rw [← Real.rpow_mul hX0.le]; congr 1; ring
        _ ≤ T ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) h2Hp (by norm_num)
    have hpos : 0 < T ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hT0 _
    rw [div_le_iff₀ hpos]
    have hl0 : 0 < Real.log X := by linarith
    have hC0l : C0 ≤ ε * Real.log X := by
      rw [div_le_iff₀ hε] at hlogC; linarith
    have hpowE : 0 ≤ Real.log X ^ E := Real.rpow_nonneg hl0.le _
    calc C0 * Real.log X ^ E ≤ ε * Real.log X * Real.log X ^ E :=
          mul_le_mul_of_nonneg_right hC0l hpowE
      _ = ε * Real.log X ^ (E + 1) := by
          rw [Real.rpow_add_one hl0.ne']; ring
      _ ≤ ε * X ^ (η / 8) := by
          refine mul_le_mul_of_nonneg_left ?_ hε.le
          have : 0 ≤ Real.log X ^ (E + 1) := Real.rpow_nonneg hl0.le _
          linarith
      _ ≤ ε * T ^ (1 / 4 : ℝ) := mul_le_mul_of_nonneg_left hT14 hε.le
  have herr := (hbound.trans heb).trans hsmall
  rw [abs_le] at herr
  constructor
  · intro hi _ hGY
    have : ∑ c ∈ Cset L K, wt c * GYSum χ R (w X) (omegaSysG (w X) b r y u Ntz G jj c S) ≤ hi := by
      calc ∑ c ∈ Cset L K, wt c * GYSum χ R (w X) (omegaSysG (w X) b r y u Ntz G jj c S)
          ≤ ∑ c ∈ Cset L K, wt c * hi :=
            sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (hGY c) (hwt0 c)
        _ = hi := by rw [← sum_mul, hwt1, one_mul]
    linarith
  · intro lo hlo hGY
    have : lo ≤ ∑ c ∈ Cset L K, wt c * GYSum χ R (w X) (omegaSysG (w X) b r y u Ntz G jj c S) := by
      calc lo = ∑ c ∈ Cset L K, wt c * lo := by rw [← sum_mul, hwt1, one_mul]
        _ ≤ _ := sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (hGY c) (hwt0 c)
    have := mul_nonneg hε.le hlo
    linarith [herr.1]

end H4P.HL.E.MajFull
