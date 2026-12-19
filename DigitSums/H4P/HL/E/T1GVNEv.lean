import DigitSums.H4P.HL.E.T1GVNForms
import DigitSums.H4P.HL.E.T1GVNEngine
import DigitSums.H4P.HL.E.T1DensSize
import DigitSums.H4P.HL.E.T1DensNode

/-!
# T1GVN (eventual forms): `lem:majorant-m4` for every fixed formal `z`-coordinate system

For a fixed formal system `Z_i ∈ ℤ[σ]` (degree `≤ d`, pairwise non-constant differences, at most
`L_max` forms) and a fixed assignment of the variables to the five ranges
`[1, M₀]`, `[1, M]`, `[-M, M]`, `[1 - M, M]`, `[M₀ + 1 - M, M₀ + M]`
(`M₀ = H_*'`, `M = ⌊A⁻¹ H_*'⌋`), `formsZ_ev` gives, for every `ε > 0`, for all large `X`
uniformly in the data: `|E_x E_v ∏_{i ∈ T} μ_{j_i}(x + W⁻¹(Z_i(realize v) - r^{j_i})) - 1| ≤ ε`
for every sub-family `T`. This is `R8c.majorantM4` (PROVED) through `formsZ_pt`.
-/

open Finset Filter MvPolynomial
open H4P.SpecHL H4P.HL2a H4P.HL H4P.HL.C3 H4P.HL.D.R15 H4P.HL.D.R8 H4P.HL.E.R9
open H4P.HL.E.R9f.CFZBox H4P.HL.E.T1Dens

namespace H4P.HL.E.T1GVN

/-! ## The five ranges -/

/-- Box codes: `0 : [1, M₀]`, `1 : [1, M]`, `2 : [-M, M]`, `3 : [1 - M, M]`, `4 : [M₀ + 1 - M, M₀ + M]`. -/
def tC (M0 M : ℕ) : Fin 5 → ℤ := ![0, 0, -(M : ℤ) - 1, -(M : ℤ), (M0 : ℤ) - M]

def MC (M0 M : ℕ) : Fin 5 → ℕ := ![M0, M, 2 * M + 1, 2 * M, 2 * M]

def rangeC (M0 M : ℕ) (c : Fin 5) : Finset ℤ := Icc (tC M0 M c + 1) (tC M0 M c + MC M0 M c)

theorem rangeC_0 (M0 M : ℕ) : rangeC M0 M 0 = Icc 1 (M0 : ℤ) := by simp [rangeC, tC, MC]
theorem rangeC_1 (M0 M : ℕ) : rangeC M0 M 1 = Icc 1 (M : ℤ) := by simp [rangeC, tC, MC]
theorem rangeC_2 (M0 M : ℕ) : rangeC M0 M 2 = Icc (-(M : ℤ)) M := by
  ext t; simp [rangeC, tC, MC]; omega
theorem rangeC_3 (M0 M : ℕ) : rangeC M0 M 3 = win1 M := by
  ext t; simp [rangeC, tC, MC, win1]; omega
theorem rangeC_4 (M0 M : ℕ) : rangeC M0 M 4 = win2 M0 M := by
  ext t; simp [rangeC, tC, MC, win2]; omega

theorem boxS_code {σ : Type*} [Fintype σ] [DecidableEq σ] (M0 M : ℕ) (cd : σ → Fin 5) :
    boxS (tC M0 M ∘ cd) (MC M0 M ∘ cd) = Fintype.piFinset fun a => rangeC M0 M (cd a) := rfl

theorem abs_le_of_mem_rangeC (M0 M : ℕ) (c : Fin 5) (t : ℤ) (ht : t ∈ rangeC M0 M c) :
    |t| ≤ (M0 : ℤ) + M := by
  simp only [rangeC, mem_Icc] at ht
  fin_cases c <;> simp [tC, MC] at ht <;> rw [abs_le] <;> constructor <;> omega

/-! ## Point data -/

/-- `N_TZ`, `W`, `M₀`, `M` at a point. -/
noncomputable def NtP (d : ℕ) (w : ℝ → ℕ) (X : ℝ) (H : ℕ) : ℕ := T1Core.ntz (Ns d (w X) H)
noncomputable def WP (w : ℝ → ℕ) (X : ℝ) : ℕ := primorial (w X)
noncomputable def M0P (w : ℝ → ℕ) (X : ℝ) (H : ℕ) : ℕ := 2 * Hp (w X) H
noncomputable def MP (κ : ℝ) (w : ℝ → ℕ) (X : ℝ) (H : ℕ) : ℕ := T1Core.Mbox κ (w X) H

instance NtP_neZero (d : ℕ) (w : ℝ → ℕ) (X : ℝ) (H : ℕ) : NeZero (NtP d w X H) :=
  T1Core.ntz_neZero _

/-- The majorant `μ^{(y)}_{u,j}` on `ℤ/N_TZℤ`. -/
noncomputable def muP' (χ : ℝ → ℝ) (κ : ℝ) (d : ℕ) (w : ℝ → ℕ) (X : ℝ) (H b r : ℕ) (y u : ℤ)
    (j : ℕ) : ZMod (NtP d w X H) → ℝ :=
  mT χ (w X) (Rpar κ (w X) H) (bJ b r j) y u (NtP d w X H)

/-- "For all large `X`, uniformly in the data, for all `y ∉ E_w`, `u`". -/
def EvP (d : ℕ) (η : ℝ) (w : ℝ → ℕ) (P : ℝ → ℕ → ℕ → ℕ → ℤ → ℤ → Prop) : Prop :=
  EvU d η w fun X H b r => ∀ y ∈ yWin (Xp (w X) X) \ H4P.HL.D.R15.Ew (w X) X,
    ∀ u ∈ uWin (Xp (w X) X) (Ns d (w X) H), P X H b r y u

theorem EvP.and {d : ℕ} {η : ℝ} {w : ℝ → ℕ} {P Q : ℝ → ℕ → ℕ → ℕ → ℤ → ℤ → Prop}
    (hP : EvP d η w P) (hQ : EvP d η w Q) : EvP d η w fun X H b r y u => P X H b r y u ∧ Q X H b r y u := by
  unfold EvP EvU at *
  filter_upwards [hP, hQ] with X h1 h2
  intro H b r hv y hy u hu
  exact ⟨h1 H b r hv y hy u hu, h2 H b r hv y hy u hu⟩

theorem EvP.mono {d : ℕ} {η : ℝ} {w : ℝ → ℕ} {P Q : ℝ → ℕ → ℕ → ℕ → ℤ → ℤ → Prop}
    (hP : EvP d η w P) (h : ∀ X H b r y u, P X H b r y u → Q X H b r y u) : EvP d η w Q := by
  unfold EvP EvU at *
  filter_upwards [hP] with X h1
  intro H b r hv y hy u hu
  exact h _ _ _ _ _ _ (h1 H b r hv y hy u hu)

theorem EvP.of_evU {d : ℕ} {η : ℝ} {w : ℝ → ℕ} {P : ℝ → ℕ → ℕ → ℕ → Prop}
    (hP : EvU d η w P) : EvP d η w fun X H b r _ _ => P X H b r := by
  unfold EvP EvU at *
  filter_upwards [hP] with X h1
  intro H b r hv _ _ _ _
  exact h1 H b r hv

/-! ## Deterministic facts at a point -/

theorem W_le_A {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) (w : ℕ) : (primorial w : ℝ) ≤ Apar κ w := by
  unfold Apar
  have hW1 : (1 : ℝ) ≤ primorial w := by exact_mod_cast _root_.primorial_pos w
  calc (primorial w : ℝ) = (primorial w : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
    _ ≤ (primorial w : ℝ) ^ (1 / κ) :=
        Real.rpow_le_rpow_of_exponent_le hW1 (by rw [le_div_iff₀ hκ]; linarith)

theorem Mbox_le (κ : ℝ) (w H : ℕ) (hA : 1 ≤ Apar κ w) : T1Core.Mbox κ w H ≤ 2 * Hp w H := by
  unfold T1Core.Mbox
  have hinv : (Apar κ w)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hA
  have : (Apar κ w)⁻¹ * (2 * (Hp w H : ℝ)) ≤ 2 * (Hp w H : ℝ) := by
    have h0 : (0 : ℝ) ≤ 2 * (Hp w H : ℝ) := by positivity
    nlinarith
  have := Nat.floor_le_floor this
  rwa [show ⌊2 * (Hp w H : ℝ)⌋₊ = 2 * Hp w H by exact_mod_cast Nat.floor_natCast (2 * Hp w H)] at this

/-! ## The eventual forms condition -/

set_option maxHeartbeats 2000000 in
/-- **The forms condition for a fixed formal system, eventually** (from `R8c.majorantM4`). -/
theorem formsZ_ev (χ : ℝ → ℝ) (hχ : ChiAdm χ) (d : ℕ) (hd : 2 ≤ d) (η : ℝ)
    (hη : 0 < η) (K : KappaData) (κ : ℝ) (hadm : K.Admissible κ) (w : ℝ → ℕ) (hW : T1Core.WOK w)
    {σ ι : Type*} [Fintype σ] [DecidableEq σ] [Fintype ι] [DecidableEq ι] (isZ : σ → Bool)
    (cd : σ → Fin 5) (Z : ι → MvPolynomial σ ℤ) (jj : ι → ℕ) (hj : ∀ i, jj i ≤ d)
    (hdeg : ∀ i, (Z i).totalDegree ≤ d)
    (hnc : ∀ i i', i ≠ i' → ∃ a b : σ → ℤ, eval a (Z i - Z i') ≠ eval b (Z i - Z i'))
    (hL : (Fintype.card ι : ℝ) ≤ K.Lmax) :
    ∀ ε : ℝ, 0 < ε → EvP d η w fun X H b r y u => ∀ T : Finset ι,
      |avg univ (fun x : ZMod (NtP d w X H) =>
        avg (Fintype.piFinset fun a => rangeC (M0P w X H) (MP κ w X H) (cd a)) (fun v =>
          ∏ i ∈ T, muP' χ κ d w X H b r y u (jj i)
            (x + rposZ (NtP d w X H) (WP w X) r isZ (Z i) (jj i) v))) - 1| ≤ ε := by
  intro ε hε
  have hκ := hadm.pos
  have hκ1 : κ ≤ 1 := hadm.le_Lmax.trans (inv_le_one_of_one_le₀ (by
    have := K.Lmax_pos; have : (3 : ℝ) ≤ K.Lmax := by exact_mod_cast K.Lmax_ge.2.2.2.2
    linarith))
  -- constants from the fixed system
  choose Kc Nc hKc hZc using fun i => sigP_coeff isZ (Z i)
  set Kmax : ℝ := ∑ i, Kc i
  set Nmax : ℕ := univ.sup Nc
  set L1 : ℝ := ∑ i, l1 (Z i)
  have hKmax : ∀ i, Kc i ≤ Kmax := fun i =>
    single_le_sum (f := Kc) (fun i _ => hKc i) (mem_univ i)
  have hL1 : ∀ i, l1 (Z i) ≤ L1 := fun i =>
    single_le_sum (f := fun i => l1 (Z i)) (fun i _ => l1_nonneg _) (mem_univ i)
  have hNmax : ∀ i, Nc i ≤ Nmax := fun i => le_sup (f := Nc) (mem_univ i)
  set c1 : ℕ := ⌈Kmax * 3 ^ Nmax⌉₊
  set c2 : ℕ := ⌈L1 * 3 ^ d⌉₊ + 2
  set Cc : ℝ := (Fintype.card σ : ℝ) + 1 + Nmax + c1 + 1 + c2
  have hCc0 : 0 ≤ Cc := by positivity
  have hM4 := R8c.majorantM4 (d := d) (by omega) hη hκ hadm.le_Lmax hCc0 hχ hW.1 hW.2.1
    hW.2.2 ε hε
  have hSz := sizeFacts_ev κ hκ hκ1 d (by omega) η hη w hW.1 hW.2.1
  unfold EvP EvU at *
  filter_upwards [hM4, hSz] with X hMX hSX
  intro H b r hv y hy u hu T
  obtain ⟨hA2, hN1, -, hHrM, hHr1, -⟩ := hSX H b r hv
  set N := Ns d (w X) H with hN
  set Nt := NtP d w X H with hNt
  set W := WP w X with hWdef
  set M0 := M0P w X H with hM0
  set M := MP κ w X H with hMdef
  set A := Apar κ (w X) with hA
  set Hr : ℝ := (2 * (Hp (w X) H : ℝ)) ^ (1 / 2 : ℝ) with hHr
  set AC : ℝ := A ^ Cc with hAC
  have hA1 : (1 : ℝ) ≤ A := by linarith
  have hNt8 : 8 * N < Nt ∧ Nt ≤ 16 * N := T1Core.eight_lt_ntz N hN1
  have hW1 : 1 ≤ W := _root_.primorial_pos _
  have hWA : (W : ℝ) ≤ A := W_le_A hκ hκ1 (w X)
  have hr : r ≤ W := by
    have := hv.2.2
    simp only [C3.R5BU.admPairsBU, mem_filter, mem_product, mem_Icc] at this
    exact this.1.1.2
  have hMM0 : M ≤ M0 := Mbox_le κ (w X) H hA1
  have hM1 : 1 ≤ M := by exact_mod_cast (hHr1.trans hHrM)
  have hM0pos : 1 ≤ M0 := hM1.trans hMM0
  -- `N = W^{d-1} M₀^d`
  have hNform : (N : ℝ) = (W : ℝ) ^ (d - 1) * (M0 : ℝ) ^ d := by
    rw [hN]; unfold Ns; simp only [hWdef, hM0, WP, M0P]; push_cast; ring
  have hWN : W ≤ N := by
    have h1 : W ≤ W ^ (d - 1) := Nat.le_self_pow (by omega) W
    have h2 : 1 ≤ M0 ^ d := Nat.one_le_pow _ _ hM0pos
    have : N = W ^ (d - 1) * M0 ^ d := rfl
    rw [this]; nlinarith
  have hWNt : W < Nt := by have := hNt8.1; omega
  have hWu : (W : ZMod Nt) * (W : ZMod Nt)⁻¹ = 1 := by
    haveI : Fact Nt.Prime := ⟨T1Core.ntz_prime N⟩
    apply mul_inv_cancel₀
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hdvd
    have := Nat.le_of_dvd (by omega) hdvd
    omega
  have hMPt : MPt d (K.Lmax : ℝ) Cc χ (w X) (Rpar κ (w X) H) b r y u Nt Hr AC ε :=
    hMX H b r hv y hy u hu Nt (T1Core.ntz_prime N) (by omega) (by omega)
  -- the coefficient bound
  have hcoefAC : ∀ i s, |((sigP isZ W r (Z i)).coeff s : ℝ)| ≤ AC := by
    intro i s
    refine ((hZc i W r).2 s).trans ?_
    have hB : (W : ℝ) + r + 1 ≤ 3 * A := by
      have : (r : ℝ) ≤ W := by exact_mod_cast hr
      have : (1 : ℝ) ≤ W := by exact_mod_cast hW1
      linarith
    have hB1 : (1 : ℝ) ≤ (W : ℝ) + r + 1 := by
      have : (0 : ℝ) ≤ W := by positivity
      have : (0 : ℝ) ≤ r := by positivity
      linarith
    have hKmax0 : 0 ≤ Kmax := sum_nonneg fun i _ => hKc i
    calc Kc i * ((W : ℝ) + r + 1) ^ Nc i ≤ Kmax * ((W : ℝ) + r + 1) ^ Nmax :=
          mul_le_mul (hKmax i) (pow_le_pow_right₀ hB1 (hNmax i)) (by positivity) hKmax0
      _ ≤ Kmax * (3 * A) ^ Nmax :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hB _) hKmax0
      _ = (Kmax * 3 ^ Nmax) * A ^ Nmax := by rw [mul_pow]; ring
      _ ≤ (c1 : ℝ) * A ^ (Nmax : ℝ) := by
          rw [Real.rpow_natCast]
          exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity)
      _ ≤ AC := const_mul_le_rpow hA2 c1 (by
          have : (0 : ℝ) ≤ (Fintype.card σ : ℝ) := by positivity
          have : (0 : ℝ) ≤ c2 := by positivity
          rw [show Cc = (Fintype.card σ : ℝ) + 1 + Nmax + c1 + 1 + c2 from rfl]; linarith)
  have hAC2 : 2 ≤ AC := by
    have := const_mul_le_rpow hA2 2 (Cbox := 0) (Cc := Cc) (by
      have : (0 : ℝ) ≤ (Fintype.card σ : ℝ) := by positivity
      have : (0 : ℝ) ≤ c1 := by positivity
      have : (2 : ℝ) ≤ c2 := by simp only [c2]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) ⌈L1 * 3 ^ d⌉₊]
      rw [show Cc = (Fintype.card σ : ℝ) + 1 + Nmax + c1 + 1 + c2 from rfl]; push_cast; linarith)
    simpa using this
  -- the range bound
  have hrange : ∀ i, ∀ mv : σ → ℤ, (mv ∈ boxS (tC M0 M ∘ cd) (MC M0 M ∘ cd) ∨ mv = 0) →
      |((eval (realize isZ W r mv) (Z i) : ℤ) : ℝ)| ≤ AC * Nt / 4 := by
    intro i mv hmv
    have hB : ∀ a, |((realize isZ W r mv a : ℤ) : ℝ)| ≤ (W : ℝ) * (3 * M0) := by
      intro a
      have hva : |mv a| ≤ (M0 : ℤ) + M := by
        rcases hmv with hmv | rfl
        · rw [boxS_code, Fintype.mem_piFinset] at hmv
          exact abs_le_of_mem_rangeC M0 M (cd a) _ (hmv a)
        · simp only [Pi.zero_apply, abs_zero]; positivity
      have hva' : |(mv a : ℝ)| ≤ (M0 : ℝ) + M := by exact_mod_cast hva
      have hMM0' : (M : ℝ) ≤ M0 := by exact_mod_cast hMM0
      have hr' : (r : ℝ) ≤ W := by exact_mod_cast hr
      have hM0' : (1 : ℝ) ≤ M0 := by exact_mod_cast hM0pos
      have hW0 : (0 : ℝ) ≤ W := by positivity
      unfold realize
      split_ifs
      · push_cast
        refine (abs_add_le _ _).trans ?_
        rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ r), abs_mul, abs_of_nonneg hW0]
        nlinarith
      · push_cast
        rw [abs_mul, abs_of_nonneg hW0]
        nlinarith
    have hB1 : (1 : ℝ) ≤ (W : ℝ) * (3 * M0) := by
      have : (1 : ℝ) ≤ W := by exact_mod_cast hW1
      have : (1 : ℝ) ≤ M0 := by exact_mod_cast hM0pos
      nlinarith
    have hev := abs_eval_le_l1 (Z i) (realize isZ W r mv) _ hB1 hB
    have hdeg' : ((W : ℝ) * (3 * M0)) ^ (Z i).totalDegree ≤ ((W : ℝ) * (3 * M0)) ^ d :=
      pow_le_pow_right₀ hB1 (hdeg i)
    have hNtr : (8 : ℝ) * N < Nt := by exact_mod_cast hNt8.1
    have hpow : ((W : ℝ) * (3 * M0)) ^ d = 3 ^ d * W * N := by
      rw [hNform, mul_pow, mul_pow]
      have : (W : ℝ) ^ d = W * W ^ (d - 1) := by
        rw [← pow_succ']; congr 1; omega
      rw [this]; ring
    have hc2 : L1 * 3 ^ d ≤ (c2 : ℝ) := by
      have := Nat.le_ceil (L1 * 3 ^ d); simp only [c2]; push_cast; linarith
    have hcA : (c2 : ℝ) * A ^ (1 : ℝ) ≤ AC := const_mul_le_rpow hA2 c2 (by
      have : (0 : ℝ) ≤ (Fintype.card σ : ℝ) := by positivity
      have : (0 : ℝ) ≤ c1 := by positivity
      rw [show Cc = (Fintype.card σ : ℝ) + 1 + Nmax + c1 + 1 + c2 from rfl]; push_cast; linarith)
    rw [Real.rpow_one] at hcA
    have hN0 : (0 : ℝ) ≤ N := by positivity
    calc |((eval (realize isZ W r mv) (Z i) : ℤ) : ℝ)|
        ≤ l1 (Z i) * ((W : ℝ) * (3 * M0)) ^ (Z i).totalDegree := hev
      _ ≤ L1 * (3 ^ d * W * N) := by
          rw [← hpow]; exact mul_le_mul (hL1 i) hdeg' (by positivity) (by
            exact (l1_nonneg _).trans (hL1 i))
      _ = (L1 * 3 ^ d) * W * N := by ring
      _ ≤ (c2 : ℝ) * A * N := by gcongr
      _ ≤ AC * N := by gcongr
      _ ≤ AC * Nt / 4 := by
          have hAC0 : 0 ≤ AC := by linarith
          have : (N : ℝ) ≤ Nt / 4 := by linarith
          nlinarith
  have hHrM' : Hr ≤ (M : ℝ) := hHrM
  have hM0N : M0 ≤ N := by
    have h2 : M0 ≤ M0 ^ d := Nat.le_self_pow (by omega) M0
    have h3 : 1 ≤ W ^ (d - 1) := Nat.one_le_pow _ _ hW1
    have : N = W ^ (d - 1) * M0 ^ d := rfl
    rw [this]; nlinarith
  have hNNt : N < Nt := by have := hNt8.1; omega
  have hHrM0 : Hr ≤ M0 := hHrM'.trans (by exact_mod_cast hMM0)
  have hHrNt : Hr ≤ Nt := hHrM0.trans (by exact_mod_cast (show M0 ≤ Nt by omega))
  have hside : ∀ c : Fin 5, Hr ≤ ((MC M0 M c : ℕ) : ℝ) ∧ MC M0 M c ≤ Nt := by
    have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM1
    intro c
    fin_cases c
    · exact ⟨by simpa [MC] using hHrM0, by simp [MC]; omega⟩
    · exact ⟨by simpa [MC] using hHrM', by simp [MC]; omega⟩
    · refine ⟨?_, by simp [MC]; omega⟩
      simp only [MC]; simp; push_cast; linarith
    · refine ⟨?_, by simp [MC]; omega⟩
      simp only [MC]; simp; push_cast; linarith
    · refine ⟨?_, by simp [MC]; omega⟩
      simp only [MC]; simp; push_cast; linarith
  have hMb : ∀ a, Hr ≤ (MC M0 M ∘ cd) a ∧ (MC M0 M ∘ cd) a ≤ Nt := fun a => hside (cd a)
  have hMb1 : ∀ a, 1 ≤ (MC M0 M ∘ cd) a := by
    intro a
    simp only [Function.comp_apply]
    generalize cd a = c
    fin_cases c <;> simp [MC] <;> omega
  have key := formsZ_pt hMPt hε.le hAC2 W hW1 hWu isZ Z jj hj (tC M0 M ∘ cd) (MC M0 M ∘ cd) univ
    (by
      have : (Fintype.card σ : ℝ) + 1 ≤ Cc := by
        have : (0 : ℝ) ≤ c1 := by positivity
        have : (0 : ℝ) ≤ c2 := by positivity
        rw [show Cc = (Fintype.card σ : ℝ) + 1 + Nmax + c1 + 1 + c2 from rfl]
        have : (0 : ℝ) ≤ Nmax := by positivity
        linarith
      exact this)
    (by simpa using hL) hMb hMb1 hHrNt (fun i _ => hdeg i) (fun i _ s => hcoefAC i s)
    (fun i _ i' _ h => hnc i i' h) (fun i _ mv hmv => hrange i mv hmv) T (subset_univ T)
  rw [← boxS_code]
  exact key

end H4P.HL.E.T1GVN

#print axioms H4P.HL.E.T1GVN.formsZ_ev
