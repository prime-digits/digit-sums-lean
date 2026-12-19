import DigitSums.H4P.HL.E.T1GVNInit

/-!
# T1GVN (Peluse's operator): GVN for `pelG` from a terminal derivation of `S0 d k`

`pelG_sysBound` : if `S0 d k ⟶* T` (references of degree `≤ d`) and the active nodes of `T` are
exactly those in the class of `β`, then, uniformly in the data of l.531,
`|Λ^{N_*,H_*'}_{P_k,…,P_d}(g)| ≤ K Q_term(T, β; g)^c + ε` for all `g` with `|g_i| ≤ C(μ_i + 1)`
supported on `[N_*]`. The passage `ℤ → ℤ/N_tℤ` is exact (`pelOp_eq_lam`): `P_i(m) ≤ 4 N_*` for
`m ≤ 2H'` once `2H' ≥ d`, and `N_t > 8 N_*`.
-/

open Finset Filter MvPolynomial
open H4P.SpecHL H4P.HL2a H4P.HL H4P.HL.C3 H4P.HL.D.R15 H4P.HL.D.R8 H4P.HL.E.R9
open H4P.HL.E.R9f.CFZBox H4P.HL.E.T1Dens

namespace H4P.HL.E.T1GVN

/-- `(1 + 1/M)^d ≤ 3` for `d ≤ M`. -/
theorem one_add_inv_pow_le (M d : ℕ) (hM : 1 ≤ M) (hdM : d ≤ M) :
    ((M : ℝ) + 1) ^ d ≤ 3 * (M : ℝ) ^ d := by
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have e : ((M : ℝ) + 1) ^ d = (M : ℝ) ^ d * (1 + 1 / M) ^ d := by
    rw [← mul_pow]; congr 1; field_simp
  rw [e]
  have h1 : (1 + 1 / (M : ℝ)) ^ d ≤ Real.exp (d / M) := by
    calc (1 + 1 / (M : ℝ)) ^ d ≤ (Real.exp (1 / M)) ^ d := by
          refine pow_le_pow_left₀ (by positivity) ?_ d
          have := Real.add_one_le_exp (1 / (M : ℝ)); linarith
      _ = Real.exp (d / M) := by rw [← Real.exp_natCast_mul]; congr 1; ring
  have h2 : Real.exp (d / M) ≤ Real.exp 1 := by
    apply Real.exp_le_exp.mpr
    rw [div_le_one hM0]; exact_mod_cast hdM
  have h3 : Real.exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith
  have hMd : (0 : ℝ) ≤ (M : ℝ) ^ d := by positivity
  nlinarith

/-- `P_i(m) ≤ 4 W^{d-1} M₀^d` for `1 ≤ i ≤ d`, `m ≤ M₀`, `r ≤ W`, `d ≤ M₀`. -/
theorem Ppoly_le_four (W r i m d M0 : ℕ) (hW : 1 ≤ W) (hr : r ≤ W) (hi : i ≤ d) (hi1 : 1 ≤ i)
    (hm : m ≤ M0) (hM0 : 1 ≤ M0) (hdM : d ≤ M0) :
    Ppoly W r i m ≤ 4 * ((W ^ (d - 1) * M0 ^ d : ℕ) : ℤ) := by
  have key := W_mul_Ppoly W r i m
  have hWz : (1 : ℤ) ≤ W := by exact_mod_cast hW
  have hrz : (r : ℤ) ≤ W := by exact_mod_cast hr
  have h1 : ((W : ℤ) * m + r) ^ i ≤ ((W : ℤ) * (m + 1)) ^ i :=
    pow_le_pow_left₀ (by positivity) (by nlinarith) i
  have h2 : (0 : ℤ) ≤ (r : ℤ) ^ i := by positivity
  -- `W P ≤ W · W^{i-1} (m+1)^i`
  have h3 : (W : ℤ) * Ppoly W r i m ≤ (W : ℤ) * ((W : ℤ) ^ (i - 1) * ((m : ℤ) + 1) ^ i) := by
    rw [key]
    have : ((W : ℤ) * (m + 1)) ^ i = (W : ℤ) * ((W : ℤ) ^ (i - 1) * ((m : ℤ) + 1) ^ i) := by
      rw [mul_pow, ← mul_assoc, ← pow_succ']; congr 2; omega
    linarith
  have h4 : Ppoly W r i m ≤ (W : ℤ) ^ (i - 1) * ((m : ℤ) + 1) ^ i :=
    le_of_mul_le_mul_left h3 (by omega)
  have h5 : (W : ℤ) ^ (i - 1) ≤ (W : ℤ) ^ (d - 1) := pow_le_pow_right₀ hWz (by omega)
  have h6 : ((m : ℤ) + 1) ^ i ≤ ((M0 : ℤ) + 1) ^ d := by
    calc ((m : ℤ) + 1) ^ i ≤ ((M0 : ℤ) + 1) ^ i :=
          pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hm 1) i
      _ ≤ ((M0 : ℤ) + 1) ^ d := pow_le_pow_right₀ (by omega) hi
  have h7 : ((M0 : ℤ) + 1) ^ d ≤ 3 * (M0 : ℤ) ^ d := by
    have := one_add_inv_pow_le M0 d hM0 hdM
    exact_mod_cast this
  have hW0 : (0 : ℤ) ≤ (W : ℤ) ^ (d - 1) := by positivity
  have hM00 : (0 : ℤ) ≤ ((M0 : ℤ) + 1) ^ d := by positivity
  push_cast
  calc Ppoly W r i m ≤ (W : ℤ) ^ (i - 1) * ((m : ℤ) + 1) ^ i := h4
    _ ≤ (W : ℤ) ^ (d - 1) * ((M0 : ℤ) + 1) ^ d :=
        mul_le_mul h5 h6 (by positivity) hW0
    _ ≤ (W : ℤ) ^ (d - 1) * (3 * (M0 : ℤ) ^ d) := mul_le_mul_of_nonneg_left h7 hW0
    _ ≤ 4 * ((W : ℤ) ^ (d - 1) * (M0 : ℤ) ^ d) := by
        have : (0 : ℤ) ≤ (W : ℤ) ^ (d - 1) * (M0 : ℤ) ^ d := by positivity
        nlinarith

/-- The functions on `ℤ/N_tℤ`: `g_i` at the slots of `J_k`, `0` elsewhere. -/
noncomputable def gT (d k Nt : ℕ) (g : ℕ → ℤ → ℝ) : ℕ → ZMod Nt → ℝ :=
  fun i z => if i ∈ Jk d k then g i ((z.val : ℕ) : ℤ) else 0

theorem lam_S0_gT (d k W r M0 M Nt : ℕ) [NeZero Nt] (hWu : (W : ZMod Nt) * (W : ZMod Nt)⁻¹ = 1)
    (g : ℕ → ℤ → ℝ) (G : ℕ → ZMod Nt → ℝ) :
    lam Nt W r M0 M (gT d k Nt g) G (S0 d k) =
      lam Nt W r M0 M (fun i z => g i ((z.val : ℕ) : ℤ)) G (S0 d k) := by
  rw [lam_S0 d k W r M0 M hWu, lam_S0 d k W r M0 M hWu]
  refine avg_congr' fun x _ => avg_congr' fun m _ => ?_
  have h0 : (0 : ℕ) ∈ Jk d k := by simp [Jk]
  simp only [gT, h0, ite_true]
  congr 1
  refine prod_congr rfl fun i hi => ?_
  have : i ∈ Jk d k := by simp only [Jk, mem_insert]; exact Or.inr hi
  simp only [this, ite_true]

theorem valid_r (d : ℕ) (η : ℝ) (w : ℝ → ℕ) :
    EvU d η w fun X _ _ r => 1 ≤ r ∧ r ≤ primorial (w X) := by
  refine Eventually.of_forall fun X H b r hv => ?_
  have := hv.2.2
  simp only [C3.R5BU.admPairsBU, mem_filter, mem_product, mem_Icc] at this
  exact ⟨this.1.1.1, this.1.1.2⟩

/-- `|Λ| ≤ E_{h,x} H_h(x) E_m K_{m,h}(x)` (any reference `ρ`). -/
theorem lam_abs_le_mix {N : ℕ} [NeZero N] (W r M0 M : ℕ) (f G : ℕ → ZMod N → ℝ)
    (hfG : ∀ i x, |f i x| ≤ G i x) (hG0 : ∀ i x, 0 ≤ G i x) (S : Sys) (ρ : Pol S.s) :
    |lam N W r M0 M f G S| ≤ avg (fbox S.kind M) (fun h => avg univ (fun x =>
      hw0 W r G S ρ h x * avg (Icc (1 : ℤ) M0) (fun m => kw1 W r G S ρ m h x))) := by
  have hnf : ∀ {s : ℕ} (n : Node s) (y : ZMod N), |nfun f G n y| ≤ G n.slot y := by
    intro s n y; unfold nfun; split_ifs
    · exact hfG _ _
    · rw [abs_of_nonneg (hG0 _ _)]
  rw [lam_eq_lamAvg W r M0 M f G S ρ]
  unfold lamAvg
  refine (R9f.CFZBox.abs_avg_le _ _).trans (avg_le_avg fun h _ => ?_)
  refine (R9f.CFZBox.abs_avg_le _ _).trans (avg_le_avg fun x _ => ?_)
  rw [← avg_const_mul]
  refine (R9f.CFZBox.abs_avg_le _ _).trans (avg_le_avg fun m _ => ?_)
  rw [abs_mul]
  exact mul_le_mul (abs_list_prod_le _ _ _ fun n _ => hnf n _)
    (abs_list_prod_le _ _ _ fun n _ => hnf n _) (abs_nonneg _)
    (list_prod_nonneg _ _ fun n _ => hG0 _ _)

section PelSec

variable (χ : ℝ → ℝ) (hχ : ChiAdm χ) (d : ℕ) (hd : 2 ≤ d) (η : ℝ) (hη : 0 < η) (K : KappaData)
  (κ : ℝ) (hadm : K.Admissible κ) (w : ℝ → ℕ) (hW : T1Core.WOK w) (C : ℝ) (hC : 1 ≤ C)

include hχ hd hη hadm hW hC in
/-- **GVN for Peluse's operator from a terminal derivation of `S0 d k`.** -/
theorem pelG_sysBound (k : ℕ) (hk1 : 1 ≤ k) (hkd : k ≤ d) {T : Sys} (hR : ReachD d (S0 d k) T)
    (β : Pol T.s) (hβ : β.totalDegree ≤ d)
    (hact : ∀ n ∈ T.nodes, n.act = true ↔ ZFree (n.pos - β))
    (hL : (2 * T.nodes.length : ℝ) ≤ K.Lmax) :
    ∃ n : ℕ, T.s = 2 * n ∧ ∀ ε : ℝ, 0 < ε → EvP d η w fun X H b r y u =>
      ∀ g : ℕ → ℤ → ℝ,
        (∀ i ∈ Jk d k, ∀ n : ℤ, |g i n| ≤ C * (mu χ κ (w X) H b r i y u n + 1)) →
        (∀ i ∈ Jk d k, ∀ n : ℤ, n ∉ Icc (1 : ℤ) (Ns d (w X) H) → g i n = 0) →
        |pelG d k (w X) H r g| ≤
          16 * Kit C T.nodes.length ((2 * C) ^ (A1 T β).length) n *
            Qterm κ d w T β X H b r (gT d k (NtP d w X H) g) ^ (1 / 2 ^ n : ℝ) + ε ∧
        |pelG d k (w X) H r g| ≤ 32 * (2 * C) ^ (S0 d k).nodes.length := by
  have hlen0 : ((S0 d k).nodes.length : ℝ) ≤ K.Lmax := by
    have : ((S0 d k).nodes.length : ℝ) ≤ T.nodes.length := by exact_mod_cast length_reach hR
    linarith
  obtain ⟨n, hn, hKb, hB⟩ := reach_term_sysBound χ hχ d hd η hη K κ hadm w hW C hC hR
    (inv_S0 d k hk1) β hβ hact hL
  set c : ℝ := 1 / 2 ^ n
  set Kb := Kit C T.nodes.length ((2 * C) ^ (A1 T β).length) n
  refine ⟨n, by simpa [S0] using hn, fun ε hε => ?_⟩
  have hκ := hadm.pos
  have hκ1 := kappa_le_one hadm
  have hw2 : EvP d η w fun X _ _ _ _ _ => d ≤ w X := by
    unfold EvP EvU
    filter_upwards [hW.1.eventually_ge_atTop d] with X hX
    intro _ _ _ _ _ _ _ _; exact hX
  have E := ((hB (ε / 16) (by positivity)).and (EvP.of_evU (sizeFacts_ev κ hκ hκ1 d (by omega) η
    hη w hW.1 hW.2.1))).and ((hw2.and (EvP.of_evU (valid_r d η w))).and
    (bndMix_asym χ hχ d hd η hη K κ hadm w hW C hC (S0 d k) 0 (by simp) (inv_S0 d k hk1) hlen0
      1 one_pos))
  refine E.mono ?_
  rintro X H b r y u ⟨⟨hl, hSz⟩, ⟨hwd, hr1, hrW⟩, hmix⟩ g hgb hgs
  obtain ⟨hA2, hN1, hR1, hHrM, hHr1, -⟩ := hSz
  set N := Ns d (w X) H with hN
  set Nt := NtP d w X H with hNt
  set W := WP w X with hWdef
  set M0 := M0P w X H with hM0
  set A := Apar κ (w X) with hA
  have hNt8 : 8 * N < Nt ∧ Nt ≤ 16 * N := T1Core.eight_lt_ntz N hN1
  have hW1 : 1 ≤ W := _root_.primorial_pos _
  have hWA : (W : ℝ) ≤ A := W_le_A hκ hκ1 (w X)
  have hMb1 : 1 ≤ MP κ w X H := by
    have : (1 : ℝ) ≤ (MP κ w X H : ℝ) := hHr1.trans hHrM
    exact_mod_cast this
  -- `M₀ ≥ A ≥ W ≥ w X ≥ d`
  have hM0A : A ≤ (M0 : ℝ) := by
    have hA0 : 0 < A := by linarith
    have hfl : (MP κ w X H : ℝ) ≤ A⁻¹ * (2 * (Hp (w X) H : ℝ)) := by
      unfold MP T1Core.Mbox; exact Nat.floor_le (by positivity)
    have h1 : (1 : ℝ) ≤ A⁻¹ * M0 := by
      have : (MP κ w X H : ℝ) ≥ 1 := by exact_mod_cast hMb1
      simp only [M0, M0P]; push_cast; linarith
    rw [← mul_le_mul_iff_of_pos_left hA0] at h1
    rw [← mul_assoc, mul_inv_cancel₀ hA0.ne', one_mul, mul_one] at h1
    exact h1
  have hdM0 : d ≤ M0 := by
    have h1 : ((w X : ℕ) : ℝ) ≤ W := by exact_mod_cast le_primorial_self
    have h2 : (d : ℝ) ≤ M0 := by
      have : (d : ℝ) ≤ w X := by exact_mod_cast hwd
      linarith
    exact_mod_cast h2
  have hM01 : 1 ≤ M0 := by omega
  have hNform : N = W ^ (d - 1) * M0 ^ d := rfl
  have hWN : W ≤ N := by
    have h1 : W ≤ W ^ (d - 1) := Nat.le_self_pow (by omega) W
    have h2 : 1 ≤ M0 ^ d := Nat.one_le_pow _ _ hM01
    rw [hNform]; nlinarith
  have hWNt : W < Nt := by have := hNt8.1; omega
  have hWu : (W : ZMod Nt) * (W : ZMod Nt)⁻¹ = 1 := by
    have : Fact Nt.Prime := ⟨T1Core.ntz_prime N⟩
    apply mul_inv_cancel₀
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hdvd
    have := Nat.le_of_dvd (by omega) hdvd
    omega
  -- no wraparound
  have hP : ∀ i ∈ Icc k d, ∀ m : ℕ, m ∈ Icc 1 M0 →
      0 ≤ Ppoly W r i m ∧ (N : ℤ) + Ppoly W r i m < Nt := by
    intro i hi m hm
    simp only [mem_Icc] at hi hm
    refine ⟨C3.Ppoly_nonneg W r i m, ?_⟩
    have := Ppoly_le_four W r i m d M0 hW1 hrW hi.2 (by omega) hm.2 hM01 hdM0
    rw [← hNform] at this
    have h8 : 8 * (N : ℤ) < Nt := by exact_mod_cast hNt8.1
    have hN0 : (1 : ℤ) ≤ N := by exact_mod_cast hN1
    linarith
  have hg0 : ∀ n, n ∉ Icc (1 : ℤ) N → g 0 n = 0 := fun n hn => hgs 0 (by simp [Jk]) n hn
  have hpel : pelG d k (w X) H r g = ((Nt : ℝ) / N) *
      lam Nt W r M0 (MP κ w X H) (gT d k Nt g) (Gmaj χ κ d w C X H b r y u) (S0 d k) := by
    rw [lam_S0_gT d k W r M0 _ Nt hWu]
    exact pelOp_eq_lam d k W r N M0 _ Nt hN1 hM01 hWu (by omega) hP g hg0 _
  -- the pointwise bound
  have hfG : ∀ i z, |gT d k Nt g i z| ≤ Gmaj χ κ d w C X H b r y u i z := by
    intro i z
    have hG0 : 0 ≤ Gmaj χ κ d w C X H b r y u i z := by
      have := muP'_nonneg χ κ d w X H b r y u i hR1 z
      simp only [Gmaj]; positivity
    unfold gT
    split_ifs with hi
    · by_cases hz : ((z.val : ℕ) : ℤ) ∈ Icc (1 : ℤ) N
      · refine (hgb i hi _).trans (le_of_eq ?_)
        simp only [Gmaj, muP', mT, mu]
        congr 3
        unfold wrapN
        simp only [mem_Icc] at hz
        have hzN : ((z.val : ℕ) : ℤ) ≤ Nt := by
          have : z.val < Nt := ZMod.val_lt z
          omega
        rw [Int.emod_eq_of_lt (by omega) (by omega)]
        ring
      · rw [hgs i hi _ hz, abs_zero]; exact hG0
    · rw [abs_zero]; exact hG0
  have hlam := hl (gT d k Nt g) hfG
  rw [hpel, abs_mul]
  have hratio : |(Nt : ℝ) / N| ≤ 16 := by
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
    rw [abs_of_nonneg (by positivity), div_le_iff₀ hN0]
    exact_mod_cast hNt8.2
  have hQ0 : 0 ≤ Qterm κ d w T β X H b r (gT d k Nt g) ^ c :=
    Real.rpow_nonneg (Qterm_nonneg _ _ _ _ _ _ _ _ _ _) _
  refine ⟨?_, ?_⟩
  · calc |(Nt : ℝ) / N| * |lam Nt W r M0 (MP κ w X H) (gT d k Nt g) (Gmaj χ κ d w C X H b r y u)
          (S0 d k)| ≤ 16 * (Kb * Qterm κ d w T β X H b r (gT d k Nt g) ^ c + ε / 16) :=
          mul_le_mul hratio hlam (abs_nonneg _) (by norm_num)
      _ = 16 * Kb * Qterm κ d w T β X H b r (gT d k Nt g) ^ c + ε := by ring
  · have hGn : ∀ i z, 0 ≤ Gmaj χ κ d w C X H b r y u i z := by
      intro i z
      have := muP'_nonneg χ κ d w X H b r y u i hR1 z
      simp only [Gmaj]; positivity
    have hlm := lam_abs_le_mix (N := Nt) W r M0 (MP κ w X H) (gT d k Nt g)
      (Gmaj χ κ d w C X H b r y u) hfG hGn (S0 d k) 0
    have hsplit : (A0 (S0 d k) 0).length + (A1 (S0 d k) 0).length = (S0 d k).nodes.length := by
      simp only [A0, A1, decide_not]; exact (List.length_eq_length_filter_add _).symm
    rw [hsplit, mul_one] at hmix
    have hmx := (abs_le.mp hmix).2
    have hP0 : 0 ≤ (2 * C) ^ (S0 d k).nodes.length := by positivity
    calc |(Nt : ℝ) / N| * |lam Nt W r M0 (MP κ w X H) (gT d k Nt g) (Gmaj χ κ d w C X H b r y u)
          (S0 d k)| ≤ 16 * (2 * (2 * C) ^ (S0 d k).nodes.length) :=
          mul_le_mul hratio (hlm.trans (by linarith)) (abs_nonneg _) (by norm_num)
      _ = 32 * (2 * C) ^ (S0 d k).nodes.length := by ring

end PelSec

end H4P.HL.E.T1GVN

#print axioms H4P.HL.E.T1GVN.pelOp_eq_lam
#print axioms H4P.HL.E.T1GVN.pelG_sysBound
