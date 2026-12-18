import DigitSums.H4P.HL.E.R9c_DMT
import DigitSums.H4P.HL.E.R9c_U1
import DigitSums.H4P.HL.E.R9b_Link

/-!
# Node R9.M3 (Duet E seat r9c): `ModelStepL3` from the dense model theorem

Paper: H4 v7.3 (`duetE-work/T2/h4v73.tex`), `lem:transfer-T1`, Steps 1–5 (l.339–347), which run
[TZ18, §3–4] (Tao–Ziegler, arXiv:1603.07817). This file proves `ModelStepL3` (R9_Defs) from

* the dense model theorem `R9c.dmt_set` (PROVED in `R9c_DMT`, no Input),
* the local `U¹` estimate `intU1_le_of_fool` and the second-moment bound `u1Moment_of_majorant`
  (PROVED in `R9c_U1` from `MajorantM4`),

and two **open** statements about a family `T` of test functions (`TestFam`), which isolate exactly
what the paper takes from [TZ18]:

* `FamPseudo` — `μ_j - 1` is orthogonal to products of boundedly many test functions
  (the paper's use of [TZ18, Prop. 3.4], which rests on [TZ18, Thm. 2.6] = request I1);
* `PelClose` — generalised von Neumann + densification: if `G_j - f'_j` is orthogonal to the
  test functions for every `j ∈ J_k`, then `Λ(G)` and `Λ(f' 1_{[N_*]})` are close
  (the paper's use of [TZ18, Thm. 4.4, Prop. 3.3, Cor. 3.9] and its Step 4);
* `U1In` — `T_k` contains the interior `U¹_{q[L_3]}` dual functions `u1Dual` (a choice of `T`).

Main results: `model_slot` (one slot of Step 3, PROVED from the DMT), `modelStepL3_of_fam`
(`ModelStepL3`, CONDITIONAL on `MajorantM4`, `FamPseudo`, `PelClose`, `U1In`), and
`transferT1_of_fam` (`TransferT1`, CONDITIONAL on the same).
-/

open Finset Filter Real
open H4P.SpecHL H4P.HL2a H4P.HL H4P.HL.C3 H4P.HL.D.R15 H4P.HL.D.R8

namespace H4P.HL.E.R9

/-- A family of test functions for each `(X, H, b, r, y, u)` and slot `j`. -/
abbrev TestFam := ℝ → ℕ → ℕ → ℕ → ℤ → ℤ → ℕ → Set (ℤ → ℝ)

/-- **Open node R9.M3a (pseudorandomness of the majorant against the test family).** For every
`K', η' > 0`, eventually, uniformly in the data, for `j ∈ J_k`: every `φ ∈ T_j` is `[-1,1]`-valued
on `[N_*]`, and `|E_{n∈[N_*]} (μ^{(y)}_{u,j}(n) - 1) φ_1(n) ⋯ φ_{k'}(n)| ≤ η'` for `k' ≤ K'`,
`φ_l ∈ T_j`. Path: [TZ18, Prop. 3.4] (products of dual functions; needs [TZ18, Thm. 2.6], request
I1, or `MajorantM4` for all `L_max`, `C`). -/
def FamPseudo (χ : ℝ → ℝ) (κ : ℝ) (d k : ℕ) (η : ℝ) (w : ℝ → ℕ) (T : TestFam) : Prop :=
  ∀ (Kp : ℕ) (ηp : ℝ), 0 < ηp → EvU d η w fun X H b r =>
    ∀ y ∈ yWin (Xp (w X) X) \ H4P.HL.D.R15.Ew (w X) X, ∀ u ∈ uWin (Xp (w X) X) (Ns d (w X) H),
    ∀ j ∈ Jk d k,
      (∀ φ ∈ T X H b r y u j, ∀ n ∈ Icc (1 : ℤ) (Ns d (w X) H), |φ n| ≤ 1) ∧
      ∀ k' ≤ Kp, ∀ c : Fin k' → ℤ → ℝ, (∀ l, c l ∈ T X H b r y u j) →
        |EN (Ns d (w X) H) (fun n => (mu χ κ (w X) H b r j y u n - 1) * ∏ l, c l n)| ≤ ηp

/-- **Open node R9.M3b (generalised von Neumann + densification).** For every `ε₂ > 0` there is
`η' > 0` such that, eventually, uniformly in the data: for admissible `G` and every `f'` with
`|f'_j| ≤ C` such that `|E_{n∈[N_*]} (G_j - f'_j) φ| ≤ η'` for all `j ∈ J_k`, `φ ∈ T_j`, one has
`|Λ(G) - Λ(f' 1_{[N_*]})| ≤ ε₂`. Path: [TZ18, Thm. 4.4] (PET/GVN for `μ`-dominated functions),
[TZ18, Prop. 3.3, Cor. 3.9] (dual-norm ⇒ `U^s`-norm closeness), Step 4 of the paper (l.345). -/
def PelClose (χ : ℝ → ℝ) (κ : ℝ) (d k : ℕ) (η C : ℝ) (w : ℝ → ℕ) (T : TestFam) : Prop :=
  ∀ ε₂ : ℝ, 0 < ε₂ → ∃ ηp : ℝ, 0 < ηp ∧ EvU d η w fun X H b r =>
    ∀ y ∈ yWin (Xp (w X) X) \ H4P.HL.D.R15.Ew (w X) X, ∀ u ∈ uWin (Xp (w X) X) (Ns d (w X) H),
    ∀ G : ℕ → ℤ → ℝ, Adm χ κ d k C (w X) H b r y u G →
    ∀ f' : ℕ → ℤ → ℝ, (∀ j n, |f' j n| ≤ C) →
      (∀ j ∈ Jk d k, ∀ φ ∈ T X H b r y u j,
        |EN (Ns d (w X) H) (fun n => (G j n - f' j n) * φ n)| ≤ ηp) →
      |pelG d k (w X) H r G -
          pelG d k (w X) H r (fun j n => f' j n * indN (Ns d (w X) H) n)| ≤ ε₂

/-- The family contains the interior `U¹_{q[L_3]}` duals `u1Dual` in slot `k`, `1 ≤ q ≤ A^{D_*}`. -/
def U1In (K : KappaData) (κ : ℝ) (Cbox : ℕ) (d k : ℕ) (w : ℝ → ℕ) (T : TestFam) : Prop :=
  ∀ (X : ℝ) (H b r : ℕ) (y u : ℤ) (q : ℕ), 1 ≤ q → (q : ℝ) ≤ qMax K κ (w X) →
    ∀ s : ℤ → ℝ, (∀ x, |s x| ≤ 1) →
      u1Dual (Ns d (w X) H) q (L3 K κ Cbox k (w X) H) s ∈ T X H b r y u k

/-- `E_{x∈[N]}` over the subtype is `EN`. -/
theorem ex_Icc (N : ℕ) (g : ℤ → ℝ) (h : ↥(Icc (1 : ℤ) N) → ℝ) (hh : ∀ x, h x = g x) :
    R9c.ex h = EN N g := by
  unfold R9c.ex EN
  rw [Fintype.card_coe]
  have hs : ∑ x : ↥(Icc (1 : ℤ) N), h x = ∑ n ∈ Icc (1 : ℤ) N, g n := by
    rw [← Finset.sum_coe_sort (Icc (1 : ℤ) N) g]
    exact Finset.sum_congr rfl fun x _ => hh x
  rw [hs]
  congr 1
  simp [Int.card_Icc]

/-- **One slot of Step 3 (PROVED, from the dense model theorem).** For every `ε_d > 0` there are
`K_d, η_d > 0` such that: if `|g| ≤ C ν` on `[N]`, the test family `T` is `[-1,1]`-valued on `[N]`
and `ν - 1` is `η_d`-orthogonal to products of `≤ K_d` members of `T`, then there is `f'` with
`|f'| ≤ C`, supported on `[N]`, such that `|E_{[N]} (g - f') φ| ≤ 2C ε_d` for all `φ ∈ T`. -/
theorem model_slot (εd : ℝ) (hεd : 0 < εd) : ∃ Kd : ℕ, ∃ ηd : ℝ, 0 < ηd ∧
    ∀ (N : ℕ) (C : ℝ), 0 < C → ∀ (ν g : ℤ → ℝ) (T : Set (ℤ → ℝ)),
      (∀ φ ∈ T, ∀ n ∈ Icc (1 : ℤ) N, |φ n| ≤ 1) → (∀ n ∈ Icc (1 : ℤ) N, |g n| ≤ C * ν n) →
      (∀ k ≤ Kd, ∀ c : Fin k → ℤ → ℝ, (∀ l, c l ∈ T) →
        |EN N (fun n => (ν n - 1) * ∏ l, c l n)| ≤ ηd) →
      ∃ f' : ℤ → ℝ, (∀ n, |f' n| ≤ C) ∧ (∀ n, n ∉ Icc (1 : ℤ) N → f' n = 0) ∧
        ∀ φ ∈ T, |EN N (fun n => (g n - f' n) * φ n)| ≤ 2 * C * εd := by
  obtain ⟨Kd, ηd, hηd, hD⟩ := R9c.dmt_set.{0} εd hεd
  refine ⟨Kd, ηd, hηd, ?_⟩
  intro N C hC ν g T hT hg hpr
  classical
  let S : Type := ↥(Icc (1 : ℤ) N)
  let Φ : Set (S → ℝ) := {φ | ∃ ψ ∈ T, φ = fun x : S => ψ x}
  have hΦ : ∀ φ ∈ Φ, ∀ x, |φ x| ≤ 1 := by
    rintro φ ⟨ψ, hψ, rfl⟩ x; exact hT ψ hψ x x.2
  have hρ : ∀ _x : S, (0 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 1 := fun _ => ⟨zero_le_one, le_rfl⟩
  have hcorr : ∀ k ≤ Kd, ∀ c : Fin k → S → ℝ, (∀ l, c l ∈ Φ) →
      |R9c.ex (fun x : S => (ν x - 1) * ∏ l, c l x)| ≤ ηd := by
    intro k hk c hc
    choose ψ hψT hψeq using hc
    rw [ex_Icc N (fun n => (ν n - 1) * ∏ l, ψ l n) _ (fun x => by
      congr 1
      exact Finset.prod_congr rfl fun l _ => by rw [hψeq l])]
    exact hpr k hk ψ hψT
  have hle : ∀ a b : ℝ, |a| ≤ C * b → max a 0 / C ≤ b := fun a b h => by
    rw [div_le_iff₀ hC]
    have : max a 0 ≤ |a| := max_le (le_abs_self _) (abs_nonneg _)
    linarith
  have hfp : ∀ x : S, 0 ≤ max (g x) 0 / C ∧ max (g x) 0 / C ≤ ν x := fun x =>
    ⟨div_nonneg (le_max_right _ _) hC.le, hle _ _ (hg x x.2)⟩
  have hfm : ∀ x : S, 0 ≤ max (-g x) 0 / C ∧ max (-g x) 0 / C ≤ ν x := fun x =>
    ⟨div_nonneg (le_max_right _ _) hC.le, hle _ _ (by rw [abs_neg]; exact hg x x.2)⟩
  obtain ⟨Fp, hFp, hFpf⟩ := hD S Φ (fun x => ν x) (fun _ => 1) (fun x => max (g x) 0 / C)
    hΦ hρ hfp hcorr
  obtain ⟨Fm, hFm, hFmf⟩ := hD S Φ (fun x => ν x) (fun _ => 1) (fun x => max (-g x) 0 / C)
    hΦ hρ hfm hcorr
  refine ⟨fun n => if h : n ∈ Icc (1 : ℤ) N then C * (Fp ⟨n, h⟩ - Fm ⟨n, h⟩) else 0, ?_, ?_, ?_⟩
  · intro n
    simp only
    split_ifs with h
    · rw [abs_mul, abs_of_pos hC]
      have h1 := hFp ⟨n, h⟩
      have h2 := hFm ⟨n, h⟩
      have : |Fp ⟨n, h⟩ - Fm ⟨n, h⟩| ≤ 1 := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
      calc C * |Fp ⟨n, h⟩ - Fm ⟨n, h⟩| ≤ C * 1 := mul_le_mul_of_nonneg_left this hC.le
        _ = C := mul_one C
    · simpa using hC.le
  · intro n hn
    simp [hn]
  · intro ψ hψ
    have hφ : (fun x : S => ψ x) ∈ Φ := ⟨ψ, hψ, rfl⟩
    have h1 := hFpf _ hφ
    have h2 := hFmf _ hφ
    have key : EN N (fun n => (g n -
        (if h : n ∈ Icc (1 : ℤ) N then C * (Fp ⟨n, h⟩ - Fm ⟨n, h⟩) else 0)) * ψ n) =
        C * (R9c.ex (fun x : S => (max (g x) 0 / C - Fp x) * ψ x) -
          R9c.ex (fun x : S => (max (-g x) 0 / C - Fm x) * ψ x)) := by
      rw [← R9c.ex_sub, ← R9c.ex_const_mul]
      refine (ex_Icc N _ _ fun x => ?_).symm
      simp only [dif_pos x.2]
      have hCp : C * (max (g x) 0 / C) = max (g x) 0 := mul_div_cancel₀ _ hC.ne'
      have hCm : C * (max (-g x) 0 / C) = max (-g x) 0 := mul_div_cancel₀ _ hC.ne'
      have hab : max (g x) 0 - max (-g x) 0 = g x := by
        rcases le_total 0 (g x) with h | h
        · rw [max_eq_left h, max_eq_right (by linarith)]; ring
        · rw [max_eq_right h, max_eq_left (by linarith)]; ring
      calc C * ((max (g x) 0 / C - Fp x) * ψ x - (max (-g x) 0 / C - Fm x) * ψ x)
          = ((C * (max (g x) 0 / C) - C * (max (-g x) 0 / C)) - C * (Fp x - Fm x)) * ψ x := by
            ring
        _ = (g x - C * (Fp x - Fm x)) * ψ x := by rw [hCp, hCm, hab]
    rw [key, abs_mul, abs_of_pos hC]
    calc C * |R9c.ex (fun x : S => (max (g x) 0 / C - Fp x) * ψ x) -
          R9c.ex (fun x : S => (max (-g x) 0 / C - Fm x) * ψ x)|
        ≤ C * (εd + εd) :=
          mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add h1 h2)) hC.le
      _ = 2 * C * εd := by ring

/-- **`ModelStepL3` (Steps 1–5 at scale `L_3`), CONDITIONAL** on `MajorantM4` and the open nodes
`FamPseudo`, `PelClose` for a test family `T` containing the `U¹` duals (`U1In`). -/
theorem modelStepL3_of_fam (K : KappaData) (κ : ℝ) (hκ : 0 < κ) (Cbox : ℕ) (hCbox : 1 ≤ Cbox)
    (χ : ℝ → ℝ) (d k : ℕ) (hk : 1 ≤ k) (hkd : k ≤ d) (η : ℝ) (hη : 0 < η) (w : ℝ → ℕ)
    (hw : Tendsto w atTop atTop)
    (hWlog : ∀ᶠ X : ℝ in atTop, (primorial (w X) : ℝ) ≤ Real.log X) (Lmax Cc : ℝ)
    (hL2 : 2 ≤ Lmax) (hC2 : 2 ≤ Cc) (hCD : (K.Dstar : ℝ) ≤ Cc)
    (hM : MajorantM4 d η Lmax Cc κ χ w) (C : ℝ) (hC : 0 < C) (T : TestFam)
    (hFam : FamPseudo χ κ d k η w T) (hPel : PelClose χ κ d k η C w T)
    (hU1 : U1In K κ Cbox d k w T) : ModelStepL3 K κ Cbox χ d k η C w := by
  intro ε₂ hε₂
  have hkJ : k ∈ Jk d k := Finset.mem_insert_of_mem (Finset.mem_Icc.mpr ⟨le_rfl, hkd⟩)
  set Cp : ℝ := 5 * C with hCpdef
  have hCp : 0 < Cp := by positivity
  set εm : ℝ := ε₂ / (24 * Cp ^ 2) with hεm
  have hεm0 : 0 < εm := by positivity
  set ηU : ℝ := ε₂ / (4 * Cp) with hηU
  have hηU0 : 0 < ηU := by positivity
  obtain ⟨ηP, hηP, hPelX⟩ := hPel ε₂ hε₂
  set ηs : ℝ := min ηP ηU with hηsdef
  have hηs : 0 < ηs := lt_min hηP hηU0
  set εd : ℝ := ηs / (2 * C) with hεddef
  have hεd : 0 < εd := by positivity
  have h2C : 2 * C * εd = ηs := by rw [hεddef]; field_simp
  obtain ⟨Kd, ηd, hηd, hslot⟩ := model_slot εd hεd
  filter_upwards [hFam Kd ηd hηd, hPelX,
    u1Moment_of_majorant K κ hκ Cbox hCbox χ d k hk hkd η hη w hw hWlog Lmax Cc hL2 hC2 hCD hM
      εm hεm0,
    r9Params K κ hκ Cbox hCbox d k hk hkd η hη w hw hWlog 1 one_pos] with X hFX hPX hUX hRX
  intro H b r hv y hy u hu G hG
  obtain ⟨hR1, -, -, -, -, -, -, hN1, -⟩ := hRX H b r hv
  have hFj := hFX H b r hv y hy u hu
  have hex : ∀ j, ∃ fj : ℤ → ℝ, (∀ n, |fj n| ≤ C) ∧ (j ∈ Jk d k → ∀ φ ∈ T X H b r y u j,
      |EN (Ns d (w X) H) (fun n => (G j n - fj n) * φ n)| ≤ 2 * C * εd) := by
    intro j
    by_cases hj : j ∈ Jk d k
    · obtain ⟨hTb, hTp⟩ := hFj j hj
      obtain ⟨fj, hfb, -, hff⟩ := hslot (Ns d (w X) H) C hC
        (fun n => mu χ κ (w X) H b r j y u n) (G j) (T X H b r y u j) hTb
        (fun n _ => hG.1 j hj n) hTp
      exact ⟨fj, hfb, fun _ => hff⟩
    · exact ⟨fun _ => 0, fun n => by simpa using hC.le, fun h => absurd h hj⟩
  choose f' hf'b hf'f using hex
  refine ⟨f', fun j n => (hf'b j n).trans (by linarith), ?_, ?_⟩
  · exact hPX H b r hv y hy u hu G hG f' hf'b fun j hj φ hφ =>
      (hf'f j hj φ hφ).trans (by rw [h2C]; exact min_le_left _ _)
  · intro q hq1 hqM
    have hμ4 : ∀ n, 1 / 4 ≤ mu χ κ (w X) H b r k y u n := fun n =>
      muP_ge χ (w X) (Rpar κ (w X) H) hR1 _ _ _
    have hgdom : ∀ n ∈ Icc (1 : ℤ) (Ns d (w X) H),
        |G k n - f' k n| ≤ Cp * mu χ κ (w X) H b r k y u n := by
      intro n _
      have h1 := hG.1 k hkJ n
      have h2 := hf'b k n
      have h3 := hμ4 n
      have h4 : C * (1 / 4) ≤ C * mu χ κ (w X) H b r k y u n :=
        mul_le_mul_of_nonneg_left h3 hC.le
      calc |G k n - f' k n| ≤ |G k n| + |f' k n| := abs_sub _ _
        _ ≤ C * mu χ κ (w X) H b r k y u n + C := add_le_add h1 h2
        _ ≤ Cp * mu χ κ (w X) H b r k y u n := by rw [hCpdef]; nlinarith
    have hfool := hf'f k hkJ _ (hU1 X H b r y u q hq1 hqM
      (fun x => sgn1 (avgL q (L3 K κ Cbox k (w X) H) (fun n => G k n - f' k n) x))
      (fun x => abs_sgn1 _))
    have hmom := hUX H b r hv y hy u hu q hq1 hqM
    have hI := intU1_le_of_fool (Ns d (w X) H) q (L3 K κ Cbox k (w X) H) hN1
      (fun n => G k n - f' k n) (fun n => mu χ κ (w X) H b r k y u n) Cp ηU (3 * εm) hCp.le
      (fun n => by linarith [hμ4 n]) hgdom
      (hfool.trans (by rw [h2C]; exact min_le_right _ _)) hmom
    calc IntU1 (Ns d (w X) H) q (L3 K κ Cbox k (w X) H) (fun n => G k n - f' k n)
        ≤ 2 * Cp * ηU + 4 * Cp ^ 2 * (3 * εm) := hI
      _ = ε₂ := by rw [hηU, hεm]; field_simp; ring

/-- **`TransferT1`, CONDITIONAL** on `MajorantM4` and the open nodes `FamPseudo`, `PelClose`
(with `C = CdomR9`) for a test family containing the `U¹_{q[L_3]}` duals. -/
theorem transferT1_of_fam (K : KappaData) (κ : ℝ) (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    (Cbox : ℕ) (hCbox : 2 ≤ Cbox) (χ : ℝ → ℝ) (hχ : ChiAdm χ) (d k : ℕ) (hd : 2 ≤ d)
    (hk : 1 ≤ k) (hkd : k ≤ d) (η : ℝ) (hη : 0 < η) (w : ℝ → ℕ)
    (hw : Tendsto w atTop atTop)
    (hWlog : ∀ᶠ X : ℝ in atTop, (primorial (w X) : ℝ) ≤ Real.log X) (Lmax Cc : ℝ)
    (hL2 : 2 ≤ Lmax) (hC2 : 2 ≤ Cc) (hCD : (K.Dstar : ℝ) ≤ Cc)
    (hMaj : MajorantM4 d η Lmax Cc κ χ w) (T : TestFam)
    (hFam : FamPseudo χ κ d k η w T) (hPel : PelClose χ κ d k η (CdomR9 χ κ η) w T)
    (hU1 : U1In K κ Cbox d k w T) : TransferT1 K κ d k η w :=
  transferT1_of_modelStep K κ hκ hκ1 Cbox hCbox χ hχ d k hd hk hkd η hη w hw hWlog Lmax Cc
    hL2 hC2 hCD
    (modelStepL3_of_fam K κ hκ Cbox (by omega) χ d k hk hkd η hη w hw hWlog Lmax Cc hL2 hC2 hCD
      hMaj (CdomR9 χ κ η) (by linarith [one_le_CdomR9 χ κ η]) T hFam hPel hU1)
    hMaj

end H4P.HL.E.R9
