import DigitSums.H4P.HL.E.R9_Defs

/-!
# Node R9 (Duet E seat): the top reduction `TransferT1 ⇐ TransferLemma + R8Dom + SizeOK`

R15 consumes `TransferT1` (= `lem:transfer-T1` applied with `G_j = F^{(y)}_{j,u}`, l.391).
The admissibility `|F^{(y)}_{j,u}| ≤ C μ^{(y)}_{u,j}` is false for R15's uncut `Λ̃_j` (`LtZ`,
`j > k`) at small arguments (Duet D's R8 finding on l.298). The paper (l.380) cuts `Λ̃_j` to
`(X', C_d X']` and says the cut "does not change the right-hand side of eq:fubini-peluse".
`phi_eq_cut` proves this for one summand `Φ(y,u)`, using only `X' > 0` and `N_* ≤ 2^d X'`
(no growth bound on `P_j(m)` is needed: the support of `1_{[N_*]}` in slot `j` already gives
`u + x + P_j(m) ≤ 2X' + N_*`). `Fcut_k_apply`: in slot `k` the cut changes nothing.
`transferT1_of` is the reduction.
-/

open Finset Filter Real
open H4P.SpecHL H4P.HL2a H4P.HL H4P.HL.C3 H4P.HL.D.R15 H4P.HL.D.R8

namespace H4P.HL.E.R9

theorem indN_eq_zero {N : ℕ} {n : ℤ} (hn : n ∉ Icc (1 : ℤ) N) : indN N n = 0 := by
  unfold indN; rw [if_neg]; rwa [mem_Icc] at hn

theorem indN_eq_one {N : ℕ} {n : ℤ} (hn : 1 ≤ n ∧ n ≤ (N : ℤ)) : indN N n = 1 := by
  unfold indN; rw [if_pos hn]

theorem abs_indN_le (N : ℕ) (n : ℤ) : |indN N n| ≤ 1 := by
  unfold indN; split_ifs <;> norm_num

theorem mem_xWin_of_LtZ0 (w b r : ℕ) (X : ℝ) (z : ℤ) (h : LtZ w b r X 0 z ≠ 0) :
    z ∈ xWin (Xp w X) := by
  by_contra hz
  apply h
  simp [LtZ, hz]

theorem xWin_bounds (X' : ℝ) (z : ℤ) (h : z ∈ xWin X') : X' < (z : ℝ) ∧ (z : ℝ) ≤ 2 * X' := by
  unfold xWin at h
  rw [mem_Ioc] at h
  constructor
  · have h1 : ⌊X'⌋ + 1 ≤ z := Int.lt_iff_add_one_le.mp h.1
    have h1' : ((⌊X'⌋ + 1 : ℤ) : ℝ) ≤ (z : ℝ) := by exact_mod_cast h1
    have h2 := Int.lt_floor_add_one X'
    push_cast at h1'
    linarith
  · have h2 : (z : ℝ) ≤ ((⌊2 * X'⌋ : ℤ) : ℝ) := by exact_mod_cast h.2
    have h3 := Int.floor_le (2 * X')
    linarith

/-- The range fact behind l.380: if `X' < a ≤ 2X'`, `1 ≤ x ≤ n ≤ N_* ≤ 2^d X'`, then
`a + (n - x) ∈ (X', 2^{d+1} X']`. -/
theorem cutI_eq_one (d : ℕ) (hd : 1 ≤ d) (X' : ℝ) (hX : 0 < X') (N : ℕ)
    (hN : (N : ℝ) ≤ 2 ^ d * X') (a x n : ℤ) (ha : X' < (a : ℝ) ∧ (a : ℝ) ≤ 2 * X')
    (hx : 1 ≤ x) (hxn : x ≤ n) (hn : n ≤ (N : ℤ)) :
    cutI d X' (a + (n - x)) = 1 := by
  unfold cutI
  rw [if_pos]
  have hxr : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  have hxn' : (x : ℝ) ≤ (n : ℝ) := by exact_mod_cast hxn
  have hnr : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hn
  have h2dN : (2 : ℕ) ≤ 2 ^ d := by
    calc (2 : ℕ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd
  have h2d : (2 : ℝ) ≤ 2 ^ d := by exact_mod_cast h2dN
  have hpow : (2 : ℝ) ^ (d + 1) = 2 * 2 ^ d := by rw [pow_succ]; ring
  push_cast
  constructor
  · linarith [ha.1]
  · rw [hpow]
    nlinarith [ha.2]

/-- In slot `i ≠ 0`, at a point `n` where both cuts are `1`, the cut weight equals R15's. -/
theorem Fcut_slot (d k w : ℕ) (X : ℝ) (H b r : ℕ) (y u : ℤ) (i : ℕ) (hi0 : i ≠ 0) (n : ℤ)
    (hc1 : cutI d (Xp w X) (u + n) = 1) (hc2 : cutI d (Xp w X) (u + n + y) = 1) :
    Fcut d k w X H b r y u i n =
      locU (Ns d w H) (Fy k (fZ d k w b r X) (LtZ w b r X) y i) u n := by
  rw [Fcut, if_neg hi0]
  simp only [locU]
  congr 1
  simp only [Fy]
  by_cases hik : i = k
  · rw [if_pos hik, if_pos hik]
  · rw [if_neg hik, if_neg hik]
    simp only [LtC, if_neg hi0]
    rw [hc1, hc2]
    ring

/-- The cut weights vanish off `[N_*]`. -/
theorem Fcut_support (d k w : ℕ) (X : ℝ) (H b r : ℕ) (y u : ℤ) (j : ℕ) (n : ℤ)
    (hn : n ∉ Icc (1 : ℤ) (Ns d w H)) : Fcut d k w X H b r y u j n = 0 := by
  rw [Fcut]
  split_ifs <;> simp only [locU, indN_eq_zero hn, mul_zero]

/-- Slot `0` of the cut weights is R15's `F^{(y)}_{0,u}`. -/
theorem Fcut_zero (d k w : ℕ) (X : ℝ) (H b r : ℕ) (y u : ℤ) :
    Fcut d k w X H b r y u 0 =
      locU (Ns d w H) (fun z => LtZ w b r X 0 z * LtZ w b r X 0 (z + y)) u := by
  funext n
  rw [Fcut, if_pos rfl]

/-- Slot `k ≥ 1` of the cut weights is R15's `F^{(y)}_{k,u}` (`f` is already cut). -/
theorem Fcut_k_apply (d k w : ℕ) (X : ℝ) (H b r : ℕ) (y u : ℤ) (hk0 : k ≠ 0) (n : ℤ) :
    Fcut d k w X H b r y u k n = FkU d k w X H b r y u n := by
  rw [Fcut, if_neg hk0]
  simp only [FkU, locU, Fy, ↓reduceIte]

/-- **The cut does not change `Φ(y,u)` (l.380).** For `d, k ≥ 1`, `X' > 0` and
`N_* ≤ 2^d X'`: `Φ(y,u) = Λ(F^{cut}_{0,u}, F^{cut}_{k,u}, …, F^{cut}_{d,u})`. -/
theorem phi_eq_cut (d k w : ℕ) (X : ℝ) (H b r : ℕ) (y u : ℤ) (hd : 1 ≤ d) (hk : 1 ≤ k)
    (hX : 0 < Xp w X) (hN : (Ns d w H : ℝ) ≤ 2 ^ d * Xp w X) :
    Phi d k w X H b r y u = pelG d k w H r (Fcut d k w X H b r y u) := by
  have hsupp : ∀ x, x ∉ Icc (1 : ℤ) (Ns d w H) →
      locU (Ns d w H) (fun z => LtZ w b r X 0 z * LtZ w b r X 0 (z + y)) u x = 0 :=
    fun x hx => by simp only [locU, indN_eq_zero hx, mul_zero]
  unfold Phi pelG
  rw [Fcut_zero, pelOp_eq_sum _ _ _ _ _ _ hsupp, pelOp_eq_sum _ _ _ _ _ _ hsupp]
  congr 1
  refine sum_congr rfl fun x hx => sum_congr rfl fun m _ => ?_
  by_cases hf : locU (Ns d w H) (fun z => LtZ w b r X 0 z * LtZ w b r X 0 (z + y)) u x = 0
  · rw [hf, zero_mul, zero_mul]
  · congr 1
    refine prod_congr rfl fun i hi => ?_
    have hi0 : i ≠ 0 := by have := (mem_Icc.1 hi).1; omega
    have hx1 : 1 ≤ x := (mem_Icc.1 hx).1
    simp only [locU] at hf
    have ha := left_ne_zero_of_mul hf
    have hw1 := xWin_bounds _ _ (mem_xWin_of_LtZ0 w b r X _ (left_ne_zero_of_mul ha))
    have hw2 := xWin_bounds _ _ (mem_xWin_of_LtZ0 w b r X _ (right_ne_zero_of_mul ha))
    have hP := Ppoly_nonneg (primorial w) r i m
    by_cases hn : 1 ≤ x + Ppoly (primorial w) r i m ∧ x + Ppoly (primorial w) r i m ≤ (Ns d w H : ℤ)
    · have e1 : u + (x + Ppoly (primorial w) r i m) =
          (u + x) + ((x + Ppoly (primorial w) r i m) - x) := by ring
      have e2 : u + (x + Ppoly (primorial w) r i m) + y =
          (u + x + y) + ((x + Ppoly (primorial w) r i m) - x) := by ring
      have hc1 : cutI d (Xp w X) (u + (x + Ppoly (primorial w) r i m)) = 1 := by
        rw [e1]
        exact cutI_eq_one d hd _ hX _ hN _ x _ hw1 hx1 (by linarith) hn.2
      have hc2 : cutI d (Xp w X) (u + (x + Ppoly (primorial w) r i m) + y) = 1 := by
        rw [e2]
        exact cutI_eq_one d hd _ hX _ hN _ x _ hw2 hx1 (by linarith) hn.2
      rw [Fcut_slot d k w X H b r y u i hi0 _ hc1 hc2]
    · have hz : indN (Ns d w H) (x + Ppoly (primorial w) r i m) = 0 := by
        unfold indN; rw [if_neg hn]
      rw [Fcut, if_neg hi0]
      simp only [locU, hz, mul_zero]

/-- **Top reduction for R9.** `lem:transfer-T1` (`TransferLemma`, with the constant `C` of R8),
R8's domination of the cut weights (`R8Dom`) and the size facts (`SizeOK`) give R15's
`TransferT1`. -/
theorem transferT1_of (K : KappaData) (κ : ℝ) (χ : ℝ → ℝ) (d k : ℕ) (η C : ℝ) (w : ℝ → ℕ)
    (hd : 1 ≤ d) (hk : 1 ≤ k)
    (hT : TransferLemma K κ χ d k η C w) (hD : R8Dom χ κ d k η C w) (hsz : SizeOK κ d η w) :
    TransferT1 K κ d k η w := by
  obtain ⟨Cs, hCs, hT⟩ := hT
  refine ⟨Cs, by linarith, fun δ hδ hδ1 ε hε hε1 => ?_⟩
  filter_upwards [hT δ hδ hδ1 ε hε hε1, hD, hsz] with X hTX hDX hszX
  intro H b r hv y hy u hu hΦ
  obtain ⟨hX', hNs, -, -⟩ := hszX H b r hv
  have hk0 : k ≠ 0 := by omega
  rw [phi_eq_cut d k (w X) X H b r y u hd hk hX' hNs] at hΦ
  have hAdm : Adm χ κ d k C (w X) H b r y u (Fcut d k (w X) X H b r y u) :=
    ⟨fun j hj n => hDX H b r hv y hy u hu j hj n,
      fun j _ n hn => Fcut_support d k (w X) X H b r y u j n hn⟩
  obtain ⟨G, hG1, hGΛ, hGU⟩ := hTX H b r hv y hy u hu _ hAdm hΦ
  refine ⟨G, hG1, hGΛ, fun q hq hqM => ?_⟩
  have h := hGU q hq hqM
  simp only [Fcut_k_apply d k (w X) X H b r y u hk0] at h
  exact h

end H4P.HL.E.R9
