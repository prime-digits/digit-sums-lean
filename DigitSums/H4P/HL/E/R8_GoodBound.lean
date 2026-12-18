import DigitSums.H4P.HL.E.R8_Majorant
import DigitSums.H4P.HL.D.R8_SecondMoment

/-!
# Node R8, consumer bridge R8.8a (Duet E): `GoodBound` from `MajorantM4`

Paper: `H4-final-v7.3.tex`, l.389 ("by `lem:majorant-m4` … `|Λ(F^{(y)}_{·,u})| ≤ C_1` for
`y ∉ E`") and l.380 (the admissibility `|F_j| ≤ C μ_j`). Consumer: Duet D's `GoodBound`
(`D/R8_SecondMoment.lean`, REPORTED), which with `ExcSecondMoment` gives R15's `SecondMoment`
(D's `secondMoment_of_good_exc`, REPORTED).

STATUS: COMPILED by seat r8 on 2026-12-18 (Lean v4.37.0-rc1, rc=0, no `sorry`; `#print axioms` of
the main results: propext, Classical.choice, Quot.sound; see /home/claude/gatetools/ax-r8.lean).

## The argument (written out here, it is only sketched at l.389)

`Φ(y,u) = (N_* M)^{-1} ∑_{x∈[N_*]} ∑_{m∈[M]} F_0(x) ∏_{j=k}^d F_j(x + P_j(m))`, `M = H_*'`.

* If `F_0(x) ≠ 0` then `u+x, u+x+y ∈ (X', 2X']`; as `P_j(m) ≥ 0`, every argument `z = u+n`
  (`n = x + P_j(m) ∈ [1,N_*]`, else the factor is `0`) has `X' < z, z+y ≤ 2^{d+2} X'`.
* On that range `0 ≤ Λ̃_j(z) ≤ c ν_j(z)` (D's `lamTilde_le_nuW'`, with the parameter facts
  `GBParams`), `|f(z)| ≤ Λ̃_k(z) + 1 ≤ c₁(ν_k(z)+1)`, so every pair factor is
  `≤ 4c₁² μ_j^{(y)}(u + n)` (`pair_le`). For `n ∈ [1,N_*] ⊆ [1,N_TZ]`, `n = n mod N_TZ`.
* Hence `|Φ| ≤ (4c₁²)^L · formsAvg` for the system `x, x + P_k(m), …, x + P_d(m)` (one variable,
  `L = d-k+2 ≤ d+2`, box `[1,M]`, interval `[1,N_*]`), and `formsAvg ≤ 1 + 1` by `MajorantM4`
  with `ε = 1` at a Bertrand prime `N_TZ ∈ (8N_*, 16N_*]`.

## Named `Prop` hypotheses (both the paper's own, elementary; PROVED by seat r8: `gbParams_of` in
`R8b_Params`, `systemTZ_of` in `R8b_Systems`)

* `GBParams` (R8.8a-par): for large `X`, `1 < R`, `N_* ≤ 2^d X'`, `1 ≤ N_*`, `0 < X'`, and for
  `X' < z ≤ 2^{d+2}X'`: `R < Wz + b_j` and `log(Wz+b_j) ≤ B log R` (`B = 4/(κη)` works:
  `Wz + b_j ≤ X²`, `log R = κ log(2H') ≥ κ(η/2) log X`; cf. R15's `inst_facts`, `ev_logs`).
* `SystemTZ` (R8.8a-sys): the polynomials `P_j(m) = ((Wm+r)^j - r^j)/W` (`PMv` below) satisfy
  `TZForms` with `A^{C}`: degree `≤ d` (`totalDegree_PMv_le` is the first half), coefficients
  `C(j,i+1) W^i r^{j-i-1} ≤ (2W)^d ≤ A^C`, `P_j - P_{j'}` has top coefficient `W^{max-1} ≠ 0`,
  `0 ≤ P_j(m) ≤ W^{d-1}(2M)^d ≤ 2^d N_TZ`.
-/

open Finset Filter Real
open H4P.SpecHL H4P.HL2a H4P.HL H4P.HL.C3 H4P.HL.D.R15 H4P.HL.D.R8

namespace H4P.HL.E.R8

/-! ## The polynomials `P_j` as one-variable `MvPolynomial`s -/

/-- `P_j(m) = ∑_{i<j} C(j,i+1) W^i r^{j-i-1} m^{i+1} = ((Wm+r)^j - r^j)/W`. -/
noncomputable def PMv (W r j : ℕ) : MvPolynomial (Fin 1) ℤ :=
  ∑ i ∈ range j, MvPolynomial.C (((j.choose (i + 1)) * W ^ i * r ^ (j - (i + 1)) : ℕ) : ℤ) *
    MvPolynomial.X 0 ^ (i + 1)

theorem W_mul_eval_PMv (W r j : ℕ) (mv : Fin 1 → ℤ) :
    (W : ℤ) * MvPolynomial.eval mv (PMv W r j) = ((W : ℤ) * mv 0 + r) ^ j - (r : ℤ) ^ j := by
  unfold PMv
  rw [add_pow, sum_range_succ']
  simp only [map_sum, map_mul, MvPolynomial.eval_C, map_pow, MvPolynomial.eval_X, mul_sum,
    pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
  rw [add_sub_cancel_right]
  refine sum_congr rfl fun i _ => ?_
  push_cast
  ring

/-- R6's `Ppoly` is the evaluation of `PMv` at `m`. -/
theorem Ppoly_eq_eval (W r j m : ℕ) (hW : W ≠ 0) :
    Ppoly W r j m = MvPolynomial.eval (fun _ => (m : ℤ)) (PMv W r j) := by
  have hW' : (W : ℤ) ≠ 0 := by exact_mod_cast hW
  unfold Ppoly
  rw [← W_mul_eval_PMv W r j (fun _ => (m : ℤ))]
  exact Int.mul_ediv_cancel_left _ hW'

theorem totalDegree_PMv_le (W r j : ℕ) : (PMv W r j).totalDegree ≤ j := by
  unfold PMv
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_)
  have hi' : i + 1 ≤ j := Finset.mem_range.mp hi
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_pow _ _).trans ?_
  rw [MvPolynomial.totalDegree_X, mul_one]
  exact hi'

theorem Ppoly_nonneg (W r j m : ℕ) : 0 ≤ Ppoly W r j m := by
  unfold Ppoly
  apply Int.ediv_nonneg _ (by positivity)
  have : (r : ℤ) ^ j ≤ ((W : ℤ) * m + r) ^ j :=
    pow_le_pow_left₀ (by positivity) (by have : (0 : ℤ) ≤ (W : ℤ) * m := (by positivity); linarith) j
  linarith

/-- The slots `0, k, k+1, …, d` (`L = d - k + 2` of them). -/
def sysJ (k d : ℕ) : Fin (d + 1 - k + 1) → ℕ :=
  Fin.cons (α := fun _ => ℕ) 0 (fun i => k + (i : ℕ))

/-- The system `x, x + P_k(m), …, x + P_d(m)`. -/
noncomputable def sysP (W r k d : ℕ) : Fin (d + 1 - k + 1) → MvPolynomial (Fin 1) ℤ :=
  Fin.cons (α := fun _ => MvPolynomial (Fin 1) ℤ) 0 (fun i => PMv W r (k + (i : ℕ)))

/-! ## Membership facts -/

theorem lt_of_mem_xWin {X' : ℝ} {z : ℤ} (h : z ∈ xWin X') : X' < z ∧ (z : ℝ) ≤ 2 * X' := by
  rw [xWin, mem_Ioc] at h
  exact ⟨Int.floor_lt.mp h.1, Int.le_floor.mp h.2⟩

theorem wrapN_of_mem {N Ntz : ℕ} (hN : N ≤ Ntz) {n : ℤ} (hn : n ∈ Icc (1 : ℤ) N) :
    wrapN Ntz n = n := by
  rw [mem_Icc] at hn
  unfold wrapN
  have h1 : 0 ≤ n - 1 := by linarith
  have h3 : (N : ℤ) ≤ Ntz := by exact_mod_cast hN
  have h2 : n - 1 < (Ntz : ℤ) := by linarith
  rw [Int.emod_eq_of_lt h1 h2]; ring

theorem lamTilde_nonneg' (w b r j n : ℕ) : 0 ≤ LamTilde w b r j n := by
  unfold LamTilde vMp; split_ifs
  · unfold vM
    have := ArithmeticFunction.vonMangoldt_nonneg (n := primorial w * n + (b + shift r j))
    positivity
  · simp

theorem LtZ_bounds (w b r : ℕ) (X : ℝ) (j : ℕ) (z : ℤ) :
    0 ≤ LtZ w b r X j z ∧ LtZ w b r X j z ≤ LamTilde w b r j z.toNat := by
  have h := lamTilde_nonneg' w b r j z.toNat
  unfold LtZ
  split_ifs <;> first | exact ⟨h, le_rfl⟩ | exact ⟨le_rfl, h⟩ | (subst_vars; exact ⟨h, le_rfl⟩)

/-! ## Single and pair domination on `(X', 2^{d+2} X']` -/

section Dom

variable {χ : ℝ → ℝ} {w b r : ℕ} {R c : ℝ}

/-- `|Λ_j-cut(z)| ≤ c(ν_j(z)+1)`. -/
theorem abs_LtZ_le (X : ℝ) (j : ℕ) (z : ℤ) (hR : 1 ≤ R) (hc : 1 ≤ c)
    (hdom : LamTilde w b r j z.toNat ≤ c * nuW χ w R (bJ b r j) z) :
    |LtZ w b r X j z| ≤ c * (nuW χ w R (bJ b r j) z + 1) := by
  obtain ⟨h0, h1⟩ := LtZ_bounds w b r X j z
  have hν := nuW_nonneg χ w R hR (bJ b r j) z
  rw [abs_of_nonneg h0]
  nlinarith

/-- `|f(z)| = |(Λ̃_k(z) - 1) 1_{cut}(z)| ≤ c(ν_k(z)+1)` (`c ≥ 1`). -/
theorem abs_fZ_le (d k : ℕ) (X : ℝ) (z : ℤ) (hR : 1 ≤ R) (hc : 1 ≤ c)
    (hdom : LamTilde w b r k z.toNat ≤ c * nuW χ w R (bJ b r k) z) :
    |fZ d k w b r X z| ≤ c * (nuW χ w R (bJ b r k) z + 1) := by
  have h0 := lamTilde_nonneg' w b r k z.toNat
  have hν := nuW_nonneg χ w R hR (bJ b r k) z
  unfold fZ C3.R5BU.fbu fk
  split_ifs
  · rw [mul_one, abs_le]; constructor <;> nlinarith
  · rw [mul_zero, abs_zero]; positivity

/-- Two single bounds give the pair bound `|A(z) A(z+y)| ≤ 4c² μ^{(y)}(z)`. -/
theorem pair_le (A : ℤ → ℝ) (j : ℕ) (y z : ℤ) (hR : 1 ≤ R) (hc : 0 ≤ c)
    (h1 : |A z| ≤ c * (nuW χ w R (bJ b r j) z + 1))
    (h2 : |A (z + y)| ≤ c * (nuW χ w R (bJ b r j) (z + y) + 1)) :
    |A z * A (z + y)| ≤ 4 * c ^ 2 * muP χ w R (bJ b r j) y z := by
  have n1 := nuW_nonneg χ w R hR (bJ b r j) z
  have n2 := nuW_nonneg χ w R hR (bJ b r j) (z + y)
  rw [abs_mul]
  unfold muP
  calc |A z| * |A (z + y)|
      ≤ (c * (nuW χ w R (bJ b r j) z + 1)) * (c * (nuW χ w R (bJ b r j) (z + y) + 1)) :=
        mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
    _ = 4 * c ^ 2 * (1 / 4 * (nuW χ w R (bJ b r j) z + 1) *
          (nuW χ w R (bJ b r j) (z + y) + 1)) := by ring

end Dom

/-! ## The deterministic bound `|Φ| ≤ (4c²)^L · formsAvg` -/

section Det

variable {d k w : ℕ} {X : ℝ} {H b r : ℕ} {χ : ℝ → ℝ} {R c : ℝ}

/-- The slot domination on `(X', 2^{d+2} X']`. -/
def SlotDom (d w : ℕ) (X : ℝ) (b r : ℕ) (χ : ℝ → ℝ) (R c : ℝ) : Prop :=
  ∀ j ≤ d, ∀ z : ℤ, Xp w X < z → (z : ℝ) ≤ 2 ^ (d + 2) * Xp w X →
    LamTilde w b r j z.toNat ≤ c * nuW χ w R (bJ b r j) z

/-- The localised slot functions `F_{j,u}`, with `F_0` written in `Fy` form (`k ≠ 0`). -/
theorem F0_eq_Fy (hk : 1 ≤ k) (y : ℤ) :
    (fun z => LtZ w b r X 0 z * LtZ w b r X 0 (z + y)) =
      Fy k (fZ d k w b r X) (LtZ w b r X) y 0 := by
  funext z; unfold Fy; rw [if_neg (by omega)]

/-- **Pair bound for every slot** on the admissible range. -/
theorem Fy_abs_le (hR : 1 ≤ R) (hc : 1 ≤ c) (hD : SlotDom d w X b r χ R c) (y : ℤ) (j : ℕ)
    (hj : j ≤ d) (hkd : k ≤ d) (z : ℤ) (hz : Xp w X < z) (hz' : (z : ℝ) ≤ 2 ^ (d + 2) * Xp w X)
    (hzy : Xp w X < z + y) (hzy' : ((z + y : ℤ) : ℝ) ≤ 2 ^ (d + 2) * Xp w X) :
    |Fy k (fZ d k w b r X) (LtZ w b r X) y j z| ≤ 4 * c ^ 2 * muP χ w R (bJ b r j) y z := by
  have hzy0 : Xp w X < ((z + y : ℤ) : ℝ) := by push_cast; exact hzy
  unfold Fy
  split_ifs with hjk
  · subst hjk
    exact pair_le (fZ d j w b r X) j y z hR (by linarith)
      (abs_fZ_le d j X z hR hc (hD j hj z hz hz'))
      (abs_fZ_le d j X (z + y) hR hc (hD j hj (z + y) hzy0 hzy'))
  · exact pair_le (LtZ w b r X j) j y z hR (by linarith)
      (abs_LtZ_le X j z hR hc (hD j hj z hz hz'))
      (abs_LtZ_le X j (z + y) hR hc (hD j hj (z + y) hzy0 hzy'))

/-- **Localised slot bound.** If `u + x, u + x + y ∈ (X', 2X']`, `n ≥ x`, `N_* ≤ 2^d X'`,
`u ≤ 2X'`, `|y| < X'` and `N_* ≤ N_TZ`, then
`|F_{j,u}(n)| ≤ 4c² μ_j^{(y)}(u + (n mod N_TZ))`. -/
theorem locU_abs_le (hR : 1 ≤ R) (hc : 1 ≤ c) (hD : SlotDom d w X b r χ R c) (y u : ℤ)
    (j : ℕ) (hj : j ≤ d) (hkd : k ≤ d) (Ntz : ℕ) (hNt : Ns d w H ≤ Ntz)
    (hN : (Ns d w H : ℝ) ≤ 2 ^ d * Xp w X) (hX' : 0 < Xp w X)
    (hu : (u : ℝ) ≤ 2 * Xp w X) (hy : |(y : ℝ)| < Xp w X) (x n : ℤ) (hxn : x ≤ n)
    (hG1 : Xp w X < u + x) (hG2 : Xp w X < u + x + y) :
    |locU (Ns d w H) (Fy k (fZ d k w b r X) (LtZ w b r X) y j) u n| ≤
      4 * c ^ 2 * muP χ w R (bJ b r j) y (u + wrapN Ntz n) := by
  have hμ : 0 ≤ 4 * c ^ 2 * muP χ w R (bJ b r j) y (u + wrapN Ntz n) := by
    have := muP_ge χ w R hR (bJ b r j) y (u + wrapN Ntz n); positivity
  unfold locU indN
  split_ifs with hn
  · rw [mul_one, wrapN_of_mem hNt (mem_Icc.mpr hn)]
    have hn2 : (n : ℝ) ≤ Ns d w H := by exact_mod_cast hn.2
    have hxn' : (x : ℝ) ≤ n := by exact_mod_cast hxn
    have hyl := (abs_lt.mp hy)
    have h2d : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ (by norm_num)
    have e4 : (2 : ℝ) ^ (d + 2) = 4 * 2 ^ d := by rw [pow_add]; ring
    refine Fy_abs_le hR hc hD y j hj hkd (u + n) ?_ ?_ ?_ ?_
    · push_cast; linarith
    · push_cast; rw [e4]; nlinarith
    · push_cast; push_cast at hG2; linarith
    · push_cast; rw [e4]; nlinarith
  · rw [mul_zero, abs_zero]; exact hμ

/-- The product over the system equals the `F_0`-slot times the `Icc k d` slots. -/
theorem prod_sys_eq (hkd : k ≤ d) (hW : primorial w ≠ 0) (y u : ℤ) (Ntz : ℕ) (x : ℤ) (m : ℕ)
    (g : ℕ → ℤ → ℝ) :
    ∏ i, g (sysJ k d i) (x + MvPolynomial.eval (fun _ => (m : ℤ)) (sysP (primorial w) r k d i)) =
      g 0 x * ∏ j ∈ Icc k d, g j (x + Ppoly (primorial w) r j m) := by
  rw [Fin.prod_univ_succ]
  simp only [sysJ, sysP, Fin.cons_zero, Fin.cons_succ, map_zero, add_zero]
  congr 1
  rw [← Finset.Ico_add_one_right_eq_Icc, prod_Ico_eq_prod_range,
    ← Fin.prod_univ_eq_prod_range (fun i => g (k + i) (x + Ppoly (primorial w) r (k + i) m))]
  refine Fintype.prod_congr _ _ fun i => ?_
  rw [Ppoly_eq_eval _ _ _ _ hW]

/-- `#(t + [M]) = M` for one variable, `t = 0`. -/
theorem card_box1 (M : ℕ) : #(boxM (fun _ : Fin 1 => (0 : ℤ)) (fun _ => M)) = M := by
  simp [boxM, Fintype.card_piFinset, Int.card_Icc]

/-- One-variable box sums are sums over `[1, M]`. -/
theorem sum_box1 (M : ℕ) (G : (Fin 1 → ℤ) → ℝ) :
    ∑ mv ∈ boxM (fun _ : Fin 1 => (0 : ℤ)) (fun _ => M), G mv =
      ∑ m ∈ Icc 1 M, G (fun _ => (m : ℤ)) := by
  symm
  refine Finset.sum_nbij' (fun m => fun _ => (m : ℤ)) (fun mv => (mv 0).toNat) ?_ ?_ ?_ ?_ ?_
  · intro m hm
    rw [mem_Icc] at hm
    simp only [boxM, Fintype.mem_piFinset, mem_Icc]
    intro _; constructor <;> omega
  · intro mv hmv
    simp only [boxM, Fintype.mem_piFinset, mem_Icc] at hmv
    rw [mem_Icc]
    have := hmv 0
    constructor <;> omega
  · intro m _; simp
  · intro mv hmv
    simp only [boxM, Fintype.mem_piFinset, mem_Icc] at hmv
    funext a
    rw [Subsingleton.elim a 0, Int.toNat_of_nonneg (by have := hmv 0; omega)]
  · intro m _; rfl

/-- **The deterministic bound (R8.8a).** With `C' = 4c²` and `L = d-k+2`,
`|Φ(y,u)| ≤ C'^L · formsAvg(I = [1,N_*], box [1,M], system sysP, slots sysJ)`. -/
theorem abs_Phi_le (hk : 1 ≤ k) (hkd : k ≤ d) (hR : 1 ≤ R) (hc : 1 ≤ c)
    (hD : SlotDom d w X b r χ R c) (y u : ℤ) (Ntz : ℕ) (hNt : Ns d w H ≤ Ntz)
    (hN : (Ns d w H : ℝ) ≤ 2 ^ d * Xp w X) (hX' : 0 < Xp w X)
    (hu : (u : ℝ) ≤ 2 * Xp w X) (hy : |(y : ℝ)| < Xp w X) :
    |Phi d k w X H b r y u| ≤ (4 * c ^ 2) ^ (d + 1 - k + 1) *
      formsAvg χ w R b r y u Ntz (Icc 1 (Ns d w H : ℤ)) (fun _ => 0) (fun _ => 2 * Hp w H)
        (sysP (primorial w) r k d) (sysJ k d) := by
  have hW : primorial w ≠ 0 := (HL2a.primorial_pos w).ne'
  unfold Phi
  set N := Ns d w H
  set M := 2 * Hp w H
  set Cp : ℝ := 4 * c ^ 2
  have hCp : 0 ≤ Cp := by positivity
  set F : ℕ → ℤ → ℝ := fun j => locU N (Fy k (fZ d k w b r X) (LtZ w b r X) y j) u
  set μ : ℕ → ℤ → ℝ := fun j n => muP χ w R (bJ b r j) y (u + wrapN Ntz n)
  have hμ0 : ∀ j n, 0 ≤ μ j n := fun j n => by
    have := muP_ge χ w R hR (bJ b r j) y (u + wrapN Ntz n); simp only [μ]; linarith
  have hF0 : locU N (fun z => LtZ w b r X 0 z * LtZ w b r X 0 (z + y)) u = F 0 := by
    simp only [F]; rw [F0_eq_Fy (d := d) hk y]
  -- `F_0` is supported on `[1,N]`
  have hsupp : ∀ x, x ∉ Icc (1 : ℤ) N → F 0 x = 0 := by
    intro x hx; simp only [F, locU, indN]; rw [if_neg (by simpa [mem_Icc] using hx), mul_zero]
  rw [hF0, pelOp_eq_sum _ _ _ _ _ _ hsupp]
  -- termwise bound
  have hterm : ∀ x ∈ Icc (1 : ℤ) N, ∀ m ∈ Icc 1 M,
      |F 0 x * ∏ j ∈ Icc k d, F j (x + Ppoly (primorial w) r j m)| ≤
        Cp ^ (d + 1 - k + 1) * ∏ i, μ (sysJ k d i)
          (x + MvPolynomial.eval (fun _ => (m : ℤ)) (sysP (primorial w) r k d i)) := by
    intro x hx m _
    rw [prod_sys_eq hkd hW y u Ntz x m μ]
    by_cases hG : u + x ∈ xWin (Xp w X) ∧ u + x + y ∈ xWin (Xp w X)
    · have hG1 := (lt_of_mem_xWin hG.1).1
      have hG2 := (lt_of_mem_xWin hG.2).1
      have hslot : ∀ j ≤ d, ∀ n : ℤ, x ≤ n → |F j n| ≤ Cp * μ j n := fun j hj n hxn =>
        locU_abs_le hR hc hD y u j hj hkd Ntz hNt hN hX' hu hy x n hxn
          (by push_cast at hG1 ⊢; linarith) (by push_cast at hG2 ⊢; linarith)
      rw [abs_mul, abs_prod]
      have h0 := hslot 0 (Nat.zero_le _) x le_rfl
      have hprod : ∏ j ∈ Icc k d, |F j (x + Ppoly (primorial w) r j m)| ≤
          ∏ j ∈ Icc k d, (Cp * μ j (x + Ppoly (primorial w) r j m)) := by
        refine prod_le_prod₀ (fun _ _ => abs_nonneg _) fun j hj => ?_
        exact hslot j (mem_Icc.mp hj).2 _ (by have := Ppoly_nonneg (primorial w) r j m; linarith)
      rw [prod_mul_distrib, prod_const, Nat.card_Icc] at hprod
      calc |F 0 x| * ∏ j ∈ Icc k d, |F j (x + Ppoly (primorial w) r j m)|
          ≤ (Cp * μ 0 x) * (Cp ^ (d + 1 - k) *
              ∏ j ∈ Icc k d, μ j (x + Ppoly (primorial w) r j m)) :=
            mul_le_mul h0 hprod (prod_nonneg fun _ _ => abs_nonneg _)
              (mul_nonneg hCp (hμ0 0 x))
        _ = Cp ^ (d + 1 - k + 1) *
              (μ 0 x * ∏ j ∈ Icc k d, μ j (x + Ppoly (primorial w) r j m)) := by ring
    · have hz : F 0 x = 0 := by
        simp only [F, locU, Fy]
        rw [if_neg (show (0 : ℕ) ≠ k by omega)]
        simp only [LtZ, ↓reduceIte]
        rcases not_and_or.mp hG with h | h
        · rw [if_neg h]; ring
        · rw [if_neg h]; ring
      rw [hz, zero_mul, abs_zero]
      exact mul_nonneg (pow_nonneg hCp _)
        (mul_nonneg (hμ0 0 x) (prod_nonneg fun j _ => hμ0 j _))
  -- sum the termwise bound
  have hNM : (0 : ℝ) ≤ 1 / ((N : ℝ) * M) := by positivity
  rw [abs_mul, abs_of_nonneg hNM]
  calc 1 / ((N : ℝ) * M) * |∑ x ∈ Icc (1 : ℤ) N, ∑ m ∈ Icc 1 M,
          F 0 x * ∏ j ∈ Icc k d, F j (x + Ppoly (primorial w) r j m)|
      ≤ 1 / ((N : ℝ) * M) * ∑ x ∈ Icc (1 : ℤ) N, ∑ m ∈ Icc 1 M,
          Cp ^ (d + 1 - k + 1) * ∏ i, μ (sysJ k d i)
            (x + MvPolynomial.eval (fun _ => (m : ℤ)) (sysP (primorial w) r k d i)) := by
        refine mul_le_mul_of_nonneg_left ?_ hNM
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x hx => ?_)
        exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m hm => hterm x hx m hm)
    _ = _ := by
        unfold formsAvg
        simp only [← mul_sum]
        rw [card_box1, Int.card_Icc]
        simp only [sum_box1 M]
        have hcard : ((N : ℤ) + 1 - 1).toNat = N := by omega
        rw [hcard, ← one_div_mul_one_div]
        simp only [μ]
        ring

end Det

/-! ## The eventual statement -/

/-- **R8.8a-par (open, elementary; the paper's own).** The parameter facts for large `X`,
uniformly in the data: `1 < R = (H_*')^κ`, `N_* ≤ 2^d X'`, `1 ≤ N_*`, `0 < X'`, and on
`X' < z ≤ 2^{d+2} X'`: `R < Wz + b_j`, `log(Wz + b_j) ≤ B log R` for `j ≤ d`. -/
def GBParams (d : ℕ) (η κ B : ℝ) (w : ℝ → ℕ) : Prop :=
  EvU d η w fun X H b r =>
    1 < Rpar κ (w X) H ∧ (Ns d (w X) H : ℝ) ≤ 2 ^ d * Xp (w X) X ∧ 1 ≤ Ns d (w X) H ∧
      0 < Xp (w X) X ∧
      ∀ j ≤ d, ∀ z : ℕ, Xp (w X) X < z → (z : ℝ) ≤ 2 ^ (d + 2) * Xp (w X) X →
        Rpar κ (w X) H < (primorial (w X) * z + bJ b r j : ℕ) ∧
          Real.log (primorial (w X) * z + bJ b r j : ℕ) ≤ B * Real.log (Rpar κ (w X) H)

/-- **R8.8a-sys (open, elementary; the paper's own).** The system `x, x + P_k(m), …, x + P_d(m)`
satisfies `TZForms` with `A^C`, for every prime-sized modulus `N_TZ ≥ 8N_*`. -/
def SystemTZ (d : ℕ) (η κ Cc : ℝ) (w : ℝ → ℕ) : Prop :=
  EvU d η w fun X H _b r => ∀ k, 1 ≤ k → k ≤ d → ∀ Ntz : ℕ, 8 * Ns d (w X) H ≤ Ntz →
    TZForms d (Apar κ (w X) ^ Cc) Ntz (fun _ : Fin 1 => (0 : ℤ)) (fun _ => 2 * Hp (w X) H)
      (sysP (primorial (w X)) r k d)

/-- `SlotDom` from the parameter facts and D's `lamTilde_le_nuW'` (REPORTED). -/
theorem slotDom_of {χ : ℝ → ℝ} (hχ : ChiAdm χ) {d w : ℕ} {X : ℝ} {b r : ℕ} {R B : ℝ}
    (hR : 1 < R) (hB : 0 ≤ B) (hX' : 0 < Xp w X)
    (hP : ∀ j ≤ d, ∀ z : ℕ, Xp w X < z → (z : ℝ) ≤ 2 ^ (d + 2) * Xp w X →
      R < (primorial w * z + bJ b r j : ℕ) ∧
        Real.log (primorial w * z + bJ b r j : ℕ) ≤ B * Real.log R) :
    SlotDom d w X b r χ R (max (B / χ 0 ^ 2) 1) := by
  intro j hj z hz hz'
  have hz0 : 0 ≤ z := by
    have : (0 : ℝ) < z := hX'.trans hz
    exact_mod_cast this.le
  have hzc : ((z.toNat : ℕ) : ℝ) = (z : ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hz0]
  obtain ⟨h1, h2⟩ := hP j hj z.toNat (by rw [hzc]; exact hz) (by rw [hzc]; exact hz')
  have key := lamTilde_le_nuW' χ hχ w b r j R B hR hB z.toNat h1 h2
  rw [Int.toNat_of_nonneg hz0] at key
  have hν := nuW_nonneg χ w R hR.le (bJ b r j) z
  calc LamTilde w b r j z.toNat ≤ B / χ 0 ^ 2 * nuW χ w R (bJ b r j) z := key
    _ ≤ max (B / χ 0 ^ 2) 1 * nuW χ w R (bJ b r j) z :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) hν

/-- **R8.8a: `GoodBound` (D's slot, l.389) from `MajorantM4`** (case (b), one variable,
`L_max = d + 2`), conditional on the two elementary open sub-nodes `GBParams`, `SystemTZ`. -/
theorem goodBound_of_majorantM4 {d k : ℕ} (hk : 1 ≤ k) (hkd : k ≤ d) {η κ Cc B : ℝ}
    (hCc : 1 ≤ Cc) (hB : 0 ≤ B) {χ : ℝ → ℝ} (hχ : ChiAdm χ) {w : ℝ → ℕ}
    (hM : MajorantM4 d η ((d : ℝ) + 2) Cc κ χ w) (hP : GBParams d η κ B w)
    (hS : SystemTZ d η κ Cc w) :
    GoodBound d k η w := by
  set c : ℝ := max (B / χ 0 ^ 2) 1
  refine ⟨2 * (4 * c ^ 2) ^ (d + 1 - k + 1), ?_⟩
  filter_upwards [hM 1 one_pos, hP, hS] with X hMX hPX hSX
  intro H b r hv y hy u hu
  obtain ⟨hR1, hN, hN1, hX', hdomP⟩ := hPX H b r hv
  set N := Ns d (w X) H
  set M := 2 * Hp (w X) H
  obtain ⟨p, hp, hp1, hp2⟩ := Nat.exists_prime_lt_and_le_two_mul (8 * N) (by omega)
  have hNp : N ≤ p := by omega
  have hc : 1 ≤ c := le_max_right _ _
  have hD := slotDom_of hχ hR1 hB hX' hdomP
  -- the `y`, `u` facts
  have hy' : |(y : ℝ)| < Xp (w X) X := (mem_yWin _ y).mp (mem_sdiff.mp hy).1
  have hu' : (u : ℝ) ≤ 2 * Xp (w X) X := by
    have := (mem_Ioc.mp hu).2; exact Int.le_floor.mp this
  have hΦ := abs_Phi_le (H := H) (b := b) (r := r) hk hkd hR1.le hc hD y u p hNp hN hX' hu' hy'
  -- `M ≤ N` and `M ≥ 1`
  have hHp1 : 1 ≤ M := by
    rcases Nat.eq_zero_or_pos M with h0 | h0
    · exfalso
      have : N = 0 := by
        show Ns d (w X) H = 0
        unfold Ns
        rw [show 2 * Hp (w X) H = 0 from h0, zero_pow (by omega), mul_zero]
      omega
    · exact h0
  have hMN : M ≤ N := by
    have h1 : M ≤ M ^ d := Nat.le_self_pow (by omega) M
    have h2 : M ^ d ≤ primorial (w X) ^ (d - 1) * M ^ d :=
      Nat.le_mul_of_pos_left _ (pow_pos (HL2a.primorial_pos _) _)
    exact h1.trans h2
  have hsqrt : ∀ n : ℕ, M ≤ n → (2 * (Hp (w X) H : ℝ)) ^ (1 / 2 : ℝ) ≤ n := by
    intro n hn
    have hM1 : (1 : ℝ) ≤ 2 * (Hp (w X) H : ℝ) := by
      have : (1 : ℝ) ≤ ((2 * Hp (w X) H : ℕ) : ℝ) := by exact_mod_cast hHp1
      push_cast at this; exact this
    calc (2 * (Hp (w X) H : ℝ)) ^ (1 / 2 : ℝ) ≤ (2 * (Hp (w X) H : ℝ)) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num)
      _ = (M : ℝ) := by
          rw [Real.rpow_one]; show _ = ((2 * Hp (w X) H : ℕ) : ℝ); push_cast; ring
      _ ≤ n := by exact_mod_cast hn
  have hF := hMX H b r hv y hy u hu p hp hp1.le (by omega) (d + 1 - k + 1) 1 (by omega)
    (by have : d + 1 - k + 1 ≤ d + 2 := by omega
        exact_mod_cast this)
    le_rfl (by simpa using hCc) (sysJ k d)
    (by intro i
        induction i using Fin.cases with
        | zero => simp [sysJ]
        | succ i => simp only [sysJ, Fin.cons_succ]; have := i.isLt; omega)
    (fun _ => 0) (fun _ => M) (fun _ => ⟨hsqrt M le_rfl, hMN.trans hNp⟩)
    (Icc 1 (N : ℤ)) ⟨1, N, rfl⟩
    (Icc_subset_Icc le_rfl (by exact_mod_cast hNp))
    (by rw [Int.card_Icc]; exact hsqrt _ (by omega))
    (sysP (primorial (w X)) r k d) (hSX H b r hv k hk hkd p hp1.le)
  have hF2 : formsAvg χ (w X) (Rpar κ (w X) H) b r y u p (Icc 1 (N : ℤ)) (fun _ => 0)
      (fun _ => M) (sysP (primorial (w X)) r k d) (sysJ k d) ≤ 2 := by
    have := (abs_le.mp hF).2; linarith
  have hpow : 0 ≤ (4 * c ^ 2) ^ (d + 1 - k + 1) := by positivity
  calc |Phi d k (w X) X H b r y u|
      ≤ (4 * c ^ 2) ^ (d + 1 - k + 1) * formsAvg χ (w X) (Rpar κ (w X) H) b r y u p
          (Icc 1 (N : ℤ)) (fun _ => 0) (fun _ => M) (sysP (primorial (w X)) r k d) (sysJ k d) :=
        hΦ
    _ ≤ (4 * c ^ 2) ^ (d + 1 - k + 1) * 2 := mul_le_mul_of_nonneg_left hF2 hpow
    _ = 2 * (4 * c ^ 2) ^ (d + 1 - k + 1) := by ring

end H4P.HL.E.R8
