import DigitSums.H4P.HL2a_WTrickCRT
import DigitSums.H4P.HL_Telescope

/-!
# HL2a_WTrick — blueprint node T4, assembly: the `W`-trick reduction inequality

Paper: `notes/duet/inputs-h4-paper/H4-reframed-v3-r10362.tex` (v3), Section 3, lines 281–297:

> Fix `k ∈ {2,…,d}` and `w ≥ d+2`. Split `x ≡ b (mod W)` and `h ≡ r (mod W)`. Only admissible
> pairs […] contribute (up to `O(X^{-1/2})` from prime powers dividing `W`). […] Applying
> Cauchy–Schwarz over the admissible `b mod W` inside the `x`-sum yields exact cancellation of
> `(W/φ(W))^{2(d+1)}`:
> `H⁻¹ ∑_{1≤h≤H} |T_{d,k}(X;h) - T_{d,k-1}(X;h)|² ≤ W⁻¹ ∑_{r mod W} 𝔖_{d,w}(r)² max_{b adm} Ṽ_k(X;b,r,w) + o_w(1)`,
> where `X' = X/W`, `H' = H/W`, `b_j = b + r^j`, `Λ̃_j(n) = (φ(W)/W) Λ'(Wn + b_j)` (replacing `Λ`
> by the prime-only weight `Λ'` at negligible cost `O(X^{-1/2}L^{2d+2})`), `f(n) = Λ̃_k(n) - 1`,
> `P_j(m) = ((Wm + r)^j - r^j)/W`, and
> `Ṽ_k(X;b,r,w) = H'⁻¹ ∑_{m=1}^{H'} |X'⁻¹ ∑_{x'∈(X',2X']} (∏_{j<k} Λ̃_j(x'+P_j(m))) f(x'+P_k(m))|²`.

The exact arithmetic ingredients (CRT count, exact Cauchy–Schwarz cancellation, the second moment
of `𝔖_{d,w}`, `P_j ∈ ℤ[m]`) are in `HL2a_WTrickCRT`. This file proves the displayed inequality.

## Statement proved (`wtrick_reduction`, `errW_tendsto`)

For `1 ≤ k ≤ d`, any `w`, real `X ≥ W = primorial w`, natural `H ≥ 1` with `H^d ≤ X`, and any
`Vmax : ℕ → ℝ` with `Ṽ_k(X;b,r,w) ≤ Vmax r` for every admissible `b` (so `Vmax r` may be taken to
be the maximum over admissible `b`):
`H⁻¹ ∑_{h=1}^{H} (T_{d,k}(X;h) - T_{d,k-1}(X;h))² ≤ W⁻¹ ∑_{r<W} 𝔖_{d,w}(r)² Vmax r + errW d k w X H`,
with the explicit error
`errW = 4 W R² B²/H + E₁(4RB + E₁)`, `R = (W/φ(W))^{d+1}`, `L = log 4X`, `B = 2L^{k+1}`,
`E₁ = 4R(9(k+1)+W) L^{k+2}/√X`.
`errW_tendsto`: for fixed `d ≥ 1`, `k`, `w`, `errW d k w X ⌊X^{1/d}⌋ → 0` as `X → ∞`; and
`H_hyps`: `H = ⌊X^{1/d}⌋` satisfies `H ≥ 1`, `H^d ≤ X` for `X ≥ 1`. This is the precise content of
"`+ o_w(1)`" in the paper's regime `H = ⌊X^{1/d}⌋` (v3 line 245), `w` fixed, `X → ∞`.

Where this is broader or a reading: `k = 1` is allowed and `w ≥ d+2` is not needed; the error is
explicit. Reading choices: `T_{d,k}` is `H4P.HL.Tdk` (R0: slot `0` has shift `0`, so `b_0 = b`,
`P_0 = 0`); `Λ'(n) = Λ(n)·1_{n prime}` (`vMp`); `𝔖_{d,w}` is the truncated product `SdLoc` of
`HL2a_WTrickCRT` (the paper does not define it); `∑_{m=1}^{H'}` runs over `1 ≤ m ≤ ⌊H'⌋` and
`(X', 2X']` is `win X'` (integers in `(⌊X'⌋, ⌊2X'⌋]`), both as in `SpecHL`; "max over admissible
`b`" is expressed through an arbitrary upper bound `Vmax r` (equivalent).

The proof: the exceptional `x` (some `x + h^j`, `j ≤ k`, a proper prime power) number at most
`(k+1)(√(4X)+1)(log₂ 4X + 1)`; off them, `Λ = Λ'` on the first `k+1` slots, a prime `> X ≥ W`
is coprime to `W`, so non-admissible classes vanish exactly and on admissible classes
`∏_{j>k} Λ_W = (W/φ(W))^{d-k}`; the class windows `{x' : Wx'+b ∈ (X,2X]}` and `(X',2X']`
differ in at most one point at each end; the `h < W` terms (no `m ≥ 1`) cost `O_w(L^{2k+2}/H)`.
-/

open Finset

namespace H4P.HL2a

open H4P.SpecHL

/-! ### Definitions -/

/-- The prime-only weight `Λ'(n) = Λ(n) 1_{n prime}`. -/
noncomputable def vMp (n : ℕ) : ℝ := if n.Prime then vM n else 0

/-- `W/φ(W)`. -/
noncomputable def rho (w : ℕ) : ℝ := (primorial w : ℝ) / (Nat.totient (primorial w) : ℝ)

/-- `P_j(m) = ((Wm + r)^j - r^j)/W` (with R0 at `j = 0`; exact division, `shift_PN`). -/
def PN (W r j m : ℕ) : ℕ := (shift (W * m + r) j - shift r j) / W

/-- `Λ̃(n) = (φ(W)/W) Λ'(Wn + c)` with `c = b_j`. -/
noncomputable def LamT (w c n : ℕ) : ℝ := (rho w)⁻¹ * vMp (primorial w * n + c)

/-- The summand `(∏_{j<k} Λ̃_j(x'+P_j(m))) f(x'+P_k(m))`, `f = Λ̃_k - 1`. -/
noncomputable def summ (k w b r m x' : ℕ) : ℝ :=
  (∏ j ∈ range k, LamT w (b + shift r j) (x' + PN (primorial w) r j m)) *
    (LamT w (b + shift r k) (x' + PN (primorial w) r k m) - 1)

/-- The inner average `X'⁻¹ ∑_{x' ∈ (X', 2X']} summand`, `X' = X/W`. -/
noncomputable def Aavg (k w : ℕ) (X : ℝ) (b r m : ℕ) : ℝ :=
  (1 / (X / primorial w)) * ∑ x' ∈ win (X / primorial w), summ k w b r m x'

/-- `Ṽ_k(X;b,r,w) = H'⁻¹ ∑_{m=1}^{⌊H'⌋} |X'⁻¹ ∑_{x'} …|²`, `H' = H/W` (v3 lines 292–295). -/
noncomputable def Vk (k w : ℕ) (X : ℝ) (H b r : ℕ) : ℝ :=
  (1 / ((H : ℝ) / primorial w)) *
    ∑ m ∈ range ⌊(H : ℝ) / primorial w⌋₊, Aavg k w X b r (m + 1) ^ 2

/-- `B = 2 L^{k+1}`, `L = log 4X`. -/
noncomputable def Bw (k : ℕ) (X : ℝ) : ℝ := 2 * Real.log (4 * X) ^ (k + 1)

/-- `E₁ = 4R(9(k+1)+W) L^{k+2}/√X`. -/
noncomputable def E1w (d k w : ℕ) (X : ℝ) : ℝ :=
  4 * rho w ^ (d + 1) * (9 * ((k : ℝ) + 1) + (primorial w : ℝ)) * Real.log (4 * X) ^ (k + 2) /
    Real.sqrt X

/-- The explicit error term `errW = 4 W R² B²/H + E₁(4RB + E₁)`. -/
noncomputable def errW (d k w : ℕ) (X : ℝ) (H : ℕ) : ℝ :=
  4 * (primorial w : ℝ) * (rho w ^ (d + 1)) ^ 2 * Bw k X ^ 2 / H +
    E1w d k w X * (4 * rho w ^ (d + 1) * Bw k X + E1w d k w X)

/-- `G(x) = ∏_{j<k} v(x+h^j) · (v(x+h^k) - Λ_W(x+h^k)) · ∏_{k<j≤d} Λ_W(x+h^j)`. -/
noncomputable def Gf (vf : ℕ → ℝ) (d k w h x : ℕ) : ℝ :=
  (∏ j ∈ range k, vf (x + shift h j)) * (vf (x + shift h k) - LambdaW w (x + shift h k)) *
    ∏ j ∈ Ioc k d, LambdaW w (x + shift h j)

open Classical in
/-- Proper prime powers `≤ N`. -/
noncomputable def PP (N : ℕ) : Finset ℕ := (range (N + 1)).filter (fun n => IsPrimePow n ∧ ¬ n.Prime)

open Classical in
/-- The exceptional `x`: some `x + h^j` (`j ≤ k`) is a proper prime power. -/
noncomputable def Eset (k h : ℕ) (X : ℝ) : Finset ℕ :=
  (win X).filter (fun x => ∃ j ∈ range (k + 1), IsPrimePow (x + shift h j) ∧ ¬ (x + shift h j).Prime)

/-- The class fibre `{x' : W x' + b ∈ s}`. -/
noncomputable def Sf (s : Finset ℕ) (W b : ℕ) : Finset ℕ :=
  (s.filter (fun x => x % W = b)).image (· / W)

/-- The main term at `h`: `κ ∑_{b adm} A_b`, `κ = (W/φ(W))^{d+1}/W`, `r = h mod W`, `m = ⌊h/W⌋`. -/
noncomputable def Mw (d k w : ℕ) (X : ℝ) (h : ℕ) : ℝ :=
  rho w ^ (d + 1) / primorial w *
    ∑ b ∈ admSet d w (h % primorial w), Aavg k w X b (h % primorial w) (h / primorial w)

/-- `Q(r,m) = 𝔖_{d,w}(r)² (#adm)⁻¹ ∑_{b adm} A_b(m)²`. -/
noncomputable def Qw (d k w : ℕ) (X : ℝ) (r m : ℕ) : ℝ :=
  SdLoc d w r ^ 2 * (((admSet d w r).card : ℝ)⁻¹ * ∑ b ∈ admSet d w r, Aavg k w X b r m ^ 2)

/-! ### Elementary facts -/

theorem rho_ge_one (w : ℕ) : 1 ≤ rho w := by
  unfold rho
  have hφ : (0 : ℝ) < Nat.totient (primorial w) := by exact_mod_cast totient_primorial_pos w
  rw [le_div_iff₀ hφ, one_mul]; exact_mod_cast Nat.totient_le _

theorem rho_pos (w : ℕ) : 0 < rho w := lt_of_lt_of_le one_pos (rho_ge_one w)

theorem LambdaW_eq (w n : ℕ) :
    LambdaW w n = rho w * (if Nat.Coprime n (primorial w) then 1 else 0) := rfl

theorem shift_PN (W r j m : ℕ) : shift (W * m + r) j = W * PN W r j m + shift r j := by
  unfold PN
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [shift]
  · have hle : shift r j ≤ shift (W * m + r) j := by
      simp only [shift, if_neg hj.ne']; exact Nat.pow_le_pow_left (Nat.le_add_left _ _) _
    have hmod : shift r j ≡ shift (W * m + r) j [MOD W] := by
      simp only [shift, if_neg hj.ne']
      refine Nat.ModEq.pow _ ?_
      unfold Nat.ModEq; rw [Nat.add_comm (W * m) r, Nat.add_mul_mod_self_left]
    have hdvd : W ∣ shift (W * m + r) j - shift r j := (Nat.modEq_iff_dvd' hle).1 hmod
    rw [Nat.mul_div_cancel' hdvd, Nat.sub_add_cancel hle]

/-- `x + h^j = W (x' + P_j(m)) + b_j` for `x = W x' + b`, `h = W m + r`. -/
theorem x_shift_split (W r b x' m j : ℕ) :
    W * x' + b + shift (W * m + r) j = W * (x' + PN W r j m) + (b + shift r j) := by
  rw [shift_PN]; ring

theorem coprime_split (W y c : ℕ) : Nat.Coprime (W * y + c) W ↔ Nat.Coprime c W := by
  rw [Nat.add_comm]; exact Nat.coprime_add_mul_left_left c W y

theorem vM_eq_vMp {n : ℕ} (h : ¬ (IsPrimePow n ∧ ¬ n.Prime)) : vM n = vMp n := by
  unfold vMp
  split_ifs with hp
  · rfl
  · by_contra hne
    exact h ⟨ArithmeticFunction.vonMangoldt_ne_zero_iff.1 hne, hp⟩

theorem one_le_log4X {X : ℝ} (hX : 1 ≤ X) : 1 ≤ Real.log (4 * X) := by
  have h4 : Real.log 4 ≤ Real.log (4 * X) := Real.log_le_log (by norm_num) (by linarith)
  have : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have := Real.log_two_gt_d9
  linarith

theorem vM_bounds {X : ℝ} (hX : 1 ≤ X) {n : ℕ} (hn : (n : ℝ) ≤ 4 * X) :
    0 ≤ vM n ∧ vM n ≤ Real.log (4 * X) := by
  refine ⟨ArithmeticFunction.vonMangoldt_nonneg, ?_⟩
  refine ArithmeticFunction.vonMangoldt_le_log.trans ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · simp only [Nat.cast_zero, Real.log_zero]; exact Real.log_nonneg (by linarith)
  · exact Real.log_le_log (by exact_mod_cast hn0) hn

theorem vMp_bounds {X : ℝ} (hX : 1 ≤ X) {n : ℕ} (hn : (n : ℝ) ≤ 4 * X) :
    0 ≤ vMp n ∧ vMp n ≤ Real.log (4 * X) := by
  unfold vMp; split_ifs
  · exact vM_bounds hX hn
  · exact ⟨le_refl _, (Real.log_nonneg (by linarith))⟩

theorem LamT_bounds {X : ℝ} (hX : 1 ≤ X) (w c n : ℕ)
    (hn : ((primorial w * n + c : ℕ) : ℝ) ≤ 4 * X) :
    0 ≤ LamT w c n ∧ LamT w c n ≤ Real.log (4 * X) := by
  have hv := vMp_bounds hX hn
  have hρ := rho_ge_one w
  have hi0 : 0 ≤ (rho w)⁻¹ := inv_nonneg.2 (rho_pos w).le
  have hi1 : (rho w)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hρ
  unfold LamT
  refine ⟨mul_nonneg hi0 hv.1, ?_⟩
  calc (rho w)⁻¹ * vMp (primorial w * n + c) ≤ 1 * Real.log (4 * X) :=
        mul_le_mul hi1 hv.2 hv.1 zero_le_one
    _ = _ := one_mul _

theorem abs_summ_le (k w b r m x' : ℕ) (L : ℝ) (hL : 1 ≤ L)
    (h : ∀ j ∈ range (k + 1), 0 ≤ LamT w (b + shift r j) (x' + PN (primorial w) r j m) ∧
      LamT w (b + shift r j) (x' + PN (primorial w) r j m) ≤ L) :
    |summ k w b r m x'| ≤ 2 * L ^ (k + 1) := by
  unfold summ
  rw [abs_mul, abs_prod]
  have h1 : ∏ j ∈ range k, |LamT w (b + shift r j) (x' + PN (primorial w) r j m)| ≤ L ^ k := by
    calc _ ≤ ∏ j ∈ range k, L := prod_le_prod₀ (fun j _ => abs_nonneg _) (fun j hj => by
            have := h j (mem_range.2 (by have := mem_range.1 hj; omega))
            rw [abs_of_nonneg this.1]; exact this.2)
      _ = L ^ k := by rw [prod_const, card_range]
  have h2 : |LamT w (b + shift r k) (x' + PN (primorial w) r k m) - 1| ≤ 2 * L := by
    have := h k (mem_range.2 (by omega))
    rw [abs_le]; constructor <;> linarith [this.1, this.2]
  have hL0 : 0 ≤ L := by linarith
  calc _ ≤ L ^ k * (2 * L) := mul_le_mul h1 h2 (abs_nonneg _) (pow_nonneg hL0 _)
    _ = 2 * L ^ (k + 1) := by ring

theorem abs_Gf_le (vf : ℕ → ℝ) (d k w h x : ℕ) (hkd : k ≤ d) (L : ℝ) (hL : 1 ≤ L)
    (hv : ∀ j ∈ range (d + 1), 0 ≤ vf (x + shift h j) ∧ vf (x + shift h j) ≤ L) :
    |Gf vf d k w h x| ≤ rho w ^ (d + 1) * (2 * L ^ (k + 1)) := by
  have hρ := rho_ge_one w
  have hρ0 : 0 < rho w := rho_pos w
  have hL0 : 0 ≤ L := by linarith
  have hLW : ∀ n, 0 ≤ LambdaW w n ∧ LambdaW w n ≤ rho w := by
    intro n; rw [LambdaW_eq]; split_ifs <;> constructor <;> linarith
  unfold Gf
  rw [abs_mul, abs_mul, abs_prod, abs_prod]
  have h1 : ∏ j ∈ range k, |vf (x + shift h j)| ≤ L ^ k := by
    calc _ ≤ ∏ j ∈ range k, L := prod_le_prod₀ (fun j _ => abs_nonneg _) (fun j hj => by
            have := hv j (mem_range.2 (by have := mem_range.1 hj; omega))
            rw [abs_of_nonneg this.1]; exact this.2)
      _ = L ^ k := by rw [prod_const, card_range]
  have h2 : |vf (x + shift h k) - LambdaW w (x + shift h k)| ≤ 2 * L * rho w := by
    have h3 := hv k (mem_range.2 (by omega)); have h4 := hLW (x + shift h k)
    have h5 : L ≤ L * rho w := le_mul_of_one_le_right hL0 hρ
    have h6 : rho w ≤ L * rho w := le_mul_of_one_le_left hρ0.le hL
    rw [abs_le]; constructor <;> linarith [h3.1, h3.2, h4.1, h4.2]
  have h3 : ∏ j ∈ Ioc k d, |LambdaW w (x + shift h j)| ≤ rho w ^ (d - k) := by
    calc _ ≤ ∏ j ∈ Ioc k d, rho w := prod_le_prod₀ (fun j _ => abs_nonneg _) (fun j _ => by
            have := hLW (x + shift h j); rw [abs_of_nonneg this.1]; exact this.2)
      _ = rho w ^ (d - k) := by rw [prod_const, Nat.card_Ioc]
  calc _ ≤ L ^ k * (2 * L * rho w) * rho w ^ (d - k) :=
        mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) (pow_nonneg hL0 _)) h3
          (prod_nonneg fun _ _ => abs_nonneg _) (by positivity)
    _ = 2 * L ^ (k + 1) * rho w ^ (d - k + 1) := by ring
    _ ≤ 2 * L ^ (k + 1) * rho w ^ (d + 1) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hρ (by omega)) (by positivity)
    _ = _ := by ring

theorem Gf_congr (vf vg : ℕ → ℝ) (d k w h x : ℕ)
    (H : ∀ j ∈ range (k + 1), vf (x + shift h j) = vg (x + shift h j)) :
    Gf vf d k w h x = Gf vg d k w h x := by
  unfold Gf
  rw [prod_congr rfl (fun j hj => H j (mem_range.2 (by have := mem_range.1 hj; omega))),
    H k (mem_range.2 (by omega))]

/-! ### The telescoping difference -/

theorem Tdk_sub (d k w : ℕ) (hk : 1 ≤ k) (hkd : k ≤ d) (X : ℝ) (h : ℕ) :
    H4P.HL.Tdk d k w X h - H4P.HL.Tdk d (k - 1) w X h =
      (1 / X) * ∑ x ∈ win X, Gf vM d k w h x := by
  unfold H4P.HL.Tdk Gf
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hI : Ioc k' d = insert (k' + 1) (Ioc (k' + 1) d) := by
    ext j; simp only [mem_Ioc, mem_insert]; omega
  rw [← mul_sub, ← sum_sub_distrib]
  congr 1; refine sum_congr rfl fun x _ => ?_
  rw [hI, prod_insert (by simp), prod_range_succ _ (k' + 1)]
  ring

/-! ### Residue classes -/

/-- On a class `x = W x' + b`, `h = W m + r`: `G'(x) = (W/φ(W))^{d+1} · summand` if `b` is
admissible, and `0` otherwise (`X ≥ W`). -/
theorem Gf_class (d k w : ℕ) (hkd : k ≤ d) {X : ℝ} (hWX : (primorial w : ℝ) ≤ X)
    (b r x' m h : ℕ) (hh : primorial w * m + r = h) (hb : b < primorial w)
    (hx : primorial w * x' + b ∈ win X) :
    Gf vMp d k w h (primorial w * x' + b) =
      if b ∈ admSet d w r then rho w ^ (d + 1) * summ k w b r m x' else 0 := by
  subst hh
  set W := primorial w with hW
  have hsplit : ∀ j, W * x' + b + shift (W * m + r) j = W * (x' + PN W r j m) + (b + shift r j) :=
    fun j => x_shift_split W r b x' m j
  split_ifs with hadm
  · have hcop : ∀ j ∈ range (d + 1), Nat.Coprime (b + shift r j) W := (mem_filter.1 hadm).2
    have hLW : ∀ j ∈ range (d + 1), LambdaW w (W * x' + b + shift (W * m + r) j) = rho w := by
      intro j hj
      rw [LambdaW_eq, hsplit, if_pos ((coprime_split _ _ _).2 (hcop j hj)), mul_one]
    have hv : ∀ j, vMp (W * x' + b + shift (W * m + r) j) =
        rho w * LamT w (b + shift r j) (x' + PN W r j m) := by
      intro j
      rw [LamT, hsplit, ← mul_assoc, mul_inv_cancel₀ (rho_pos w).ne', one_mul]
    unfold Gf summ
    rw [prod_congr rfl (fun j _ => hv j), hv k, hLW k (mem_range.2 (by omega)),
      prod_congr rfl (fun j hj => hLW j (mem_range.2 (by have := mem_Ioc.1 hj; omega))),
      prod_mul_distrib, prod_const, prod_const, card_range, Nat.card_Ioc]
    have : rho w ^ (d + 1) = rho w ^ k * rho w * rho w ^ (d - k) := by
      rw [← pow_succ, ← pow_add]; congr 1; omega
    rw [this]; ring
  · have hb' : b ∈ range W := mem_range.2 hb
    have hadm' : ¬ ∀ j ∈ range (d + 1), Nat.Coprime (b + shift r j) W := fun hc =>
      hadm (mem_filter.2 ⟨hb', hc⟩)
    push_neg at hadm'
    obtain ⟨j, hj, hnc⟩ := hadm'
    have hxgt : W < W * x' + b := by
      have h1 : ⌊X⌋₊ < W * x' + b := (mem_Ioc.1 hx).1
      have h2 : W ≤ ⌊X⌋₊ := Nat.le_floor hWX
      exact lt_of_le_of_lt h2 h1
    have hnc' : ¬ Nat.Coprime (W * x' + b + shift (W * m + r) j) W := by
      rw [hsplit, coprime_split]; exact hnc
    have hLW0 : LambdaW w (W * x' + b + shift (W * m + r) j) = 0 := by
      rw [LambdaW_eq, if_neg hnc', mul_zero]
    have hv0 : vMp (W * x' + b + shift (W * m + r) j) = 0 := by
      unfold vMp; split_ifs with hp
      · exfalso; apply hnc'
        rw [Nat.Prime.coprime_iff_not_dvd hp]
        intro hdvd
        have h1 := Nat.le_of_dvd (primorial_pos w) hdvd
        have h2 : W < W * x' + b + shift (W * m + r) j := lt_of_lt_of_le hxgt (Nat.le_add_right _ _)
        exact absurd h1 (not_le.2 h2)
      · rfl
    unfold Gf
    rcases lt_trichotomy j k with hjk | rfl | hjk
    · rw [prod_eq_zero (mem_range.2 hjk) hv0]; ring
    · rw [hv0, hLW0]; ring
    · rw [prod_eq_zero (mem_Ioc.2 ⟨hjk, by have := mem_range.1 hj; omega⟩) hLW0]; ring

theorem sum_fiber (s : Finset ℕ) (W : ℕ) (hW : 0 < W) (g : ℕ → ℝ) :
    ∑ x ∈ s, g x = ∑ b ∈ range W, ∑ x' ∈ Sf s W b, g (W * x' + b) := by
  rw [← sum_fiberwise_of_maps_to (g := fun x => x % W) (t := range W)
    (fun x _ => mem_range.2 (Nat.mod_lt x hW))]
  refine sum_congr rfl fun b _ => ?_
  rw [Sf, sum_image]
  · refine sum_congr rfl fun x hx => ?_
    rw [← (mem_filter.1 hx).2, Nat.div_add_mod]
  · intro x hx y hy hxy
    simp only [mem_coe, mem_filter] at hx hy
    simp only at hxy
    rw [← Nat.div_add_mod x W, ← Nat.div_add_mod y W, hx.2, hy.2, hxy]

theorem mem_Sf {s : Finset ℕ} {W b x' : ℕ} (hb : b < W) : x' ∈ Sf s W b ↔ W * x' + b ∈ s := by
  constructor
  · intro h
    obtain ⟨x, hx, rfl⟩ := mem_image.1 h
    have hx' := mem_filter.1 hx
    rw [← hx'.2, Nat.div_add_mod]; exact hx'.1
  · intro h
    refine mem_image.2 ⟨W * x' + b, mem_filter.2 ⟨h, ?_⟩, ?_⟩
    · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
    · rw [Nat.mul_add_div (lt_of_le_of_lt (Nat.zero_le b) hb), Nat.div_eq_of_lt hb, add_zero]

theorem Sf_sdiff_win (X : ℝ) (hX : 0 ≤ X) {W b : ℕ} (hW : 0 < W) (hb : b < W) :
    Sf (win X) W b \ win (X / W) ⊆ {⌊X / W⌋₊} := by
  intro x' hx'
  rw [mem_sdiff, mem_Sf hb] at hx'
  obtain ⟨h1, h2⟩ := hx'
  rw [win, mem_Ioc] at h1 h2
  rw [mem_singleton]
  have hWr : (0 : ℝ) < W := by exact_mod_cast hW
  have hbW : (b : ℝ) < W := by exact_mod_cast hb
  have hup : x' ≤ ⌊2 * (X / W)⌋₊ := by
    apply Nat.le_floor
    rw [mul_div_assoc', le_div_iff₀ hWr]
    have h3 : ((W * x' + b : ℕ) : ℝ) ≤ 2 * X :=
      (Nat.cast_le.2 h1.2).trans (Nat.floor_le (by linarith))
    push_cast at h3
    have : (0 : ℝ) ≤ b := Nat.cast_nonneg _
    linarith [mul_comm (x' : ℝ) (W : ℝ)]
  have hlow : ⌊X / W⌋₊ ≤ x' := by
    have : ⌊X / W⌋₊ < x' + 1 := by
      rw [Nat.floor_lt (by positivity), div_lt_iff₀ hWr]
      have h4 : ((⌊X⌋₊ + 1 : ℕ) : ℝ) ≤ ((W * x' + b : ℕ) : ℝ) :=
        Nat.cast_le.2 (Nat.succ_le_of_lt h1.1)
      have h5 := Nat.lt_floor_add_one X
      push_cast at h4 ⊢
      have e : ((x' : ℝ) + 1) * W = W * x' + W := by ring
      linarith
    omega
  by_contra hne
  exact h2 ⟨lt_of_le_of_ne hlow (Ne.symm hne), hup⟩

theorem win_sdiff_Sf (X : ℝ) (hX : 0 ≤ X) {W b : ℕ} (hW : 0 < W) (hb : b < W) :
    win (X / W) \ Sf (win X) W b ⊆ {⌊2 * (X / W)⌋₊} := by
  intro x' hx'
  rw [mem_sdiff, mem_Sf hb] at hx'
  obtain ⟨h1, h2⟩ := hx'
  rw [win, mem_Ioc] at h1 h2
  rw [mem_singleton]
  have hWr : (0 : ℝ) < W := by exact_mod_cast hW
  have hbW : (b : ℝ) < W := by exact_mod_cast hb
  have hlow : ⌊X⌋₊ < W * x' + b := by
    have h3 : X / W < x' := (Nat.floor_lt (by positivity)).1 h1.1
    rw [div_lt_iff₀ hWr] at h3
    have h5 : (⌊X⌋₊ : ℝ) < ((W * x' + b : ℕ) : ℝ) := by
      push_cast
      have := Nat.floor_le hX
      have : (0 : ℝ) ≤ b := Nat.cast_nonneg _
      linarith [mul_comm (x' : ℝ) (W : ℝ)]
    exact_mod_cast h5
  by_contra hne
  have hlt : x' + 1 ≤ ⌊2 * (X / W)⌋₊ := lt_of_le_of_ne h1.2 hne
  apply h2
  refine ⟨hlow, Nat.le_floor ?_⟩
  have h6 : ((x' + 1 : ℕ) : ℝ) ≤ 2 * (X / W) :=
    (Nat.cast_le.2 hlt).trans (Nat.floor_le (by positivity))
  rw [mul_div_assoc', le_div_iff₀ hWr] at h6
  push_cast at h6 ⊢
  have e : ((x' : ℝ) + 1) * W = W * x' + W := by ring
  linarith

theorem abs_sum_Sf_sub_win (X : ℝ) (hX : 0 ≤ X) {W b : ℕ} (hW : 0 < W) (hb : b < W)
    (F : ℕ → ℝ) (B : ℝ) (hB : 0 ≤ B) (hF : ∀ x' ∈ Sf (win X) W b ∪ win (X / W), |F x'| ≤ B) :
    |∑ x' ∈ Sf (win X) W b, F x' - ∑ x' ∈ win (X / W), F x'| ≤ 2 * B := by
  rw [← sum_sdiff_sub_sum_sdiff]
  have hone : ∀ t : Finset ℕ, ∀ a, t ⊆ {a} → t ⊆ Sf (win X) W b ∪ win (X / W) →
      |∑ x ∈ t, F x| ≤ B := by
    intro t a hta hts
    rcases Finset.subset_singleton_iff.1 hta with rfl | rfl
    · simp [hB]
    · rw [sum_singleton]; exact hF a (hts (mem_singleton_self a))
  have h1 := hone _ _ (Sf_sdiff_win X hX hW hb)
    (fun x hx => mem_union_left _ (mem_sdiff.1 hx).1)
  have h2 := hone _ _ (win_sdiff_Sf X hX hW hb)
    (fun x hx => mem_union_right _ (mem_sdiff.1 hx).1)
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

theorem card_win_le (Y : ℝ) (hY : 1 ≤ Y) : ((win Y).card : ℝ) ≤ 2 * Y := by
  rw [win, Nat.card_Ioc]
  have h1 : ⌊Y⌋₊ ≤ ⌊2 * Y⌋₊ := Nat.floor_mono (by linarith)
  rw [Nat.cast_sub h1]
  have := Nat.floor_le (show 0 ≤ 2 * Y by linarith)
  have := Nat.lt_floor_add_one Y
  linarith

theorem abs_avg_le (Y : ℝ) (hY : 1 ≤ Y) (F : ℕ → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hF : ∀ x ∈ win Y, |F x| ≤ B) : |(1 / Y) * ∑ x ∈ win Y, F x| ≤ 2 * B := by
  have hY0 : 0 < Y := by linarith
  rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / Y)]
  have h1 : |∑ x ∈ win Y, F x| ≤ (win Y).card * B :=
    (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hF).trans (by rw [sum_const, nsmul_eq_mul]))
  calc 1 / Y * |∑ x ∈ win Y, F x| ≤ 1 / Y * ((win Y).card * B) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ ≤ 1 / Y * (2 * Y * B) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (card_win_le Y hY) hB) (by positivity)
    _ = 2 * B := by field_simp

/-! ### Counting the exceptional `x` -/

theorem card_PP_le (N : ℕ) : (PP N).card ≤ (Nat.sqrt N + 1) * (Nat.log 2 N + 1) := by
  have hsub : PP N ⊆ ((range (Nat.sqrt N + 1)) ×ˢ (range (Nat.log 2 N + 1))).image
      (fun pa : ℕ × ℕ => pa.1 ^ pa.2) := by
    intro n hn
    obtain ⟨hnN, hpp, hnp⟩ := mem_filter.1 hn
    have hnN' := mem_range.1 hnN
    obtain ⟨p, a, hp, ha, rfl⟩ := (isPrimePow_nat_iff _).1 hpp
    have ha2 : 2 ≤ a := by
      by_contra hc
      have : a = 1 := by omega
      subst this; exact hnp (by simpa using hp)
    refine mem_image.2 ⟨(p, a), mem_product.2 ⟨mem_range.2 ?_, mem_range.2 ?_⟩, rfl⟩
    · have : p ^ 2 ≤ N := (Nat.pow_le_pow_right hp.pos ha2).trans (by omega)
      exact Nat.lt_succ_of_le (Nat.le_sqrt'.2 this)
    · have : 2 ^ a ≤ N := (Nat.pow_le_pow_left hp.two_le a).trans (by omega)
      exact Nat.lt_succ_of_le (Nat.le_log_of_pow_le (by norm_num) this)
  refine (card_le_card hsub).trans (card_image_le.trans ?_)
  rw [card_product, card_range, card_range]

theorem card_PP_real (X : ℝ) (hX : 1 ≤ X) :
    ((PP ⌊4 * X⌋₊).card : ℝ) ≤ 9 * Real.sqrt X * Real.log (4 * X) := by
  have h1 := card_PP_le ⌊4 * X⌋₊
  set N := ⌊4 * X⌋₊ with hNdef
  have hN : (N : ℝ) ≤ 4 * X := Nat.floor_le (by linarith)
  have hL1 := one_le_log4X hX
  have hs1 : 1 ≤ Real.sqrt X := Real.one_le_sqrt.2 hX
  have hsq : (Nat.sqrt N : ℝ) ≤ 2 * Real.sqrt X := by
    calc (Nat.sqrt N : ℝ) ≤ Real.sqrt N := Real.nat_sqrt_le_real_sqrt
      _ ≤ Real.sqrt (4 * X) := Real.sqrt_le_sqrt hN
      _ = 2 * Real.sqrt X := by
          rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)]
  have hlog : (Nat.log 2 N : ℝ) ≤ 2 * Real.log (4 * X) := by
    rcases Nat.eq_zero_or_pos N with h0 | hpos
    · rw [h0]; simp only [Nat.log_zero_right, Nat.cast_zero]; linarith
    · have hp := Nat.pow_log_le_self 2 hpos.ne'
      have h2 : (Nat.log 2 N : ℝ) * Real.log 2 ≤ Real.log (4 * X) := by
        rw [← Real.log_pow]
        calc Real.log ((2 : ℝ) ^ Nat.log 2 N) ≤ Real.log N :=
              Real.log_le_log (by positivity) (by exact_mod_cast hp)
          _ ≤ Real.log (4 * X) := Real.log_le_log (by exact_mod_cast hpos) hN
      have h3 := Real.log_two_gt_d9
      have h4 : 0 ≤ (Nat.log 2 N : ℝ) * (Real.log 2 - 1 / 2) :=
        mul_nonneg (Nat.cast_nonneg _) (by linarith)
      nlinarith
  calc ((PP N).card : ℝ) ≤ (((Nat.sqrt N + 1) * (Nat.log 2 N + 1) : ℕ) : ℝ) := by
        exact_mod_cast h1
    _ = ((Nat.sqrt N : ℝ) + 1) * ((Nat.log 2 N : ℝ) + 1) := by push_cast; ring
    _ ≤ (3 * Real.sqrt X) * (3 * Real.log (4 * X)) :=
        mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    _ = 9 * Real.sqrt X * Real.log (4 * X) := by ring

theorem Eset_subset (k h : ℕ) (X : ℝ) : Eset k h X ⊆ win X := filter_subset _ _

theorem card_Eset_le (k h N : ℕ) (X : ℝ)
    (hN : ∀ x ∈ win X, ∀ j ∈ range (k + 1), x + shift h j ≤ N) :
    (Eset k h X).card ≤ (k + 1) * (PP N).card := by
  have hsub : Eset k h X ⊆ (range (k + 1)).biUnion
      (fun j => (PP N).image (fun n => n - shift h j)) := by
    intro x hx
    obtain ⟨hxw, j, hj, hpp, hnp⟩ := mem_filter.1 hx
    refine mem_biUnion.2 ⟨j, hj, mem_image.2 ⟨x + shift h j, mem_filter.2
      ⟨mem_range.2 (Nat.lt_succ_of_le (hN x hxw j hj)), hpp, hnp⟩, Nat.add_sub_cancel _ _⟩⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  calc ∑ j ∈ range (k + 1), ((PP N).image (fun n => n - shift h j)).card
        ≤ ∑ _j ∈ range (k + 1), (PP N).card := sum_le_sum fun j _ => card_image_le
    _ = (k + 1) * (PP N).card := by rw [sum_const, card_range, smul_eq_mul]

/-! ### Cauchy–Schwarz (real form) and the size of `𝔖_{d,w}` -/

theorem kappa_card (d w r : ℕ) :
    rho w ^ (d + 1) / primorial w * (admSet d w r).card = SdLoc d w r := kappa_mul_card d w r

theorem cs_real (d w r : ℕ) (A : ℕ → ℝ) :
    (rho w ^ (d + 1) / primorial w * ∑ b ∈ admSet d w r, A b) ^ 2 ≤
      SdLoc d w r ^ 2 * (((admSet d w r).card : ℝ)⁻¹ * ∑ b ∈ admSet d w r, A b ^ 2) := by
  rw [← kappa_card d w r]
  set κ := rho w ^ (d + 1) / primorial w
  set B := admSet d w r
  have hCS : (∑ b ∈ B, A b) ^ 2 ≤ (B.card : ℝ) * ∑ b ∈ B, A b ^ 2 := sq_sum_le_card_mul_sum_sq
  by_cases hB : (B.card : ℝ) = 0
  · have : B = ∅ := card_eq_zero.1 (by exact_mod_cast hB)
    simp [this]
  · calc (κ * ∑ b ∈ B, A b) ^ 2 = κ ^ 2 * (∑ b ∈ B, A b) ^ 2 := by ring
      _ ≤ κ ^ 2 * ((B.card : ℝ) * ∑ b ∈ B, A b ^ 2) := mul_le_mul_of_nonneg_left hCS (sq_nonneg _)
      _ = (κ * B.card) ^ 2 * ((B.card : ℝ)⁻¹ * ∑ b ∈ B, A b ^ 2) := by field_simp

theorem card_admSet_le (d w r : ℕ) : (admSet d w r).card ≤ primorial w := by
  unfold admSet; exact (card_filter_le _ _).trans (card_range _).le

theorem SdLoc_bounds (d w r : ℕ) : 0 ≤ SdLoc d w r ∧ SdLoc d w r ≤ rho w ^ (d + 1) := by
  have hW : (0 : ℝ) < primorial w := by exact_mod_cast primorial_pos w
  have hρ0 : 0 < rho w := rho_pos w
  have hc : ((admSet d w r).card : ℝ) ≤ primorial w := by exact_mod_cast card_admSet_le d w r
  rw [← kappa_card]
  constructor
  · positivity
  · calc rho w ^ (d + 1) / primorial w * (admSet d w r).card
          ≤ rho w ^ (d + 1) / primorial w * primorial w :=
          mul_le_mul_of_nonneg_left hc (by positivity)
      _ = rho w ^ (d + 1) := by field_simp

/-! ### The estimate at a single `h` -/

/-- **One `h`.** With `M(h) = κ ∑_{b adm} A_b(m)`: `|T_{d,k} - T_{d,k-1} - M(h)| ≤ E₁` and
`|M(h)| ≤ 2RB`. -/
theorem perh (d k w : ℕ) (hk : 1 ≤ k) (hkd : k ≤ d) (X : ℝ) (hWX : (primorial w : ℝ) ≤ X)
    (h : ℕ) (hshX : ∀ j ∈ range (d + 1), (shift h j : ℝ) ≤ X) :
    |(H4P.HL.Tdk d k w X h - H4P.HL.Tdk d (k - 1) w X h) - Mw d k w X h| ≤ E1w d k w X ∧
      |Mw d k w X h| ≤ 2 * rho w ^ (d + 1) * Bw k X := by
  set W := primorial w with hWdef
  set r := h % W with hr
  set m := h / W with hm
  have hh : W * m + r = h := Nat.div_add_mod h W
  have hW0 : 0 < W := primorial_pos w
  have hWr : (0 : ℝ) < W := by exact_mod_cast hW0
  have hW1 : (1 : ℝ) ≤ W := by exact_mod_cast hW0
  have hX1 : 1 ≤ X := hW1.trans hWX
  have hX0 : 0 < X := by linarith
  set L := Real.log (4 * X) with hLdef
  have hL1 : 1 ≤ L := one_le_log4X hX1
  have hρ0 : 0 < rho w := rho_pos w
  set R := rho w ^ (d + 1) with hRdef
  have hR0 : 0 ≤ R := by positivity
  set B := Bw k X with hBdef
  have hB' : B = 2 * L ^ (k + 1) := rfl
  have hB0 : 0 ≤ B := by rw [hB']; have : 0 ≤ L := by linarith
                         positivity
  set X' := X / W with hX'
  have hX'1 : 1 ≤ X' := by rw [hX', le_div_iff₀ hWr]; linarith
  -- the summand is bounded by `B` wherever `W x' + b ≤ 3X`
  have hsummB : ∀ b < W, ∀ x' : ℕ, (W : ℝ) * x' + b ≤ 3 * X → |summ k w b r m x'| ≤ B := by
    intro b hb x' hx'
    rw [hB']
    apply abs_summ_le k w b r m x' L hL1
    intro j hj
    apply LamT_bounds hX1
    rw [← x_shift_split, hh]
    have := hshX j (mem_range.2 (by have := mem_range.1 hj; omega))
    push_cast; linarith
  have hwinX' : ∀ b < W, ∀ x' ∈ win X', (W : ℝ) * x' + b ≤ 3 * X := by
    intro b hb x' hx'
    have h1 : (x' : ℝ) ≤ 2 * X' :=
      (Nat.cast_le.2 (mem_Ioc.1 hx').2).trans (Nat.floor_le (by positivity))
    rw [hX', mul_div_assoc', le_div_iff₀ hWr] at h1
    have : (b : ℝ) < W := by exact_mod_cast hb
    linarith [mul_comm (x' : ℝ) (W : ℝ)]
  have hwinSf : ∀ b < W, ∀ x' ∈ Sf (win X) W b, (W : ℝ) * x' + b ≤ 3 * X := by
    intro b hb x' hx'
    have h1 := (mem_Sf hb).1 hx'
    have h2 : ((W * x' + b : ℕ) : ℝ) ≤ 2 * X :=
      (Nat.cast_le.2 (mem_Ioc.1 h1).2).trans (Nat.floor_le (by linarith))
    push_cast at h2; linarith
  have hA : ∀ b < W, |Aavg k w X b r m| ≤ 2 * B := by
    intro b hb
    exact abs_avg_le X' hX'1 _ B hB0 fun x' hx' => hsummB b hb x' (hwinX' b hb x' hx')
  -- bound on `M`
  have hMb : |Mw d k w X h| ≤ 2 * R * B := by
    unfold Mw
    rw [← hr, ← hm, abs_mul, abs_of_nonneg (by positivity : 0 ≤ R / W)]
    have h1 : |∑ b ∈ admSet d w r, Aavg k w X b r m| ≤ (admSet d w r).card * (2 * B) := by
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun b hb => hA b ?_).trans ?_)
      · exact mem_range.1 (mem_filter.1 hb).1
      · rw [sum_const, nsmul_eq_mul]
    have h2 : ((admSet d w r).card : ℝ) ≤ W := by exact_mod_cast card_admSet_le d w r
    calc R / W * |∑ b ∈ admSet d w r, Aavg k w X b r m| ≤ R / W * ((admSet d w r).card * (2 * B)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ R / W * (W * (2 * B)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 (by positivity)) (by positivity)
      _ = 2 * R * B := by field_simp
  refine ⟨?_, hMb⟩
  -- the decomposition of `T_{d,k} - T_{d,k-1}`
  have hD := Tdk_sub d k w hk hkd X h
  have hxwin : ∀ x ∈ win X, ∀ j ∈ range (d + 1), ((x + shift h j : ℕ) : ℝ) ≤ 4 * X := by
    intro x hx j hj
    have h1 : (x : ℝ) ≤ 2 * X := (Nat.cast_le.2 (mem_Ioc.1 hx).2).trans (Nat.floor_le (by linarith))
    have := hshX j hj
    push_cast; linarith
  have hzero : ∀ x ∈ win X, x ∉ Eset k h X → Gf vM d k w h x - Gf vMp d k w h x = 0 := by
    intro x hx hnot
    have hj : ∀ j ∈ range (k + 1), vM (x + shift h j) = vMp (x + shift h j) := by
      intro j hj
      exact vM_eq_vMp fun hc => hnot (mem_filter.2 ⟨hx, j, hj, hc⟩)
    rw [Gf_congr vM vMp d k w h x hj, sub_self]
  have hsplit1 : ∑ x ∈ win X, Gf vM d k w h x =
      ∑ x ∈ Eset k h X, (Gf vM d k w h x - Gf vMp d k w h x) + ∑ x ∈ win X, Gf vMp d k w h x := by
    rw [sum_subset (Eset_subset k h X) hzero, ← sum_add_distrib]
    exact sum_congr rfl fun x _ => (sub_add_cancel _ _).symm
  have hG' : ∑ x ∈ win X, Gf vMp d k w h x =
      R * ∑ b ∈ admSet d w r, ∑ x' ∈ Sf (win X) W b, summ k w b r m x' := by
    rw [sum_fiber (win X) W hW0]
    have hcl : ∀ b ∈ range W, ∑ x' ∈ Sf (win X) W b, Gf vMp d k w h (W * x' + b) =
        if b ∈ admSet d w r then R * ∑ x' ∈ Sf (win X) W b, summ k w b r m x' else 0 := by
      intro b hb
      have hb' := mem_range.1 hb
      rw [sum_congr rfl fun x' hx' =>
        Gf_class d k w hkd hWX b r x' m h hh hb' ((mem_Sf hb').1 hx')]
      split_ifs
      · rw [mul_sum]
      · simp
    rw [sum_congr rfl hcl, sum_ite_mem,
      inter_eq_right.2 (show admSet d w r ⊆ range W from filter_subset _ _), mul_sum]
  have hM : Mw d k w X h = (1 / X) * (R * ∑ b ∈ admSet d w r, ∑ x' ∈ win X', summ k w b r m x') := by
    unfold Mw Aavg
    rw [← hWdef, ← hr, ← hm, ← hRdef, ← hX', ← mul_sum]
    field_simp
    rw [hX']; field_simp; try ring
  have hdiff : (H4P.HL.Tdk d k w X h - H4P.HL.Tdk d (k - 1) w X h) - Mw d k w X h =
      (1 / X) * (∑ x ∈ Eset k h X, (Gf vM d k w h x - Gf vMp d k w h x) +
        R * ∑ b ∈ admSet d w r,
          (∑ x' ∈ Sf (win X) W b, summ k w b r m x' - ∑ x' ∈ win X', summ k w b r m x')) := by
    rw [hD, hsplit1, hG', hM, sum_sub_distrib, sum_sub_distrib]; ring
  -- the exceptional set
  have hEc : ((Eset k h X).card : ℝ) ≤ (k + 1) * (9 * Real.sqrt X * L) := by
    have h1 := card_Eset_le k h ⌊4 * X⌋₊ X fun x hx j hj => Nat.le_floor (by
      have := hxwin x hx j (mem_range.2 (by have := mem_range.1 hj; omega))
      exact_mod_cast this)
    have h2 := card_PP_real X hX1
    calc ((Eset k h X).card : ℝ) ≤ (((k + 1) * (PP ⌊4 * X⌋₊).card : ℕ) : ℝ) := by exact_mod_cast h1
      _ = ((k : ℝ) + 1) * (PP ⌊4 * X⌋₊).card := by push_cast; ring
      _ ≤ (k + 1) * (9 * Real.sqrt X * L) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
  have hE : |∑ x ∈ Eset k h X, (Gf vM d k w h x - Gf vMp d k w h x)| ≤
      (Eset k h X).card * (2 * (R * B)) := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun x hx => ?_).trans
      (by rw [sum_const, nsmul_eq_mul]))
    have hx' := Eset_subset k h X hx
    have g1 := abs_Gf_le vM d k w h x hkd L hL1 fun j hj => vM_bounds hX1 (hxwin x hx' j hj)
    have g2 := abs_Gf_le vMp d k w h x hkd L hL1 fun j hj => vMp_bounds hX1 (hxwin x hx' j hj)
    rw [← hB'] at g1 g2
    calc |Gf vM d k w h x - Gf vMp d k w h x| ≤ |Gf vM d k w h x| + |Gf vMp d k w h x| :=
          abs_sub _ _
      _ ≤ 2 * (R * B) := by linarith
  have hS : |R * ∑ b ∈ admSet d w r,
      (∑ x' ∈ Sf (win X) W b, summ k w b r m x' - ∑ x' ∈ win X', summ k w b r m x')| ≤
      R * (W * (2 * B)) := by
    rw [abs_mul, abs_of_nonneg hR0]
    refine mul_le_mul_of_nonneg_left ?_ hR0
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have h1 : ∀ b ∈ admSet d w r, |∑ x' ∈ Sf (win X) W b, summ k w b r m x' -
        ∑ x' ∈ win X', summ k w b r m x'| ≤ 2 * B := by
      intro b hb
      have hb' := mem_range.1 (mem_filter.1 hb).1
      refine abs_sum_Sf_sub_win X hX0.le hW0 hb' _ B hB0 fun x' hx' => ?_
      rcases mem_union.1 hx' with hx'' | hx''
      · exact hsummB b hb' x' (hwinSf b hb' x' hx'')
      · exact hsummB b hb' x' (hwinX' b hb' x' hx'')
    refine (sum_le_sum h1).trans ?_
    rw [sum_const, nsmul_eq_mul]
    have h2 : ((admSet d w r).card : ℝ) ≤ W := by exact_mod_cast card_admSet_le d w r
    exact mul_le_mul_of_nonneg_right h2 (by positivity)
  -- assemble
  set s := Real.sqrt X with hs
  have hs1 : 1 ≤ s := Real.one_le_sqrt.2 hX1
  have hs0 : 0 < s := by linarith
  have hXs : X = s * s := (Real.mul_self_sqrt hX0.le).symm
  set Ec : ℝ := ((Eset k h X).card : ℝ) with hEcdef
  have hfrac : (Ec + W) / X ≤ (9 * ((k : ℝ) + 1) + W) * L / s := by
    rw [div_le_div_iff₀ hX0 hs0]
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    calc (Ec + W) * s ≤ ((k + 1) * (9 * s * L) + W) * s := by gcongr
      _ = 9 * ((k : ℝ) + 1) * L * (s * s) + W * s := by ring
      _ ≤ 9 * ((k : ℝ) + 1) * L * (s * s) + W * (L * (s * s)) := by
          gcongr; nlinarith
      _ = (9 * ((k : ℝ) + 1) + W) * L * X := by rw [hXs]; ring
  rw [hdiff, abs_mul, abs_of_pos (by positivity : 0 < 1 / X)]
  calc 1 / X * |∑ x ∈ Eset k h X, (Gf vM d k w h x - Gf vMp d k w h x) +
        R * ∑ b ∈ admSet d w r,
          (∑ x' ∈ Sf (win X) W b, summ k w b r m x' - ∑ x' ∈ win X', summ k w b r m x')|
      ≤ 1 / X * (Ec * (2 * (R * B)) + R * (W * (2 * B))) :=
        mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hE hS)) (by positivity)
    _ = 2 * R * B * ((Ec + W) / X) := by ring
    _ ≤ 2 * R * B * ((9 * ((k : ℝ) + 1) + W) * L / s) :=
        mul_le_mul_of_nonneg_left hfrac (by positivity)
    _ = E1w d k w X := by
        unfold E1w; rw [hB']; ring

/-! ### Averaging over `h` -/

theorem sum_reindex_le (W H : ℕ) (hW : 0 < W) (Q : ℕ → ℕ → ℝ) (hQ : ∀ r m, 0 ≤ Q r m) :
    ∑ h ∈ (Icc 1 H).filter (fun h => ¬ h < W), Q (h % W) (h / W) ≤
      ∑ r ∈ range W, ∑ m ∈ range (H / W), Q r (m + 1) := by
  set S := (Icc 1 H).filter (fun h => ¬ h < W)
  have hS : ∀ h ∈ S, 1 ≤ h / W ∧ h / W ≤ H / W := by
    intro h hh
    obtain ⟨h1, h2⟩ := mem_filter.1 hh
    exact ⟨(Nat.div_pos (by omega) hW), Nat.div_le_div_right (mem_Icc.1 h1).2⟩
  have hinj : ∀ x ∈ S, ∀ y ∈ S, (x % W, x / W - 1) = (y % W, y / W - 1) → x = y := by
    intro x hx y hy hxy
    obtain ⟨h1, h2⟩ := Prod.mk.inj hxy
    have hx1 := (hS x hx).1; have hy1 := (hS y hy).1
    have h3 : x / W = y / W := by omega
    rw [← Nat.div_add_mod x W, ← Nat.div_add_mod y W, h1, h3]
  calc ∑ h ∈ S, Q (h % W) (h / W)
      = ∑ h ∈ S, (fun p : ℕ × ℕ => Q p.1 (p.2 + 1)) (h % W, h / W - 1) := by
        refine sum_congr rfl fun h hh => ?_
        have := (hS h hh).1
        simp only
        congr 1; omega
    _ = ∑ p ∈ S.image (fun h => (h % W, h / W - 1)), Q p.1 (p.2 + 1) :=
        (sum_image (f := fun p : ℕ × ℕ => Q p.1 (p.2 + 1)) hinj).symm
    _ ≤ ∑ p ∈ range W ×ˢ range (H / W), Q p.1 (p.2 + 1) := by
        refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => hQ _ _
        intro p hp
        obtain ⟨h, hh, rfl⟩ := mem_image.1 hp
        have := hS h hh
        exact mem_product.2 ⟨mem_range.2 (Nat.mod_lt h hW), mem_range.2 (by omega)⟩
    _ = ∑ r ∈ range W, ∑ m ∈ range (H / W), Q r (m + 1) := sum_product _ _ _

theorem Vk_eq (k w : ℕ) (X : ℝ) (H b r : ℕ) (hH : 1 ≤ H) :
    (1 / (primorial w : ℝ)) * Vk k w X H b r =
      (1 / (H : ℝ)) * ∑ m ∈ range (H / primorial w), Aavg k w X b r (m + 1) ^ 2 := by
  unfold Vk
  rw [Nat.floor_div_eq_div]
  have hW : (primorial w : ℝ) ≠ 0 := by exact_mod_cast (primorial_pos w).ne'
  have hH' : (H : ℝ) ≠ 0 := by exact_mod_cast (show H ≠ 0 by omega)
  field_simp

theorem sum_Qw (d k w : ℕ) (X : ℝ) (H r : ℕ) (hH : 1 ≤ H) :
    (1 / (H : ℝ)) * ∑ m ∈ range (H / primorial w), Qw d k w X r (m + 1) =
      SdLoc d w r ^ 2 * (((admSet d w r).card : ℝ)⁻¹ *
        ∑ b ∈ admSet d w r, (1 / (primorial w : ℝ)) * Vk k w X H b r) := by
  have e1 : ∑ m ∈ range (H / primorial w), Qw d k w X r (m + 1) =
      SdLoc d w r ^ 2 * (((admSet d w r).card : ℝ)⁻¹ *
        ∑ b ∈ admSet d w r, ∑ m ∈ range (H / primorial w), Aavg k w X b r (m + 1) ^ 2) := by
    simp only [Qw]; rw [← mul_sum, ← mul_sum, sum_comm]
  rw [e1]
  simp only [Vk_eq k w X H _ r hH]
  rw [← mul_sum (s := admSet d w r)]
  ring

/-- **The `W`-trick reduction inequality (v3 lines 289–297), with explicit error.** -/
theorem wtrick_reduction (d k w : ℕ) (hk : 1 ≤ k) (hkd : k ≤ d) (X : ℝ) (H : ℕ)
    (hWX : (primorial w : ℝ) ≤ X) (hH : 1 ≤ H) (hHX : (H : ℝ) ^ d ≤ X)
    (Vmax : ℕ → ℝ) (hV : ∀ r < primorial w, ∀ b ∈ admSet d w r, Vk k w X H b r ≤ Vmax r) :
    (1 / (H : ℝ)) * ∑ h ∈ Icc 1 H, (H4P.HL.Tdk d k w X h - H4P.HL.Tdk d (k - 1) w X h) ^ 2 ≤
      (1 / (primorial w : ℝ)) * ∑ r ∈ range (primorial w), SdLoc d w r ^ 2 * Vmax r +
        errW d k w X H := by
  set W := primorial w with hWdef
  have hW0 : 0 < W := primorial_pos w
  have hWr : (0 : ℝ) < W := by exact_mod_cast hW0
  have hW1 : (1 : ℝ) ≤ W := by exact_mod_cast hW0
  have hX1 : 1 ≤ X := hW1.trans hWX
  have hX0 : 0 < X := by linarith
  have hHr : (0 : ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  have hρ0 : 0 < rho w := rho_pos w
  set R := rho w ^ (d + 1) with hRdef
  set B := Bw k X with hBdef
  have hL0 : 0 ≤ Real.log (4 * X) := by linarith [one_le_log4X hX1]
  have hB0 : 0 ≤ B := by rw [hBdef, Bw]; positivity
  set E1 := E1w d k w X with hE1def
  have hE10 : 0 ≤ E1 := by rw [hE1def, E1w]; positivity
  set D : ℕ → ℝ := fun h => H4P.HL.Tdk d k w X h - H4P.HL.Tdk d (k - 1) w X h with hDdef
  -- shifts are at most `X`
  have hsh : ∀ h ∈ Icc 1 H, ∀ j ∈ range (d + 1), (shift h j : ℝ) ≤ X := by
    intro h hh j hj
    have h1 := (mem_Icc.1 hh).1; have h2 := (mem_Icc.1 hh).2
    have hj' := mem_range.1 hj
    unfold shift; split_ifs
    · simp only [Nat.cast_zero]; linarith
    · push_cast
      calc (h : ℝ) ^ j ≤ (h : ℝ) ^ d := pow_le_pow_right₀ (by exact_mod_cast h1) (by omega)
        _ ≤ (H : ℝ) ^ d := pow_le_pow_left₀ (by positivity) (by exact_mod_cast h2) d
        _ ≤ X := hHX
  -- pointwise
  have hpt : ∀ h ∈ Icc 1 H, D h ^ 2 ≤ Mw d k w X h ^ 2 + E1 * (4 * R * B + E1) := by
    intro h hh
    obtain ⟨h1, h2⟩ := perh d k w hk hkd X hWX h (hsh h hh)
    have h3 : |D h| ≤ |Mw d k w X h| + E1 := by
      have := abs_sub_abs_le_abs_sub (D h) (Mw d k w X h)
      linarith
    have h4 : 0 ≤ |Mw d k w X h| := abs_nonneg _
    calc D h ^ 2 = |D h| ^ 2 := (sq_abs _).symm
      _ ≤ (|Mw d k w X h| + E1) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h3 2
      _ = |Mw d k w X h| ^ 2 + 2 * |Mw d k w X h| * E1 + E1 ^ 2 := by ring
      _ ≤ Mw d k w X h ^ 2 + E1 * (4 * R * B + E1) := by
          rw [sq_abs]; nlinarith
  have hsum1 : ∑ h ∈ Icc 1 H, D h ^ 2 ≤
      ∑ h ∈ Icc 1 H, Mw d k w X h ^ 2 + H * (E1 * (4 * R * B + E1)) := by
    refine (sum_le_sum hpt).trans (le_of_eq ?_)
    rw [sum_add_distrib, sum_const, Nat.card_Icc, nsmul_eq_mul]
    simp
  -- the small `h < W`
  have hsmall : ∑ h ∈ (Icc 1 H).filter (fun h => h < W), Mw d k w X h ^ 2 ≤
      W * (2 * R * B) ^ 2 := by
    have hb : ∀ h ∈ (Icc 1 H).filter (fun h => h < W), Mw d k w X h ^ 2 ≤ (2 * R * B) ^ 2 := by
      intro h hh
      have := (perh d k w hk hkd X hWX h (hsh h (mem_filter.1 hh).1)).2
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) this 2
    refine (sum_le_sum hb).trans ?_
    rw [sum_const, nsmul_eq_mul]
    have hc : ((Icc 1 H).filter (fun h => h < W)).card ≤ W :=
      (card_le_card fun h hh => mem_range.2 (mem_filter.1 hh).2).trans (card_range W).le
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (sq_nonneg _)
  -- the large `h ≥ W`
  have hQ0 : ∀ r m, 0 ≤ Qw d k w X r m := fun r m => by
    unfold Qw
    exact mul_nonneg (sq_nonneg _) (mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))
      (sum_nonneg fun _ _ => sq_nonneg _))
  have hlarge : ∑ h ∈ (Icc 1 H).filter (fun h => ¬ h < W), Mw d k w X h ^ 2 ≤
      ∑ r ∈ range W, ∑ m ∈ range (H / W), Qw d k w X r (m + 1) := by
    refine le_trans (sum_le_sum fun h _ => ?_) (sum_reindex_le W H hW0 (Qw d k w X) hQ0)
    unfold Mw Qw
    exact cs_real d w (h % W) _
  have hQV : (1 / (H : ℝ)) * ∑ r ∈ range W, ∑ m ∈ range (H / W), Qw d k w X r (m + 1) ≤
      (1 / (W : ℝ)) * ∑ r ∈ range W, SdLoc d w r ^ 2 * Vmax r := by
    rw [mul_sum, mul_sum]
    refine sum_le_sum fun r hr => ?_
    rw [sum_Qw d k w X H r hH]
    by_cases hc : admSet d w r = ∅
    · have : SdLoc d w r = 0 := by rw [← kappa_card, hc]; simp
      simp [this]
    · have hcard : (0 : ℝ) < (admSet d w r).card := by
        exact_mod_cast card_pos.2 (ne_empty_iff_nonempty.1 hc)
      have h1 : ((admSet d w r).card : ℝ)⁻¹ *
          ∑ b ∈ admSet d w r, (1 / (W : ℝ)) * Vk k w X H b r ≤ (1 / (W : ℝ)) * Vmax r := by
        calc ((admSet d w r).card : ℝ)⁻¹ * ∑ b ∈ admSet d w r, (1 / (W : ℝ)) * Vk k w X H b r
            ≤ ((admSet d w r).card : ℝ)⁻¹ * ∑ b ∈ admSet d w r, (1 / (W : ℝ)) * Vmax r := by
              refine mul_le_mul_of_nonneg_left (sum_le_sum fun b hb => ?_) (by positivity)
              exact mul_le_mul_of_nonneg_left (hV r (mem_range.1 hr) b hb) (by positivity)
          _ = (1 / (W : ℝ)) * Vmax r := by
              rw [sum_const, nsmul_eq_mul]; field_simp
      calc SdLoc d w r ^ 2 * (((admSet d w r).card : ℝ)⁻¹ *
            ∑ b ∈ admSet d w r, (1 / (W : ℝ)) * Vk k w X H b r)
          ≤ SdLoc d w r ^ 2 * ((1 / (W : ℝ)) * Vmax r) :=
            mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
        _ = 1 / (W : ℝ) * (SdLoc d w r ^ 2 * Vmax r) := by ring
  -- assemble
  have hsplitM := (sum_filter_add_sum_filter_not (Icc 1 H) (fun h => h < W)
    (fun h => Mw d k w X h ^ 2)).symm
  calc (1 / (H : ℝ)) * ∑ h ∈ Icc 1 H, D h ^ 2
      ≤ (1 / (H : ℝ)) * (W * (2 * R * B) ^ 2 +
          ∑ r ∈ range W, ∑ m ∈ range (H / W), Qw d k w X r (m + 1) +
          H * (E1 * (4 * R * B + E1))) := by
        refine mul_le_mul_of_nonneg_left (hsum1.trans ?_) (by positivity)
        rw [hsplitM]; linarith
    _ = W * (2 * R * B) ^ 2 / H +
          (1 / (H : ℝ)) * ∑ r ∈ range W, ∑ m ∈ range (H / W), Qw d k w X r (m + 1) +
          E1 * (4 * R * B + E1) := by field_simp
    _ ≤ W * (2 * R * B) ^ 2 / H + (1 / (W : ℝ)) * ∑ r ∈ range W, SdLoc d w r ^ 2 * Vmax r +
          E1 * (4 * R * B + E1) := by linarith
    _ = (1 / (W : ℝ)) * ∑ r ∈ range W, SdLoc d w r ^ 2 * Vmax r + errW d k w X H := by
        unfold errW; ring

/-! ### The error is `o(1)` in the paper's regime -/

theorem tendsto_log_div_rpow (a : ℕ) {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto (fun X : ℝ => Real.log (4 * X) ^ a / X ^ c) Filter.atTop (nhds 0) := by
  have h1 := (isLittleO_log_rpow_rpow_atTop (a : ℝ) hc).tendsto_div_nhds_zero
  have h4 : Filter.Tendsto (fun X : ℝ => 4 * X) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop' (by norm_num) Filter.tendsto_id
  have h2 := (h1.comp h4).const_mul ((4 : ℝ) ^ c)
  rw [mul_zero] at h2
  refine h2.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop 0] with X hX
  simp only [Function.comp]
  rw [Real.rpow_natCast, Real.mul_rpow (by norm_num) hX.le]
  have : (0 : ℝ) < 4 ^ c := by positivity
  have : (0 : ℝ) < X ^ c := Real.rpow_pos_of_pos hX c
  field_simp

/-- `H = ⌊X^{1/d}⌋` satisfies the hypotheses `H ≥ 1`, `H^d ≤ X` of `wtrick_reduction`. -/
theorem H_hyps (d : ℕ) (hd : 1 ≤ d) (X : ℝ) (hX : 1 ≤ X) :
    1 ≤ ⌊X ^ ((d : ℝ)⁻¹)⌋₊ ∧ (⌊X ^ ((d : ℝ)⁻¹)⌋₊ : ℝ) ^ d ≤ X := by
  have hy : 1 ≤ X ^ ((d : ℝ)⁻¹) := Real.one_le_rpow hX (by positivity)
  refine ⟨Nat.le_floor (by exact_mod_cast hy), ?_⟩
  calc (⌊X ^ ((d : ℝ)⁻¹)⌋₊ : ℝ) ^ d ≤ (X ^ ((d : ℝ)⁻¹)) ^ d :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (by linarith)) d
    _ = X := Real.rpow_inv_natCast_pow (by linarith) (by omega)

/-- **The error is `o(1)`:** for fixed `d ≥ 1`, `k`, `w`, `errW d k w X ⌊X^{1/d}⌋ → 0` as `X → ∞`. -/
theorem errW_tendsto (d k w : ℕ) (hd : 1 ≤ d) :
    Filter.Tendsto (fun X : ℝ => errW d k w X ⌊X ^ ((d : ℝ)⁻¹)⌋₊) Filter.atTop (nhds 0) := by
  set R := rho w ^ (d + 1)
  set W : ℝ := (primorial w : ℝ)
  set C := 4 * R * (9 * ((k : ℝ) + 1) + W)
  have hc : (0 : ℝ) < (d : ℝ)⁻¹ := by positivity
  -- the `1/H` term
  have hT1 : Filter.Tendsto (fun X : ℝ => 4 * W * R ^ 2 * Bw k X ^ 2 / ⌊X ^ ((d : ℝ)⁻¹)⌋₊)
      Filter.atTop (nhds 0) := by
    have hup := (tendsto_log_div_rpow (2 * k + 2) hc).const_mul (2 * (16 * W * R ^ 2))
    rw [mul_zero] at hup
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with X hX
      have := one_le_log4X hX
      unfold Bw; positivity
    · filter_upwards [Filter.eventually_ge_atTop 1] with X hX
      have hy : 1 ≤ X ^ ((d : ℝ)⁻¹) := Real.one_le_rpow hX (by positivity)
      set y := X ^ ((d : ℝ)⁻¹)
      have hHy : y / 2 ≤ (⌊y⌋₊ : ℝ) := by
        have h1 := Nat.lt_floor_add_one y
        have h2 : (1 : ℝ) ≤ ⌊y⌋₊ := by exact_mod_cast Nat.le_floor (by exact_mod_cast hy)
        linarith
      have hL := one_le_log4X hX
      have hnum : 0 ≤ 4 * W * R ^ 2 * Bw k X ^ 2 := by unfold Bw; positivity
      calc 4 * W * R ^ 2 * Bw k X ^ 2 / ⌊y⌋₊ ≤ 4 * W * R ^ 2 * Bw k X ^ 2 / (y / 2) :=
            div_le_div_of_nonneg_left hnum (by positivity) hHy
        _ = 2 * (16 * W * R ^ 2) * (Real.log (4 * X) ^ (2 * k + 2) / y) := by
            unfold Bw; field_simp; ring
  -- `E₁` and `B E₁`
  have hE1 : Filter.Tendsto (fun X : ℝ => E1w d k w X) Filter.atTop (nhds 0) := by
    have := (tendsto_log_div_rpow (k + 2) (by norm_num : (0 : ℝ) < 1 / 2)).const_mul C
    rw [mul_zero] at this
    refine this.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop 0] with X hX
    unfold E1w; rw [Real.sqrt_eq_rpow]; ring
  have hBE : Filter.Tendsto (fun X : ℝ => Bw k X * E1w d k w X) Filter.atTop (nhds 0) := by
    have := (tendsto_log_div_rpow (2 * k + 3) (by norm_num : (0 : ℝ) < 1 / 2)).const_mul (2 * C)
    rw [mul_zero] at this
    refine this.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop 0] with X hX
    unfold E1w Bw; rw [Real.sqrt_eq_rpow]; ring
  have hsum := (hT1.add (hBE.const_mul (4 * R))).add (hE1.mul hE1)
  simp only [mul_zero, add_zero] at hsum
  refine hsum.congr' (Filter.Eventually.of_forall fun X => ?_)
  unfold errW; ring

end H4P.HL2a

#print axioms H4P.HL2a.Gf_class
#print axioms H4P.HL2a.card_PP_real
#print axioms H4P.HL2a.perh
#print axioms H4P.HL2a.wtrick_reduction
#print axioms H4P.HL2a.H_hyps
#print axioms H4P.HL2a.errW_tendsto
