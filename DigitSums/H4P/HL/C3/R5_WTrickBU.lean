import DigitSums.H4P.HL.C3.R5_WTrick

/-!
# R5 (bottom-up) — the `W`-trick as `sec:bottom-up` uses it, with `w = w(X)`

Paper: `notes/duet/out/lean-h4c/final-papers/v7.1/H4-final-v7.1.tex`, lines 505–520:

> Define the bottom-up intermediate counts
> `S_{d,k}(X;h) = X^{-1} ∑_{X<x≤2X} Λ(x) (∏_{j=1}^{k-1} Λ_W(x+h^j)) (∏_{j=k}^{d} Λ(x+h^j))`
> `(1 ≤ k ≤ d+1)`. […] Fix `k ∈ {1,…,d}`. Splitting `x = Wx' + b` and `h = Wm + r`
> (`0 ≤ b < W`, `1 ≤ r ≤ W`, discarding `m = 0` at cost `O_d(W (log log X)^{O_d(1)}/H) = o(1)` and
> prime powers at cost `O_d(X^{-1/2} L^{d+1} W^d) = o(1)`) and applying Cauchy–Schwarz over
> admissible `b mod W` (using `W^{-1} ∑_{r=1}^{W} 𝔖_{d,w}(r)² ≪_d 1`) reduces the goal to showing
> `max_{(b,r) adm} Ṽ^bu_k(X;b,r,w) = o_{d,η}(1)`, where `X' = X/W`, `H' = ⌊H/W⌋`, `C_d = 2^{d+1}`,
> `f(n) = (Λ̃_k(n) - 1) 1_{(X', C_d X']}(n)`, `P_j(m) = ((Wm+r)^j - r^j)/W`, and
> `Ṽ^bu_k = H'⁻¹ ∑_{m=1}^{H'} |X'⁻¹ ∑_{x'∈(X',2X']} Λ̃_0(x') f(x'+P_k(m)) ∏_{j=k+1}^{d} Λ̃_j(x'+P_j(m))|²`.

This is the same `W`-trick as l.300–328 (node R5, `R5_WTrick`) with a different slot pattern
(slot `0` and slots `k+1..d` carry `Λ`, slots `1..k-1` carry `Λ_W`, slot `k` carries `Λ - Λ_W`),
and with `w = w(X)`. We re-prove Duet A's per-`h` estimate for this pattern.

## Main results
* `SdkBU` — `S_{d,k}` (same body as `R4_Telescope.Sdk`; kept separate to avoid a name clash).
* `Vbu` — `Ṽ^bu_k(X;b,r,w)` exactly as printed (with the indicator `1_{(X', C_d X']}` and the
  normaliser `H' = ⌊H/W⌋`).
* `wtrickBU_display` — for `1 ≤ k ≤ d`, `W ≤ X`, `1 ≤ H`, `H^d ≤ X`, `W ≤ H`:
  `H⁻¹ ∑_{h≤H} |S_{d,k} - S_{d,k+1}|² ≤ W⁻¹ ∑_{r=1}^{W} 𝔖_{d,w}(r)² max_{b adm} Ṽ^bu_k + errW d d w X H`.
* `wtrickBU_to_goal` — `… ≤ C_d · max_{(b,r) adm, 1≤r≤W} Ṽ^bu_k + errW d d w X H`.
* `stepBU_of_Vbu_goal` — with `W(X) ≤ log 4X` (implied by the paper's `W ≤ (log log X)^{1/100}`):
  if `max_{(b,r)} Ṽ^bu_k(X;b,r,w(X)) ≤ ε` for all large `X` uniformly in integers
  `X^η ≤ H ≤ X^{1/d}`, then the same holds for `H⁻¹∑_h |S_{d,k} - S_{d,k+1}|²`, which is the
  hypothesis `hstep` of `R4_Telescope.bottomUp_reduction` (`UnifL2Small`, restated as `UnifL2SmallBU`
  with the identical body).
-/

open Finset Filter Topology

namespace H4P.HL.C3.R5BU

open H4P.SpecHL H4P.HL2a H4P.HL.C3

/-! ### Definitions -/

/-- **l.505–510.** `S_{d,k}(X;h) = X^{-1} ∑_{X<x≤2X} Λ(x) (∏_{j=1}^{k-1} Λ_W(x+h^j))
(∏_{j=k}^{d} Λ(x+h^j))` (same body as `H4P.HL.C3.Sdk` of `R4_Telescope`). -/
noncomputable def SdkBU (d k w : ℕ) (X : ℝ) (h : ℕ) : ℝ :=
  (1 / X) * ∑ x ∈ win X, vM x * (∏ j ∈ Ico 1 k, LambdaW w (x + shift h j)) *
    ∏ j ∈ Icc k d, vM (x + shift h j)

/-- `G(x) = v(x) ∏_{1≤j<k} Λ_W(x+h^j) · (v(x+h^k) - Λ_W(x+h^k)) · ∏_{k<j≤d} v(x+h^j)`. -/
noncomputable def GfB (vf : ℕ → ℝ) (d k w h x : ℕ) : ℝ :=
  vf x * (∏ j ∈ Ico 1 k, LambdaW w (x + shift h j)) *
    (vf (x + shift h k) - LambdaW w (x + shift h k)) * ∏ j ∈ Ioc k d, vf (x + shift h j)

/-- The summand `Λ̃_0(x') (Λ̃_k(x'+P_k(m)) - 1) ∏_{k<j≤d} Λ̃_j(x'+P_j(m))` (no indicator). -/
noncomputable def summB (d k w b r m x' : ℕ) : ℝ :=
  LamT w b x' * (LamT w (b + shift r k) (x' + PN (primorial w) r k m) - 1) *
    ∏ j ∈ Ioc k d, LamT w (b + shift r j) (x' + PN (primorial w) r j m)

/-- `X'⁻¹ ∑_{x' ∈ (X', 2X']} summand`. -/
noncomputable def AavgB (d k w : ℕ) (X : ℝ) (b r m : ℕ) : ℝ :=
  (1 / (X / primorial w)) * ∑ x' ∈ win (X / primorial w), summB d k w b r m x'

/-- The working form of `Ṽ^bu`: normaliser `H/W`, no indicator. -/
noncomputable def VkB (d k w : ℕ) (X : ℝ) (H b r : ℕ) : ℝ :=
  (1 / ((H : ℝ) / primorial w)) * ∑ m ∈ range (H / primorial w), AavgB d k w X b r (m + 1) ^ 2

/-- `r(h) = ((h - 1) mod W) + 1 ∈ [1, W]` and `m(h) = ⌊(h-1)/W⌋`, so `h = W m(h) + r(h)`. -/
def rB (W h : ℕ) : ℕ := (h - 1) % W + 1
def mB (W h : ℕ) : ℕ := (h - 1) / W

/-- The main term at `h`: `κ ∑_{b adm} A_b(m)`, `κ = (W/φ(W))^{d+1}/W`. -/
noncomputable def MB (d k w : ℕ) (X : ℝ) (h : ℕ) : ℝ :=
  rho w ^ (d + 1) / primorial w *
    ∑ b ∈ admSet d w (rB (primorial w) h), AavgB d k w X b (rB (primorial w) h) (mB (primorial w) h)

noncomputable def QB (d k w : ℕ) (X : ℝ) (r m : ℕ) : ℝ :=
  SdLoc d w r ^ 2 * (((admSet d w r).card : ℝ)⁻¹ * ∑ b ∈ admSet d w r, AavgB d k w X b r m ^ 2)

/-- `f(n) = (Λ̃_k(n) - 1) 1_{(X', C_d X']}(n)`, `C_d = 2^{d+1}`. -/
noncomputable def fbu (d k w b r : ℕ) (X : ℝ) (n : ℕ) : ℝ :=
  fk w b r k n * (if X / primorial w < n ∧ (n : ℝ) ≤ 2 ^ (d + 1) * (X / primorial w) then 1 else 0)

/-- **`Ṽ^bu_k(X;b,r,w)` as printed (l.517–520)**: `H' = ⌊H/W⌋`,
`H'⁻¹ ∑_{m=1}^{H'} |X'⁻¹ ∑_{x'∈(X',2X']} Λ̃_0(x') f(x'+P_k(m)) ∏_{j=k+1}^{d} Λ̃_j(x'+P_j(m))|²`. -/
noncomputable def Vbu (d k w : ℕ) (X : ℝ) (H b r : ℕ) : ℝ :=
  (1 / (⌊(H : ℝ) / primorial w⌋₊ : ℝ)) * ∑ m ∈ Icc 1 ⌊(H : ℝ) / primorial w⌋₊,
    ((1 / (X / primorial w)) * ∑ x' ∈ win (X / primorial w),
      LamTilde w b r 0 x' * fbu d k w b r X (x' + Pj w r k m) *
        ∏ j ∈ Ioc k d, LamTilde w b r j (x' + Pj w r j m)) ^ 2

/-! ### Elementary facts -/

theorem SdkBU_sub (d k w : ℕ) (hk : 1 ≤ k) (hkd : k ≤ d) (X : ℝ) (h : ℕ) :
    SdkBU d k w X h - SdkBU d (k + 1) w X h = (1 / X) * ∑ x ∈ win X, GfB vM d k w h x := by
  unfold SdkBU GfB
  have hI : Icc k d = insert k (Ioc k d) := by
    ext j; simp only [mem_Icc, mem_insert, mem_Ioc]; omega
  have hI' : Icc (k + 1) d = Ioc k d := by
    ext j; simp only [mem_Icc, mem_Ioc]; omega
  rw [← mul_sub, ← sum_sub_distrib]
  congr 1; refine sum_congr rfl fun x _ => ?_
  rw [hI, prod_insert (by simp), hI', prod_Ico_succ_top hk]
  ring

theorem PN_zero (W r m : ℕ) : PN W r 0 m = 0 := by simp [PN, shift]

theorem abs_summB_le (d k w b r m x' : ℕ) (hk : 1 ≤ k) (hkd : k ≤ d) (L : ℝ) (hL : 1 ≤ L)
    (h : ∀ j ∈ range (d + 1), 0 ≤ LamT w (b + shift r j) (x' + PN (primorial w) r j m) ∧
      LamT w (b + shift r j) (x' + PN (primorial w) r j m) ≤ L) :
    |summB d k w b r m x'| ≤ 2 * L ^ (d + 1) := by
  have hL0 : 0 ≤ L := by linarith
  have h0 : 0 ≤ LamT w b x' ∧ LamT w b x' ≤ L := by
    have := h 0 (mem_range.2 (by omega))
    simpa [shift, PN_zero] using this
  unfold summB
  rw [abs_mul, abs_mul, abs_prod]
  have h1 : ∏ j ∈ Ioc k d, |LamT w (b + shift r j) (x' + PN (primorial w) r j m)| ≤ L ^ (d - k) := by
    calc _ ≤ ∏ j ∈ Ioc k d, L := prod_le_prod₀ (fun j _ => abs_nonneg _) (fun j hj => by
            have := h j (mem_range.2 (by have := mem_Ioc.1 hj; omega))
            rw [abs_of_nonneg this.1]; exact this.2)
      _ = L ^ (d - k) := by rw [prod_const, Nat.card_Ioc]
  have h2 : |LamT w (b + shift r k) (x' + PN (primorial w) r k m) - 1| ≤ 2 * L := by
    have := h k (mem_range.2 (by omega))
    rw [abs_le]; constructor <;> linarith [this.1, this.2]
  have h3 : |LamT w b x'| ≤ L := by rw [abs_of_nonneg h0.1]; exact h0.2
  calc _ ≤ L * (2 * L) * L ^ (d - k) :=
        mul_le_mul (mul_le_mul h3 h2 (abs_nonneg _) hL0) h1 (prod_nonneg fun _ _ => abs_nonneg _)
          (by positivity)
    _ = 2 * L ^ (d - k + 2) := by ring
    _ ≤ 2 * L ^ (d + 1) := by
        have := pow_le_pow_right₀ hL (show d - k + 2 ≤ d + 1 by omega)
        linarith

theorem abs_GfB_le (vf : ℕ → ℝ) (d k w h x : ℕ) (hk : 1 ≤ k) (hkd : k ≤ d) (L : ℝ) (hL : 1 ≤ L)
    (hv : ∀ j ∈ range (d + 1), 0 ≤ vf (x + shift h j) ∧ vf (x + shift h j) ≤ L) :
    |GfB vf d k w h x| ≤ rho w ^ (d + 1) * (2 * L ^ (d + 1)) := by
  have hρ := rho_ge_one w
  have hρ0 : 0 < rho w := rho_pos w
  have hL0 : 0 ≤ L := by linarith
  have hLW : ∀ n, 0 ≤ LambdaW w n ∧ LambdaW w n ≤ rho w := by
    intro n; rw [LambdaW_eq]; split_ifs <;> constructor <;> linarith
  have h0 : 0 ≤ vf x ∧ vf x ≤ L := by
    have := hv 0 (mem_range.2 (by omega)); simpa [shift] using this
  unfold GfB
  rw [abs_mul, abs_mul, abs_mul, abs_prod, abs_prod]
  have h1 : ∏ j ∈ Ioc k d, |vf (x + shift h j)| ≤ L ^ (d - k) := by
    calc _ ≤ ∏ j ∈ Ioc k d, L := prod_le_prod₀ (fun j _ => abs_nonneg _) (fun j hj => by
            have := hv j (mem_range.2 (by have := mem_Ioc.1 hj; omega))
            rw [abs_of_nonneg this.1]; exact this.2)
      _ = L ^ (d - k) := by rw [prod_const, Nat.card_Ioc]
  have h2 : |vf (x + shift h k) - LambdaW w (x + shift h k)| ≤ 2 * L * rho w := by
    have h3 := hv k (mem_range.2 (by omega)); have h4 := hLW (x + shift h k)
    have h5 : L ≤ L * rho w := le_mul_of_one_le_right hL0 hρ
    have h6 : rho w ≤ L * rho w := le_mul_of_one_le_left hρ0.le hL
    rw [abs_le]; constructor <;> linarith [h3.1, h3.2, h4.1, h4.2]
  have h3 : ∏ j ∈ Ico 1 k, |LambdaW w (x + shift h j)| ≤ rho w ^ (k - 1) := by
    calc _ ≤ ∏ j ∈ Ico 1 k, rho w := prod_le_prod₀ (fun j _ => abs_nonneg _) (fun j _ => by
            have := hLW (x + shift h j); rw [abs_of_nonneg this.1]; exact this.2)
      _ = rho w ^ (k - 1) := by rw [prod_const, Nat.card_Ico]
  have h4 : |vf x| ≤ L := by rw [abs_of_nonneg h0.1]; exact h0.2
  calc _ ≤ L * rho w ^ (k - 1) * (2 * L * rho w) * L ^ (d - k) :=
        mul_le_mul (mul_le_mul (mul_le_mul h4 h3 (prod_nonneg fun _ _ => abs_nonneg _) hL0) h2
          (abs_nonneg _) (by positivity)) h1 (prod_nonneg fun _ _ => abs_nonneg _) (by positivity)
    _ = 2 * L ^ (d - k + 2) * rho w ^ (k - 1 + 1) := by ring
    _ ≤ 2 * L ^ (d + 1) * rho w ^ (d + 1) := by
        have e1 := pow_le_pow_right₀ hL (show d - k + 2 ≤ d + 1 by omega)
        have e2 := pow_le_pow_right₀ hρ (show k - 1 + 1 ≤ d + 1 by omega)
        have := mul_le_mul e1 e2 (pow_nonneg hρ0.le _) (pow_nonneg hL0 _)
        linarith
    _ = _ := by ring

theorem GfB_congr (vf vg : ℕ → ℝ) (d k w h x : ℕ) (hkd : k ≤ d)
    (H : ∀ j ∈ range (d + 1), vf (x + shift h j) = vg (x + shift h j)) :
    GfB vf d k w h x = GfB vg d k w h x := by
  have h0 : vf x = vg x := by
    have := H 0 (mem_range.2 (by omega)); simpa [shift] using this
  unfold GfB
  rw [h0, prod_congr rfl (fun j hj => H j (mem_range.2 (by have := mem_Ioc.1 hj; omega))),
    H k (mem_range.2 (by omega))]

/-! ### Residue classes -/

theorem GfB_class (d k w : ℕ) (hk : 1 ≤ k) (hkd : k ≤ d) {X : ℝ} (hWX : (primorial w : ℝ) ≤ X)
    (b r x' m h : ℕ) (hh : primorial w * m + r = h) (hb : b < primorial w)
    (hx : primorial w * x' + b ∈ win X) :
    GfB vMp d k w h (primorial w * x' + b) =
      if b ∈ admSet d w r then rho w ^ (d + 1) * summB d k w b r m x' else 0 := by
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
    have hv0 : vMp (W * x' + b) = rho w * LamT w b x' := by
      rw [LamT, ← mul_assoc, mul_inv_cancel₀ (rho_pos w).ne', one_mul]
    unfold GfB summB
    rw [hv0, prod_congr rfl (fun j _ => hv j), hv k, hLW k (mem_range.2 (by omega)),
      prod_congr rfl (fun j hj => hLW j (mem_range.2 (by have := mem_Ico.1 hj; omega))),
      prod_mul_distrib, prod_const, prod_const, Nat.card_Ioc, Nat.card_Ico]
    have : rho w ^ (d + 1) = rho w * rho w ^ (k - 1) * rho w * rho w ^ (d - k) := by
      rw [← pow_succ', ← pow_succ, ← pow_add]; congr 1; omega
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
        have h1 := Nat.le_of_dvd (HL2a.primorial_pos w) hdvd
        have h2 : W < W * x' + b + shift (W * m + r) j := lt_of_lt_of_le hxgt (Nat.le_add_right _ _)
        exact absurd h1 (not_le.2 h2)
      · rfl
    unfold GfB
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · have : vMp (W * x' + b) = 0 := by simpa [shift] using hv0
      rw [this]; ring
    rcases lt_trichotomy j k with hjk | rfl | hjk
    · rw [prod_eq_zero (mem_Ico.2 ⟨hj0, hjk⟩) hLW0]; ring
    · rw [hv0, hLW0]; ring
    · rw [prod_eq_zero (mem_Ioc.2 ⟨hjk, by have := mem_range.1 hj; omega⟩) hv0]; ring

/-! ### The estimate at a single `h` -/

theorem rB_mB (W h : ℕ) (hh : 1 ≤ h) : W * mB W h + rB W h = h := by
  unfold rB mB
  have := Nat.div_add_mod (h - 1) W
  omega

theorem perhB (d k w : ℕ) (hk : 1 ≤ k) (hkd : k ≤ d) (X : ℝ) (hWX : (primorial w : ℝ) ≤ X)
    (h : ℕ) (hh1 : 1 ≤ h) (hshX : ∀ j ∈ range (d + 1), (shift h j : ℝ) ≤ X) :
    |(SdkBU d k w X h - SdkBU d (k + 1) w X h) - MB d k w X h| ≤ E1w d d w X ∧
      |MB d k w X h| ≤ 2 * rho w ^ (d + 1) * Bw d X := by
  set W := primorial w with hWdef
  set r := rB W h with hr
  set m := mB W h with hm
  have hh : W * m + r = h := rB_mB W h hh1
  have hW0 : 0 < W := HL2a.primorial_pos w
  have hWr : (0 : ℝ) < W := by exact_mod_cast hW0
  have hW1 : (1 : ℝ) ≤ W := by exact_mod_cast hW0
  have hX1 : 1 ≤ X := hW1.trans hWX
  have hX0 : 0 < X := by linarith
  set L := Real.log (4 * X) with hLdef
  have hL1 : 1 ≤ L := one_le_log4X hX1
  have hρ0 : 0 < rho w := rho_pos w
  set R := rho w ^ (d + 1) with hRdef
  have hR0 : 0 ≤ R := by positivity
  set B := Bw d X with hBdef
  have hB' : B = 2 * L ^ (d + 1) := rfl
  have hB0 : 0 ≤ B := by rw [hB']; have : 0 ≤ L := by linarith
                         positivity
  set X' := X / W with hX'
  have hX'1 : 1 ≤ X' := by rw [hX', le_div_iff₀ hWr]; linarith
  have hsummB : ∀ b < W, ∀ x' : ℕ, (W : ℝ) * x' + b ≤ 3 * X → |summB d k w b r m x'| ≤ B := by
    intro b hb x' hx'
    rw [hB']
    apply abs_summB_le d k w b r m x' hk hkd L hL1
    intro j hj
    apply LamT_bounds hX1
    rw [← x_shift_split, hh]
    have := hshX j hj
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
  have hA : ∀ b < W, |AavgB d k w X b r m| ≤ 2 * B := by
    intro b hb
    exact abs_avg_le X' hX'1 _ B hB0 fun x' hx' => hsummB b hb x' (hwinX' b hb x' hx')
  have hMb : |MB d k w X h| ≤ 2 * R * B := by
    unfold MB
    rw [← hr, ← hm, abs_mul, abs_of_nonneg (by positivity : 0 ≤ R / W)]
    have h1 : |∑ b ∈ admSet d w r, AavgB d k w X b r m| ≤ (admSet d w r).card * (2 * B) := by
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun b hb => hA b ?_).trans ?_)
      · exact mem_range.1 (mem_filter.1 hb).1
      · rw [sum_const, nsmul_eq_mul]
    have h2 : ((admSet d w r).card : ℝ) ≤ W := by exact_mod_cast card_admSet_le d w r
    calc R / W * |∑ b ∈ admSet d w r, AavgB d k w X b r m|
        ≤ R / W * ((admSet d w r).card * (2 * B)) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ R / W * (W * (2 * B)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 (by positivity)) (by positivity)
      _ = 2 * R * B := by field_simp
  refine ⟨?_, hMb⟩
  have hD := SdkBU_sub d k w hk hkd X h
  have hxwin : ∀ x ∈ win X, ∀ j ∈ range (d + 1), ((x + shift h j : ℕ) : ℝ) ≤ 4 * X := by
    intro x hx j hj
    have h1 : (x : ℝ) ≤ 2 * X := (Nat.cast_le.2 (mem_Ioc.1 hx).2).trans (Nat.floor_le (by linarith))
    have := hshX j hj
    push_cast; linarith
  have hzero : ∀ x ∈ win X, x ∉ Eset d h X → GfB vM d k w h x - GfB vMp d k w h x = 0 := by
    intro x hx hnot
    have hj : ∀ j ∈ range (d + 1), vM (x + shift h j) = vMp (x + shift h j) := by
      intro j hj
      exact vM_eq_vMp fun hc => hnot (mem_filter.2 ⟨hx, j, hj, hc⟩)
    rw [GfB_congr vM vMp d k w h x hkd hj, sub_self]
  have hsplit1 : ∑ x ∈ win X, GfB vM d k w h x =
      ∑ x ∈ Eset d h X, (GfB vM d k w h x - GfB vMp d k w h x) + ∑ x ∈ win X, GfB vMp d k w h x := by
    rw [sum_subset (Eset_subset d h X) hzero, ← sum_add_distrib]
    exact sum_congr rfl fun x _ => (sub_add_cancel _ _).symm
  have hG' : ∑ x ∈ win X, GfB vMp d k w h x =
      R * ∑ b ∈ admSet d w r, ∑ x' ∈ Sf (win X) W b, summB d k w b r m x' := by
    rw [sum_fiber (win X) W hW0]
    have hcl : ∀ b ∈ range W, ∑ x' ∈ Sf (win X) W b, GfB vMp d k w h (W * x' + b) =
        if b ∈ admSet d w r then R * ∑ x' ∈ Sf (win X) W b, summB d k w b r m x' else 0 := by
      intro b hb
      have hb' := mem_range.1 hb
      rw [sum_congr rfl fun x' hx' =>
        GfB_class d k w hk hkd hWX b r x' m h hh hb' ((mem_Sf hb').1 hx')]
      split_ifs
      · rw [mul_sum]
      · simp
    rw [sum_congr rfl hcl, sum_ite_mem,
      inter_eq_right.2 (show admSet d w r ⊆ range W from filter_subset _ _), mul_sum]
  have hM : MB d k w X h =
      (1 / X) * (R * ∑ b ∈ admSet d w r, ∑ x' ∈ win X', summB d k w b r m x') := by
    unfold MB AavgB
    rw [← hWdef, ← hr, ← hm, ← hRdef, ← hX', ← mul_sum]
    field_simp
    rw [hX']; field_simp; try ring
  have hdiff : (SdkBU d k w X h - SdkBU d (k + 1) w X h) - MB d k w X h =
      (1 / X) * (∑ x ∈ Eset d h X, (GfB vM d k w h x - GfB vMp d k w h x) +
        R * ∑ b ∈ admSet d w r,
          (∑ x' ∈ Sf (win X) W b, summB d k w b r m x' - ∑ x' ∈ win X', summB d k w b r m x')) := by
    rw [hD, hsplit1, hG', hM, sum_sub_distrib, sum_sub_distrib]; ring
  have hEc : ((Eset d h X).card : ℝ) ≤ (d + 1) * (9 * Real.sqrt X * L) := by
    have h1 := card_Eset_le d h ⌊4 * X⌋₊ X fun x hx j hj => Nat.le_floor (by
      have := hxwin x hx j hj
      exact_mod_cast this)
    have h2 := card_PP_real X hX1
    calc ((Eset d h X).card : ℝ) ≤ (((d + 1) * (PP ⌊4 * X⌋₊).card : ℕ) : ℝ) := by exact_mod_cast h1
      _ = ((d : ℝ) + 1) * (PP ⌊4 * X⌋₊).card := by push_cast; ring
      _ ≤ (d + 1) * (9 * Real.sqrt X * L) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
  have hE : |∑ x ∈ Eset d h X, (GfB vM d k w h x - GfB vMp d k w h x)| ≤
      (Eset d h X).card * (2 * (R * B)) := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun x hx => ?_).trans
      (by rw [sum_const, nsmul_eq_mul]))
    have hx' := Eset_subset d h X hx
    have g1 := abs_GfB_le vM d k w h x hk hkd L hL1 fun j hj => vM_bounds hX1 (hxwin x hx' j hj)
    have g2 := abs_GfB_le vMp d k w h x hk hkd L hL1 fun j hj => vMp_bounds hX1 (hxwin x hx' j hj)
    rw [← hB'] at g1 g2
    calc |GfB vM d k w h x - GfB vMp d k w h x| ≤ |GfB vM d k w h x| + |GfB vMp d k w h x| :=
          abs_sub _ _
      _ ≤ 2 * (R * B) := by linarith
  have hS : |R * ∑ b ∈ admSet d w r,
      (∑ x' ∈ Sf (win X) W b, summB d k w b r m x' - ∑ x' ∈ win X', summB d k w b r m x')| ≤
      R * (W * (2 * B)) := by
    rw [abs_mul, abs_of_nonneg hR0]
    refine mul_le_mul_of_nonneg_left ?_ hR0
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have h1 : ∀ b ∈ admSet d w r, |∑ x' ∈ Sf (win X) W b, summB d k w b r m x' -
        ∑ x' ∈ win X', summB d k w b r m x'| ≤ 2 * B := by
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
  set s := Real.sqrt X with hs
  have hs1 : 1 ≤ s := Real.one_le_sqrt.2 hX1
  have hs0 : 0 < s := by linarith
  have hXs : X = s * s := (Real.mul_self_sqrt hX0.le).symm
  set Ec : ℝ := ((Eset d h X).card : ℝ) with hEcdef
  have hfrac : (Ec + W) / X ≤ (9 * ((d : ℝ) + 1) + W) * L / s := by
    rw [div_le_div_iff₀ hX0 hs0]
    have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    calc (Ec + W) * s ≤ ((d + 1) * (9 * s * L) + W) * s := by gcongr
      _ = 9 * ((d : ℝ) + 1) * L * (s * s) + W * s := by ring
      _ ≤ 9 * ((d : ℝ) + 1) * L * (s * s) + W * (L * (s * s)) := by
          gcongr; nlinarith
      _ = (9 * ((d : ℝ) + 1) + W) * L * X := by rw [hXs]; ring
  rw [hdiff, abs_mul, abs_of_pos (by positivity : 0 < 1 / X)]
  calc 1 / X * |∑ x ∈ Eset d h X, (GfB vM d k w h x - GfB vMp d k w h x) +
        R * ∑ b ∈ admSet d w r,
          (∑ x' ∈ Sf (win X) W b, summB d k w b r m x' - ∑ x' ∈ win X', summB d k w b r m x')|
      ≤ 1 / X * (Ec * (2 * (R * B)) + R * (W * (2 * B))) :=
        mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hE hS)) (by positivity)
    _ = 2 * R * B * ((Ec + W) / X) := by ring
    _ ≤ 2 * R * B * ((9 * ((d : ℝ) + 1) + W) * L / s) :=
        mul_le_mul_of_nonneg_left hfrac (by positivity)
    _ = E1w d d w X := by
        unfold E1w; rw [hB']; ring

/-! ### Averaging over `h` -/

theorem sum_reindexB (W H : ℕ) (hW : 0 < W) (Q : ℕ → ℕ → ℝ) (hQ : ∀ r m, 0 ≤ Q r m) :
    ∑ h ∈ (Icc 1 H).filter (fun h => ¬ h ≤ W), Q (rB W h) (mB W h) ≤
      ∑ r ∈ Icc 1 W, ∑ m ∈ range (H / W), Q r (m + 1) := by
  set S := (Icc 1 H).filter (fun h => ¬ h ≤ W)
  have hS : ∀ h ∈ S, 1 ≤ mB W h ∧ mB W h - 1 < H / W ∧ rB W h ∈ Icc 1 W := by
    intro h hh
    obtain ⟨h1, h2⟩ := mem_filter.1 hh
    have hH := (mem_Icc.1 h1).2
    refine ⟨?_, ?_, ?_⟩
    · unfold mB; exact (Nat.le_div_iff_mul_le hW).2 (by omega)
    · unfold mB
      have : (h - 1) / W ≤ H / W := Nat.div_le_div_right (by omega)
      have : 1 ≤ (h - 1) / W := (Nat.le_div_iff_mul_le hW).2 (by omega)
      omega
    · unfold rB; have := Nat.mod_lt (h - 1) hW; exact mem_Icc.2 ⟨by omega, by omega⟩
  have hinj : ∀ x ∈ S, ∀ y ∈ S, (rB W x, mB W x - 1) = (rB W y, mB W y - 1) → x = y := by
    intro x hx y hy hxy
    obtain ⟨h1, h2⟩ := Prod.mk.inj hxy
    have hx1 := (hS x hx).1; have hy1 := (hS y hy).1
    have h3 : mB W x = mB W y := by omega
    have ex := rB_mB W x (mem_Icc.1 (mem_filter.1 hx).1).1
    have ey := rB_mB W y (mem_Icc.1 (mem_filter.1 hy).1).1
    rw [← ex, ← ey, h1, h3]
  calc ∑ h ∈ S, Q (rB W h) (mB W h)
      = ∑ h ∈ S, (fun p : ℕ × ℕ => Q p.1 (p.2 + 1)) (rB W h, mB W h - 1) := by
        refine sum_congr rfl fun h hh => ?_
        have := (hS h hh).1
        simp only
        congr 1; omega
    _ = ∑ p ∈ S.image (fun h => (rB W h, mB W h - 1)), Q p.1 (p.2 + 1) :=
        (sum_image (f := fun p : ℕ × ℕ => Q p.1 (p.2 + 1)) hinj).symm
    _ ≤ ∑ p ∈ Icc 1 W ×ˢ range (H / W), Q p.1 (p.2 + 1) := by
        refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => hQ _ _
        intro p hp
        obtain ⟨h, hh, rfl⟩ := mem_image.1 hp
        have := hS h hh
        exact mem_product.2 ⟨this.2.2, mem_range.2 this.2.1⟩
    _ = ∑ r ∈ Icc 1 W, ∑ m ∈ range (H / W), Q r (m + 1) := sum_product _ _ _

theorem VkB_eq (d k w : ℕ) (X : ℝ) (H b r : ℕ) (hH : 1 ≤ H) :
    (1 / (primorial w : ℝ)) * VkB d k w X H b r =
      (1 / (H : ℝ)) * ∑ m ∈ range (H / primorial w), AavgB d k w X b r (m + 1) ^ 2 := by
  unfold VkB
  have hW : (primorial w : ℝ) ≠ 0 := by exact_mod_cast (HL2a.primorial_pos w).ne'
  have hH' : (H : ℝ) ≠ 0 := by exact_mod_cast (show H ≠ 0 by omega)
  field_simp

theorem sum_QB (d k w : ℕ) (X : ℝ) (H r : ℕ) (hH : 1 ≤ H) :
    (1 / (H : ℝ)) * ∑ m ∈ range (H / primorial w), QB d k w X r (m + 1) =
      SdLoc d w r ^ 2 * (((admSet d w r).card : ℝ)⁻¹ *
        ∑ b ∈ admSet d w r, (1 / (primorial w : ℝ)) * VkB d k w X H b r) := by
  have e1 : ∑ m ∈ range (H / primorial w), QB d k w X r (m + 1) =
      SdLoc d w r ^ 2 * (((admSet d w r).card : ℝ)⁻¹ *
        ∑ b ∈ admSet d w r, ∑ m ∈ range (H / primorial w), AavgB d k w X b r (m + 1) ^ 2) := by
    simp only [QB]; rw [← mul_sum, ← mul_sum, sum_comm]
  rw [e1]
  simp only [VkB_eq d k w X H _ r hH]
  rw [← mul_sum (s := admSet d w r)]
  ring

/-- **The bottom-up `W`-trick (working form).** -/
theorem wtrickBU_reduction (d k w : ℕ) (hk : 1 ≤ k) (hkd : k ≤ d) (X : ℝ) (H : ℕ)
    (hWX : (primorial w : ℝ) ≤ X) (hH : 1 ≤ H) (hHX : (H : ℝ) ^ d ≤ X)
    (Vmax : ℕ → ℝ) (hV : ∀ r ∈ Icc 1 (primorial w), ∀ b ∈ admSet d w r, VkB d k w X H b r ≤ Vmax r) :
    (1 / (H : ℝ)) * ∑ h ∈ Icc 1 H, (SdkBU d k w X h - SdkBU d (k + 1) w X h) ^ 2 ≤
      (1 / (primorial w : ℝ)) * ∑ r ∈ Icc 1 (primorial w), SdLoc d w r ^ 2 * Vmax r +
        errW d d w X H := by
  set W := primorial w with hWdef
  have hW0 : 0 < W := HL2a.primorial_pos w
  have hWr : (0 : ℝ) < W := by exact_mod_cast hW0
  have hW1 : (1 : ℝ) ≤ W := by exact_mod_cast hW0
  have hX1 : 1 ≤ X := hW1.trans hWX
  have hHr : (0 : ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  have hρ0 : 0 < rho w := rho_pos w
  set R := rho w ^ (d + 1) with hRdef
  set B := Bw d X with hBdef
  have hL0 : 0 ≤ Real.log (4 * X) := by linarith [one_le_log4X hX1]
  have hB0 : 0 ≤ B := by rw [hBdef, Bw]; positivity
  set E1 := E1w d d w X with hE1def
  have hE10 : 0 ≤ E1 := by rw [hE1def, E1w]; positivity
  set D : ℕ → ℝ := fun h => SdkBU d k w X h - SdkBU d (k + 1) w X h with hDdef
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
  have hpt : ∀ h ∈ Icc 1 H, D h ^ 2 ≤ MB d k w X h ^ 2 + E1 * (4 * R * B + E1) := by
    intro h hh
    obtain ⟨h1, h2⟩ := perhB d k w hk hkd X hWX h (mem_Icc.1 hh).1 (hsh h hh)
    have h3 : |D h| ≤ |MB d k w X h| + E1 := by
      have := abs_sub_abs_le_abs_sub (D h) (MB d k w X h)
      linarith
    have h4 : 0 ≤ |MB d k w X h| := abs_nonneg _
    calc D h ^ 2 = |D h| ^ 2 := (sq_abs _).symm
      _ ≤ (|MB d k w X h| + E1) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h3 2
      _ = |MB d k w X h| ^ 2 + 2 * |MB d k w X h| * E1 + E1 ^ 2 := by ring
      _ ≤ MB d k w X h ^ 2 + E1 * (4 * R * B + E1) := by
          rw [sq_abs]; nlinarith
  have hsum1 : ∑ h ∈ Icc 1 H, D h ^ 2 ≤
      ∑ h ∈ Icc 1 H, MB d k w X h ^ 2 + H * (E1 * (4 * R * B + E1)) := by
    refine (sum_le_sum hpt).trans (le_of_eq ?_)
    rw [sum_add_distrib, sum_const, Nat.card_Icc, nsmul_eq_mul]
    simp
  have hsmall : ∑ h ∈ (Icc 1 H).filter (fun h => h ≤ W), MB d k w X h ^ 2 ≤
      W * (2 * R * B) ^ 2 := by
    have hb : ∀ h ∈ (Icc 1 H).filter (fun h => h ≤ W), MB d k w X h ^ 2 ≤ (2 * R * B) ^ 2 := by
      intro h hh
      have hh' := (mem_filter.1 hh).1
      have := (perhB d k w hk hkd X hWX h (mem_Icc.1 hh').1 (hsh h hh')).2
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) this 2
    refine (sum_le_sum hb).trans ?_
    rw [sum_const, nsmul_eq_mul]
    have hc : ((Icc 1 H).filter (fun h => h ≤ W)).card ≤ W :=
      (card_le_card fun h hh => mem_Icc.2 ⟨(mem_Icc.1 (mem_filter.1 hh).1).1,
        (mem_filter.1 hh).2⟩).trans (by rw [Nat.card_Icc]; omega)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (sq_nonneg _)
  have hQ0 : ∀ r m, 0 ≤ QB d k w X r m := fun r m => by
    unfold QB
    exact mul_nonneg (sq_nonneg _) (mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))
      (sum_nonneg fun _ _ => sq_nonneg _))
  have hlarge : ∑ h ∈ (Icc 1 H).filter (fun h => ¬ h ≤ W), MB d k w X h ^ 2 ≤
      ∑ r ∈ Icc 1 W, ∑ m ∈ range (H / W), QB d k w X r (m + 1) := by
    refine le_trans (sum_le_sum fun h _ => ?_) (sum_reindexB W H hW0 (QB d k w X) hQ0)
    unfold MB QB
    exact cs_real d w (rB W h) _
  have hQV : (1 / (H : ℝ)) * ∑ r ∈ Icc 1 W, ∑ m ∈ range (H / W), QB d k w X r (m + 1) ≤
      (1 / (W : ℝ)) * ∑ r ∈ Icc 1 W, SdLoc d w r ^ 2 * Vmax r := by
    rw [mul_sum, mul_sum]
    refine sum_le_sum fun r hr => ?_
    rw [sum_QB d k w X H r hH]
    by_cases hc : admSet d w r = ∅
    · have : SdLoc d w r = 0 := by rw [← kappa_card, hc]; simp
      simp [this]
    · have h1 : ((admSet d w r).card : ℝ)⁻¹ *
          ∑ b ∈ admSet d w r, (1 / (W : ℝ)) * VkB d k w X H b r ≤ (1 / (W : ℝ)) * Vmax r := by
        calc ((admSet d w r).card : ℝ)⁻¹ * ∑ b ∈ admSet d w r, (1 / (W : ℝ)) * VkB d k w X H b r
            ≤ ((admSet d w r).card : ℝ)⁻¹ * ∑ b ∈ admSet d w r, (1 / (W : ℝ)) * Vmax r := by
              refine mul_le_mul_of_nonneg_left (sum_le_sum fun b hb => ?_) (by positivity)
              exact mul_le_mul_of_nonneg_left (hV r hr b hb) (by positivity)
          _ = (1 / (W : ℝ)) * Vmax r := by
              have hcard : ((admSet d w r).card : ℝ) ≠ 0 := by
                exact_mod_cast (card_pos.2 (nonempty_iff_ne_empty.2 hc)).ne'
              rw [sum_const, nsmul_eq_mul]; field_simp
      calc SdLoc d w r ^ 2 * (((admSet d w r).card : ℝ)⁻¹ *
            ∑ b ∈ admSet d w r, (1 / (W : ℝ)) * VkB d k w X H b r)
          ≤ SdLoc d w r ^ 2 * ((1 / (W : ℝ)) * Vmax r) :=
            mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
        _ = 1 / (W : ℝ) * (SdLoc d w r ^ 2 * Vmax r) := by ring
  have hsplitM := (sum_filter_add_sum_filter_not (Icc 1 H) (fun h => h ≤ W)
    (fun h => MB d k w X h ^ 2)).symm
  calc (1 / (H : ℝ)) * ∑ h ∈ Icc 1 H, D h ^ 2
      ≤ (1 / (H : ℝ)) * (W * (2 * R * B) ^ 2 +
          ∑ r ∈ Icc 1 W, ∑ m ∈ range (H / W), QB d k w X r (m + 1) +
          H * (E1 * (4 * R * B + E1))) := by
        refine mul_le_mul_of_nonneg_left (hsum1.trans ?_) (by positivity)
        rw [hsplitM]; linarith
    _ = W * (2 * R * B) ^ 2 / H +
          (1 / (H : ℝ)) * ∑ r ∈ Icc 1 W, ∑ m ∈ range (H / W), QB d k w X r (m + 1) +
          E1 * (4 * R * B + E1) := by field_simp
    _ ≤ W * (2 * R * B) ^ 2 / H + (1 / (W : ℝ)) * ∑ r ∈ Icc 1 W, SdLoc d w r ^ 2 * Vmax r +
          E1 * (4 * R * B + E1) := by linarith
    _ = (1 / (W : ℝ)) * ∑ r ∈ Icc 1 W, SdLoc d w r ^ 2 * Vmax r + errW d d w X H := by
        unfold errW; ring

/-! ### From the working form to `Ṽ^bu` as printed -/

theorem Vbu_nonneg (d k w : ℕ) (X : ℝ) (H b r : ℕ) : 0 ≤ Vbu d k w X H b r := by
  unfold Vbu
  exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => sq_nonneg _)

/-- On `x' ∈ (X', 2X']`, `1 ≤ m ≤ ⌊H/W⌋`, `1 ≤ r ≤ W`, with `W ≤ H`, `H^d ≤ X`, the point
`x' + P_k(m)` lies in `(X', C_d X']`, so the indicator in `f` is `1`. -/
theorem mem_window (d k w : ℕ) (hk : 1 ≤ k) (hkd : k ≤ d) (X : ℝ) (H r m x' : ℕ)
    (hX : 0 < X) (hH : 1 ≤ H) (hWH : primorial w ≤ H) (hHX : (H : ℝ) ^ d ≤ X)
    (hr : r ≤ primorial w) (hm : m ≤ H / primorial w)
    (hx' : x' ∈ win (X / primorial w)) :
    X / primorial w < ((x' + PN (primorial w) r k m : ℕ) : ℝ) ∧
      ((x' + PN (primorial w) r k m : ℕ) : ℝ) ≤ 2 ^ (d + 1) * (X / primorial w) := by
  set W := primorial w with hWdef
  have hW0 : 0 < W := HL2a.primorial_pos w
  have hWr : (0 : ℝ) < W := by exact_mod_cast hW0
  have hX'0 : 0 ≤ X / W := by positivity
  have hx1 : X / W < x' := by
    have h1 := (mem_Ioc.1 hx').1
    have h2 := Nat.lt_floor_add_one (X / W)
    have h3 : ((⌊X / W⌋₊ + 1 : ℕ) : ℝ) ≤ x' := by exact_mod_cast h1
    push_cast at h3; linarith
  have hx2 : (x' : ℝ) ≤ 2 * (X / W) := by
    have h1 := (mem_Ioc.1 hx').2
    have : ((x' : ℕ) : ℝ) ≤ (⌊2 * (X / W)⌋₊ : ℝ) := by exact_mod_cast h1
    exact this.trans (Nat.floor_le (by positivity))
  -- `W P_k(m) ≤ (2H)^k`
  have hnat : W * PN W r k m ≤ (2 * H) ^ k := by
    have e := shift_PN W r k m
    have hs : shift (W * m + r) k = (W * m + r) ^ k := by simp [shift, show k ≠ 0 by omega]
    have h1 : W * m + r ≤ 2 * H := by
      have := Nat.div_mul_le_self H W
      have : W * m ≤ H := by nlinarith [Nat.mul_le_mul_left W hm]
      omega
    calc W * PN W r k m ≤ shift (W * m + r) k := by omega
      _ = (W * m + r) ^ k := hs
      _ ≤ (2 * H) ^ k := Nat.pow_le_pow_left h1 k
  have hreal : (W : ℝ) * PN W r k m ≤ 2 ^ k * X := by
    have : ((W * PN W r k m : ℕ) : ℝ) ≤ (((2 * H) ^ k : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast at this
    have hH1 : (1 : ℝ) ≤ H := by exact_mod_cast hH
    calc (W : ℝ) * PN W r k m ≤ (2 * (H : ℝ)) ^ k := this
      _ = 2 ^ k * (H : ℝ) ^ k := by ring
      _ ≤ 2 ^ k * (H : ℝ) ^ d := by gcongr
      _ ≤ 2 ^ k * X := by gcongr
  have hPN : (PN W r k m : ℝ) ≤ 2 ^ k * (X / W) := by
    rw [mul_div_assoc', le_div_iff₀ hWr]; linarith
  have h2k : (2 : ℝ) + 2 ^ k ≤ 2 ^ (d + 1) := by
    have h1 : (2 : ℝ) ≤ 2 ^ k := by
      calc (2 : ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk
    have h2 : (2 : ℝ) ^ (k + 1) ≤ 2 ^ (d + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [pow_succ] at h2; linarith
  push_cast
  refine ⟨by have : (0 : ℝ) ≤ PN W r k m := Nat.cast_nonneg _; linarith, ?_⟩
  nlinarith

/-- `Ṽ_k` in working form is at most `Ṽ^bu_k` as printed. -/
theorem VkB_le_Vbu (d k w : ℕ) (hk : 1 ≤ k) (hkd : k ≤ d) (X : ℝ) (H b r : ℕ)
    (hX : 0 < X) (hH : 1 ≤ H) (hWH : primorial w ≤ H) (hHX : (H : ℝ) ^ d ≤ X)
    (hr : r ≤ primorial w) :
    VkB d k w X H b r ≤ Vbu d k w X H b r := by
  set W := primorial w with hWdef
  have hW0 : 0 < W := HL2a.primorial_pos w
  have hWr : (0 : ℝ) < W := by exact_mod_cast hW0
  have hfl : ⌊(H : ℝ) / W⌋₊ = H / W := Nat.floor_div_eq_div H W
  have hn1 : 1 ≤ H / W := (Nat.le_div_iff_mul_le hW0).2 (by omega)
  have hsum : ∑ m ∈ Icc 1 ⌊(H : ℝ) / W⌋₊,
      ((1 / (X / W)) * ∑ x' ∈ win (X / W),
        LamTilde w b r 0 x' * fbu d k w b r X (x' + Pj w r k m) *
          ∏ j ∈ Ioc k d, LamTilde w b r j (x' + Pj w r j m)) ^ 2 =
      ∑ m ∈ range (H / W), AavgB d k w X b r (m + 1) ^ 2 := by
    rw [hfl, ← Finset.Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, Nat.add_sub_cancel]
    refine sum_congr rfl fun m hm => ?_
    rw [add_comm 1 m]
    unfold AavgB
    congr 2
    refine sum_congr rfl fun x' hx' => ?_
    have hwin := mem_window d k w hk hkd X H r (m + 1) x' hX hH hWH hHX hr
      (by have := mem_range.1 hm; simp only [hWdef] at this ⊢; omega) hx'
    unfold summB fbu fk
    have hP : ∀ j, Pj w r j (m + 1) = PN (primorial w) r j (m + 1) := fun j => rfl
    simp only [hP]
    rw [if_pos hwin, mul_one]
    simp only [LamTilde_eq]
    have h0 : shift r 0 = 0 := by simp [shift]
    rw [h0, add_zero]
  unfold VkB Vbu
  rw [hsum]
  refine mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ => sq_nonneg _)
  rw [hfl]
  have h1 : ((H / W : ℕ) : ℝ) ≤ (H : ℝ) / W := Nat.cast_div_le
  have h2 : (0 : ℝ) < ((H / W : ℕ) : ℝ) := by exact_mod_cast hn1
  exact one_div_le_one_div_of_le h2 h1

/-! ### Maxima, the singular-series average over `1 ≤ r ≤ W`, and the reduction -/

/-- `max_{b adm for r} Ṽ^bu_k(X;b,r,w)` (`0` if no admissible `b`). -/
noncomputable def VmaxBbu (d k w : ℕ) (X : ℝ) (H r : ℕ) : ℝ :=
  if h : (admSet d w r).Nonempty then (admSet d w r).sup' h (fun b => Vbu d k w X H b r) else 0

theorem le_VmaxBbu (d k w : ℕ) (X : ℝ) (H r b : ℕ) (hb : b ∈ admSet d w r) :
    Vbu d k w X H b r ≤ VmaxBbu d k w X H r := by
  unfold VmaxBbu; rw [dif_pos ⟨b, hb⟩]
  exact le_sup' (fun b => Vbu d k w X H b r) hb

theorem VmaxBbu_attained (d k w : ℕ) (X : ℝ) (H r : ℕ) (hne : (admSet d w r).Nonempty) :
    ∃ b ∈ admSet d w r, VmaxBbu d k w X H r = Vbu d k w X H b r := by
  unfold VmaxBbu; rw [dif_pos hne]
  exact exists_mem_eq_sup' hne _

/-- The admissible pairs `(r, b)`, `1 ≤ r ≤ W`, `0 ≤ b < W` (as in l.516). -/
def admPairsBU (d w : ℕ) : Finset (ℕ × ℕ) :=
  (Icc 1 (primorial w) ×ˢ range (primorial w)).filter (fun p => p.2 ∈ admSet d w p.1)

/-- `max_{(b,r) adm} Ṽ^bu_k(X;b,r,w)` (`0` if there is no pair). -/
noncomputable def VmaxAllBU (d k w : ℕ) (X : ℝ) (H : ℕ) : ℝ :=
  if h : (admPairsBU d w).Nonempty then (admPairsBU d w).sup' h (fun p => Vbu d k w X H p.2 p.1)
  else 0

theorem le_VmaxAllBU (d k w : ℕ) (X : ℝ) (H r b : ℕ) (hr : r ∈ Icc 1 (primorial w))
    (hb : b ∈ admSet d w r) : Vbu d k w X H b r ≤ VmaxAllBU d k w X H := by
  have hp : (r, b) ∈ admPairsBU d w := by
    unfold admPairsBU
    exact mem_filter.2 ⟨mem_product.2 ⟨hr, mem_range.2 ((mem_admSet d w r b).1 hb).1⟩, hb⟩
  unfold VmaxAllBU; rw [dif_pos ⟨_, hp⟩]
  exact le_sup' (fun p : ℕ × ℕ => Vbu d k w X H p.2 p.1) hp

theorem VmaxAllBU_nonneg (d k w : ℕ) (X : ℝ) (H : ℕ) : 0 ≤ VmaxAllBU d k w X H := by
  by_cases hne : (admPairsBU d w).Nonempty
  · obtain ⟨p, hp⟩ := hne
    have hp' := mem_filter.1 hp
    exact (Vbu_nonneg _ _ _ _ _ _ _).trans
      (le_VmaxAllBU d k w X H p.1 p.2 (mem_product.1 hp'.1).1 hp'.2)
  · unfold VmaxAllBU; rw [dif_neg hne]

theorem VmaxBbu_le_VmaxAllBU (d k w : ℕ) (X : ℝ) (H r : ℕ) (hr : r ∈ Icc 1 (primorial w)) :
    VmaxBbu d k w X H r ≤ VmaxAllBU d k w X H := by
  by_cases hne : (admSet d w r).Nonempty
  · obtain ⟨b, hb, he⟩ := VmaxBbu_attained d k w X H r hne
    rw [he]; exact le_VmaxAllBU d k w X H r b hr hb
  · unfold VmaxBbu; rw [dif_neg hne]; exact VmaxAllBU_nonneg _ _ _ _ _

/-- `𝔖_{d,w}(W) = 𝔖_{d,w}(0)` (periodicity mod `W`). -/
theorem SdLoc_primorial (d w : ℕ) : SdLoc d w (primorial w) = SdLoc d w 0 := by
  unfold SdLoc
  refine prod_congr rfl fun p hp => ?_
  have hdvd : p ∣ primorial w := by rw [primorial_eq]; exact dvd_prod_of_mem _ hp
  rw [← nu_mod d (primorial w) p, Nat.mod_eq_zero_of_dvd hdvd]

theorem sum_Icc_eq_sum_range_of_periodic (W : ℕ) (g : ℕ → ℝ) (hg : g W = g 0) :
    ∑ r ∈ Icc 1 W, g r = ∑ r ∈ range W, g r := by
  have h1 : ∑ r ∈ Icc 1 W, g r = ∑ r ∈ range W, g (r + 1) := by
    rw [← Finset.Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, Nat.add_sub_cancel]
    exact sum_congr rfl fun r _ => by rw [add_comm]
  have h2 := sum_range_succ g W
  have h3 := sum_range_succ' g W
  rw [h1]; linarith

/-- **l.516** `W^{-1} ∑_{r=1}^{W} 𝔖_{d,w}(r)² ≤ C_d` for every `w`. -/
theorem SdLoc_sq_mean_Icc_le (d w : ℕ) :
    (1 / (primorial w : ℝ)) * ∑ r ∈ Icc 1 (primorial w), SdLoc d w r ^ 2 ≤ CS d := by
  rw [sum_Icc_eq_sum_range_of_periodic _ (fun r => SdLoc d w r ^ 2)
    (by simp only [SdLoc_primorial])]
  exact SdLoc_sq_mean_le_C d w

/-- **The bottom-up `W`-trick display (l.516–520)**, with explicit error `errW d d w X H`:
for `1 ≤ k ≤ d`, `W ≤ X`, `1 ≤ H`, `H^d ≤ X`, `W ≤ H`,
`H⁻¹ ∑_{h≤H} |S_{d,k} - S_{d,k+1}|² ≤ W⁻¹ ∑_{r=1}^{W} 𝔖_{d,w}(r)² max_{b adm} Ṽ^bu_k + errW`. -/
theorem wtrickBU_display (d k w : ℕ) (hk : 1 ≤ k) (hkd : k ≤ d) (X : ℝ) (H : ℕ)
    (hWX : (primorial w : ℝ) ≤ X) (hH : 1 ≤ H) (hHX : (H : ℝ) ^ d ≤ X) (hWH : primorial w ≤ H) :
    (1 / (H : ℝ)) * ∑ h ∈ Icc 1 H, (SdkBU d k w X h - SdkBU d (k + 1) w X h) ^ 2 ≤
      (1 / (primorial w : ℝ)) * ∑ r ∈ Icc 1 (primorial w), SdLoc d w r ^ 2 * VmaxBbu d k w X H r +
        errW d d w X H := by
  have hX : 0 < X := lt_of_lt_of_le (by exact_mod_cast HL2a.primorial_pos w) hWX
  refine wtrickBU_reduction d k w hk hkd X H hWX hH hHX _ fun r hr b hb => ?_
  exact (VkB_le_Vbu d k w hk hkd X H b r hX hH hWH hHX (mem_Icc.1 hr).2).trans
    (le_VmaxBbu d k w X H r b hb)

/-- **Reduction to `max_{(b,r) adm} Ṽ^bu_k = o(1)` (l.516):**
`H⁻¹ ∑_h |S_{d,k} - S_{d,k+1}|² ≤ C_d · max_{(b,r) adm} Ṽ^bu_k + errW d d w X H`. -/
theorem wtrickBU_to_goal (d k w : ℕ) (hk : 1 ≤ k) (hkd : k ≤ d) (X : ℝ) (H : ℕ)
    (hWX : (primorial w : ℝ) ≤ X) (hH : 1 ≤ H) (hHX : (H : ℝ) ^ d ≤ X) (hWH : primorial w ≤ H) :
    (1 / (H : ℝ)) * ∑ h ∈ Icc 1 H, (SdkBU d k w X h - SdkBU d (k + 1) w X h) ^ 2 ≤
      CS d * VmaxAllBU d k w X H + errW d d w X H := by
  refine le_trans (wtrickBU_display d k w hk hkd X H hWX hH hHX hWH) (add_le_add ?_ le_rfl)
  have hV := VmaxAllBU_nonneg d k w X H
  calc (1 / (primorial w : ℝ)) * ∑ r ∈ Icc 1 (primorial w), SdLoc d w r ^ 2 * VmaxBbu d k w X H r
      ≤ (1 / (primorial w : ℝ)) * ∑ r ∈ Icc 1 (primorial w), SdLoc d w r ^ 2 *
          VmaxAllBU d k w X H := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun r hr => ?_) (by positivity)
        exact mul_le_mul_of_nonneg_left (VmaxBbu_le_VmaxAllBU d k w X H r hr) (sq_nonneg _)
    _ = ((1 / (primorial w : ℝ)) * ∑ r ∈ Icc 1 (primorial w), SdLoc d w r ^ 2) *
          VmaxAllBU d k w X H := by rw [← sum_mul, mul_assoc]
    _ ≤ CS d * VmaxAllBU d k w X H := mul_le_mul_of_nonneg_right (SdLoc_sq_mean_Icc_le d w) hV

/-- The uniform "`o(1)` in `L²(h ≤ H)`" property, identical in body to `R4_Telescope.UnifL2Small`. -/
def UnifL2SmallBU (d : ℕ) (η : ℝ) (g : ℝ → ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℝ in atTop, ∀ H : ℕ,
    X ^ η ≤ (H : ℝ) → (H : ℝ) ≤ X ^ (1 / (d : ℝ)) → avgPow H 2 (g X) ≤ ε

/-- **The bottom-up step with `w = w(X)` (l.512–516).** If `W(X) ≤ log 4X` eventually (true for
the paper's `W ≤ (log log X)^{1/100}`, and for fixed `w`), `η > 0`, and
`max_{(b,r) adm} Ṽ^bu_k(X;b,r,w(X)) = o(1)` uniformly in integers `X^η ≤ H ≤ X^{1/d}`, then
`H⁻¹∑_h |S_{d,k} - S_{d,k+1}|² = o(1)` uniformly in the same `H` — the hypothesis `hstep` of
`R4_Telescope.bottomUp_reduction`. -/
theorem stepBU_of_Vbu_goal (d k : ℕ) (hk : 1 ≤ k) (hkd : k ≤ d) {η : ℝ} (hη : 0 < η)
    (w : ℝ → ℕ) (hW : ∀ᶠ X : ℝ in atTop, (primorial (w X) : ℝ) ≤ Real.log (4 * X))
    (hgoal : ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℝ in atTop, ∀ H : ℕ,
      X ^ η ≤ (H : ℝ) → (H : ℝ) ≤ X ^ (1 / (d : ℝ)) → VmaxAllBU d k (w X) X H ≤ ε) :
    UnifL2SmallBU d η fun X h => SdkBU d k (w X) X h - SdkBU d (k + 1) (w X) X h := by
  intro ε hε
  have hC := CS_nonneg d
  have hε' : 0 < ε / (2 * (CS d + 1)) := by positivity
  have herr := (errBound_tendsto d d hη).eventually (gt_mem_nhds (half_pos hε))
  have hlogX : ∀ᶠ X : ℝ in atTop, Real.log (4 * X) ≤ X := by
    filter_upwards [log4X_le_rpow (η := 1) one_pos] with X hX
    rwa [Real.rpow_one] at hX
  filter_upwards [hgoal _ hε', herr, hW, hlogX, log4X_le_rpow hη, eventually_ge_atTop 1] with
    X hV he hWX hlX hlη hX1 H hH1 hH2
  have hd : d ≠ 0 := by omega
  have hHd : (H : ℝ) ^ d ≤ X := by
    have h0 : (0 : ℝ) ≤ H := Nat.cast_nonneg H
    calc (H : ℝ) ^ d ≤ (X ^ (1 / (d : ℝ))) ^ d := pow_le_pow_left₀ h0 hH2 d
      _ = X := by rw [one_div]; exact Real.rpow_inv_natCast_pow (by linarith) hd
  have hHnat : 1 ≤ H := by exact_mod_cast (Real.one_le_rpow hX1 hη.le).trans hH1
  have hWH : primorial (w X) ≤ H := by exact_mod_cast hWX.trans (hlη.trans hH1)
  rw [avgPow_two_eq]
  refine (wtrickBU_to_goal d k (w X) hk hkd X H (hWX.trans hlX) hHnat hHd hWH).trans ?_
  have h0 := errW_le_errBound d d (w X) hη hX1 H hWX hH1
  have h1 : CS d * VmaxAllBU d k (w X) X H ≤ CS d * (ε / (2 * (CS d + 1))) :=
    mul_le_mul_of_nonneg_left (hV H hH1 hH2) hC
  have h2 : CS d * (ε / (2 * (CS d + 1))) ≤ ε / 2 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  linarith

end H4P.HL.C3.R5BU
