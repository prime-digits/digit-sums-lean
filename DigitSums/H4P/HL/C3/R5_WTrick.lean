import DigitSums.H4P.HL2a_WTrick

/-!
# R5 — the `W`-trick (top-down, `sec:telescoping`)

Paper: `notes/duet/out/lean-h4c/final-papers/v7.1/H4-final-v7.1.tex`, lines 300–328:

> Fix `k ∈ {2,…,d}` and `w ≥ d+2`. Split `x ≡ b (mod W)` and `h ≡ r (mod W)`. Only admissible
> pairs `(b, r) mod W` with `(b + r^j, W) = 1` for all `0 ≤ j ≤ d` contribute (up to `O(X^{-1/2})`
> from prime powers dividing `W`). For each `r mod W`, the number of admissible `b mod W` is
> `W ∏_{p≤w}(1 - ν_p(r)/p) = φ(W)^{d+1} W^{-d} 𝔖_{d,w}(r)`, where
> `𝔖_{d,w}(r) = ∏_{p≤w} (1-ν_p(r)/p)/(1-1/p)^{d+1}`. Applying Cauchy–Schwarz over the admissible
> `b mod W` inside the `x`-sum yields exact cancellation of `(W/φ(W))^{2(d+1)}`:
> `H⁻¹ ∑_{1≤h≤H} |T_{d,k}(X;h) - T_{d,k-1}(X;h)|² ≤ W⁻¹ ∑_{r mod W} 𝔖_{d,w}(r)² max_{b adm} Ṽ_k(X;b,r,w) + o_w(1)`,
> where `X' = X/W`, `H' = H/W`, `b_j = b + r^j`, `Λ̃_j(n) = (φ(W)/W) Λ'(Wn + b_j)`,
> `f(n) = Λ̃_k(n) - 1`, `P_j(m) = ((Wm + r)^j - r^j)/W ∈ ℤ[m]` (eq:P-def), and (eq:Vk-def)
> `Ṽ_k(X;b,r,w) = H'⁻¹ ∑_{m=1}^{H'} |X'⁻¹ ∑_{x'∈(X',2X']} (∏_{j=0}^{k-1} Λ̃_j(x'+P_j(m))) f(x'+P_k(m))|²`.
> Since `W^{-1} ∑_{r mod W} 𝔖_{d,w}(r)² ≪_d 1` uniformly in `w`, (eq:telescope-goal) reduces to
> (eq:Vk-goal) `lim_{w→∞} limsup_{X→∞} max_{(b,r) adm} Ṽ_k(X;b,r,w) = 0`.

This node re-uses Duet A's proved files `HL2a_WTrickCRT` / `HL2a_WTrick` (v3 text, identical in
substance to v7.1 l.300–328) and states the node in the v7.1 form, in namespace `H4P.HL.C3`.

## Main results
* `Vtilde` — `Ṽ_k(X;b,r,w)` written out exactly as eq:Vk-def (with `LamTilde = Λ̃_j`, `Pj = P_j`,
  `fk = f`), and `Vtilde_eq : Vtilde = H4P.HL2a.Vk`.
* (a) `adm_count` — `#{b mod W adm} = W ∏_{p≤w}(1-ν_p(r)/p) = φ(W)^{d+1} W^{-d} 𝔖_{d,w}(r)`.
* (b) `SdLoc_sq_mean_le_C` — `W^{-1} ∑_{r<W} 𝔖_{d,w}(r)² ≤ CS d` for every `w` (`CS d` depends on `d`
  only).
* (c) `wtrick_display` — the displayed inequality with `max_{b adm} Ṽ_k` (`VmaxB`) and the explicit
  error `errW d k w X H` (Duet A) in place of `o_w(1)`; hypotheses `1 ≤ k ≤ d`, `W ≤ X`, `H ≥ 1`,
  `H^d ≤ X`.
* `wtrick_to_Vk_goal` — `… ≤ CS d · max_{(b,r) adm} Ṽ_k + errW` (the reduction to eq:Vk-goal).
* `errW_le` / `errW_tendsto_uniform` — the error is `o(1)` as `X → ∞` uniformly in `w`, as long as
  `W ≤ log 4X` and `H ≥ X^η` (`η > 0`): this covers fixed `w` (`fixed_w_small`) and the slowly
  growing `w(X)` of `sec:bottom-up` (`W ≤ (log log X)^{1/100}`).
* `telescope_goal_of_Vk_goal` — eq:Vk-goal ⇒ eq:telescope-goal, in the `∀ ε > 0, ∀ᶠ w, ∀ᶠ X`
  form that `H4P.HL.telescope_reduction` (`HL_Telescope`) consumes.
* `telescope_goal_of_Vk_goal_wX` — the same with `w = w(X)` (`W(X) ≤ log 4X`): if
  `max_{(b,r)} Ṽ_k(X;b,r,w(X)) → 0` then `H⁻¹∑_h |T_{d,k} - T_{d,k-1}|² → 0`.

Reading choices (as in Duet A): R0 (`shift h 0 = 0`, so `b_0 = b`, `P_0 = 0`, `ν_p(r)` counts
`{0, r, …, r^d}`); `Λ' = Λ·1_{prime}`; `(X', 2X']` is `win X'`; `∑_{m=1}^{H'}` is over
`1 ≤ m ≤ ⌊H'⌋` with normaliser `H' = H/W`; `max` over an empty set of admissible `b` is `0`
(then `𝔖_{d,w}(r) = 0` anyway); `|·|²` of a real number is its square.
-/

open Finset Filter Topology

namespace H4P.HL.C3

open H4P.SpecHL H4P.HL2a

/-! ### Definitions (eq:P-def, eq:Vk-def) -/

/-- `P_j(m) = ((Wm + r)^j - r^j)/W` (eq:P-def), `W = ∏_{p ≤ w} p`, R0 at `j = 0`. -/
def Pj (w r j m : ℕ) : ℕ := (shift (primorial w * m + r) j - shift r j) / primorial w

/-- `Λ̃_j(n) = (φ(W)/W) Λ'(Wn + b_j)`, `b_j = b + r^j` (R0: `b_0 = b`), `Λ'` prime-only. -/
noncomputable def LamTilde (w b r j n : ℕ) : ℝ :=
  ((Nat.totient (primorial w) : ℝ) / primorial w) * vMp (primorial w * n + (b + shift r j))

/-- `f(n) = Λ̃_k(n) - 1`. -/
noncomputable def fk (w b r k n : ℕ) : ℝ := LamTilde w b r k n - 1

/-- **eq:Vk-def (l.317–320).** `Ṽ_k(X;b,r,w) = H'⁻¹ ∑_{m=1}^{H'} |X'⁻¹ ∑_{x' ∈ (X',2X']}
(∏_{j=0}^{k-1} Λ̃_j(x'+P_j(m))) f(x'+P_k(m))|²`, `X' = X/W`, `H' = H/W`. -/
noncomputable def Vtilde (k w : ℕ) (X : ℝ) (H b r : ℕ) : ℝ :=
  (1 / ((H : ℝ) / primorial w)) * ∑ m ∈ Icc 1 ⌊(H : ℝ) / primorial w⌋₊,
    ((1 / (X / primorial w)) * ∑ x' ∈ win (X / primorial w),
      (∏ j ∈ range k, LamTilde w b r j (x' + Pj w r j m)) * fk w b r k (x' + Pj w r k m)) ^ 2

theorem LamTilde_eq (w b r j n : ℕ) : LamTilde w b r j n = LamT w (b + shift r j) n := by
  unfold LamTilde LamT rho; rw [inv_div]

theorem Vtilde_eq (k w : ℕ) (X : ℝ) (H b r : ℕ) : Vtilde k w X H b r = Vk k w X H b r := by
  unfold Vtilde Vk Aavg summ
  congr 1
  rw [← Finset.Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  refine sum_congr rfl fun m _ => ?_
  rw [add_comm 1 m]
  simp only [fk, LamTilde_eq, Pj, PN]

theorem Vtilde_nonneg (k w : ℕ) (X : ℝ) (H b r : ℕ) : 0 ≤ Vtilde k w X H b r := by
  unfold Vtilde
  refine mul_nonneg ?_ (sum_nonneg fun _ _ => sq_nonneg _)
  have : (0 : ℝ) ≤ primorial w := Nat.cast_nonneg _
  positivity

/-! ### (a) The admissible count (l.306) -/

/-- **(a)** For each `r`, `#{b mod W : (b + r^j, W) = 1 ∀ 0 ≤ j ≤ d} = W ∏_{p≤w}(1-ν_p(r)/p)
= φ(W)^{d+1} W^{-d} 𝔖_{d,w}(r)` (CRT over `p ≤ w`). -/
theorem adm_count (d w r : ℕ) :
    ((admSet d w r).card : ℝ) = (primorial w : ℝ) * ∏ p ∈ primesUpTo w, (1 - (nu d r p : ℝ) / p) ∧
      ((admSet d w r).card : ℝ) =
        (Nat.totient (primorial w) : ℝ) ^ (d + 1) * ((primorial w : ℝ) ^ d)⁻¹ * SdLoc d w r :=
  card_admSet_real d w r

/-- Membership in `admSet`: `b < W` and `(b + r^j, W) = 1` for all `0 ≤ j ≤ d`. -/
theorem mem_admSet (d w r b : ℕ) :
    b ∈ admSet d w r ↔ b < primorial w ∧
      ∀ j ∈ range (d + 1), Nat.Coprime (b + shift r j) (primorial w) := by
  unfold admSet; rw [mem_filter, mem_range]

/-! ### (b) The second moment of `𝔖_{d,w}`, uniformly in `w` (l.325) -/

/-- The constant `C_d` (depends on `d` only; explicitly `4^{4(d+1)^2} e^{2(d+1)^2(2d+1)}` works,
see `HL2a_WTrickCRT.SdLoc_sq_mean_le`). -/
noncomputable def CS (d : ℕ) : ℝ := Classical.choose (SdLoc_sq_mean_le d)

/-- **(b)** `W^{-1} ∑_{r mod W} 𝔖_{d,w}(r)² ≤ C_d` for every `w`. -/
theorem SdLoc_sq_mean_le_C (d w : ℕ) :
    (1 / (primorial w : ℝ)) * ∑ r ∈ range (primorial w), SdLoc d w r ^ 2 ≤ CS d :=
  Classical.choose_spec (SdLoc_sq_mean_le d) w

theorem CS_nonneg (d : ℕ) : 0 ≤ CS d :=
  le_trans (by
    have : (0 : ℝ) ≤ primorial 0 := Nat.cast_nonneg _
    exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => sq_nonneg _)) (SdLoc_sq_mean_le_C d 0)

/-! ### The maxima over admissible `b` and over admissible pairs `(b, r)` -/

/-- `max_{b adm for r} Ṽ_k(X;b,r,w)` (`0` if there is no admissible `b`). -/
noncomputable def VmaxB (d k w : ℕ) (X : ℝ) (H r : ℕ) : ℝ :=
  if h : (admSet d w r).Nonempty then (admSet d w r).sup' h (fun b => Vtilde k w X H b r) else 0

theorem le_VmaxB (d k w : ℕ) (X : ℝ) (H r b : ℕ) (hb : b ∈ admSet d w r) :
    Vtilde k w X H b r ≤ VmaxB d k w X H r := by
  unfold VmaxB; rw [dif_pos ⟨b, hb⟩]
  exact le_sup' (fun b => Vtilde k w X H b r) hb

/-- `VmaxB` is attained (it is the maximum, not just an upper bound). -/
theorem VmaxB_attained (d k w : ℕ) (X : ℝ) (H r : ℕ) (hne : (admSet d w r).Nonempty) :
    ∃ b ∈ admSet d w r, VmaxB d k w X H r = Vtilde k w X H b r := by
  unfold VmaxB; rw [dif_pos hne]
  exact exists_mem_eq_sup' hne _

theorem VmaxB_nonneg (d k w : ℕ) (X : ℝ) (H r : ℕ) : 0 ≤ VmaxB d k w X H r := by
  by_cases hne : (admSet d w r).Nonempty
  · obtain ⟨b, hb, he⟩ := VmaxB_attained d k w X H r hne
    rw [he]; exact Vtilde_nonneg _ _ _ _ _ _
  · unfold VmaxB; rw [dif_neg hne]

/-- The admissible pairs `(r, b) mod W`. -/
def admPairs (d w : ℕ) : Finset (ℕ × ℕ) :=
  (range (primorial w) ×ˢ range (primorial w)).filter (fun p => p.2 ∈ admSet d w p.1)

/-- `max_{(b,r) adm} Ṽ_k(X;b,r,w)` (the quantity of eq:Vk-goal; `0` if there is no pair). -/
noncomputable def VmaxAll (d k w : ℕ) (X : ℝ) (H : ℕ) : ℝ :=
  if h : (admPairs d w).Nonempty then (admPairs d w).sup' h (fun p => Vtilde k w X H p.2 p.1)
  else 0

theorem le_VmaxAll (d k w : ℕ) (X : ℝ) (H r b : ℕ) (hr : r < primorial w)
    (hb : b ∈ admSet d w r) : Vtilde k w X H b r ≤ VmaxAll d k w X H := by
  have hp : (r, b) ∈ admPairs d w := by
    unfold admPairs
    exact mem_filter.2 ⟨mem_product.2 ⟨mem_range.2 hr, mem_range.2 ((mem_admSet d w r b).1 hb).1⟩,
      hb⟩
  unfold VmaxAll; rw [dif_pos ⟨_, hp⟩]
  exact le_sup' (fun p : ℕ × ℕ => Vtilde k w X H p.2 p.1) hp

theorem VmaxAll_nonneg (d k w : ℕ) (X : ℝ) (H : ℕ) : 0 ≤ VmaxAll d k w X H := by
  by_cases hne : (admPairs d w).Nonempty
  · obtain ⟨p, hp⟩ := hne
    have hp' := mem_filter.1 hp
    exact (Vtilde_nonneg _ _ _ _ _ _).trans
      (le_VmaxAll d k w X H p.1 p.2 (mem_range.1 (mem_product.1 hp'.1).1) hp'.2)
  · unfold VmaxAll; rw [dif_neg hne]

theorem VmaxB_le_VmaxAll (d k w : ℕ) (X : ℝ) (H r : ℕ) (hr : r < primorial w) :
    VmaxB d k w X H r ≤ VmaxAll d k w X H := by
  by_cases hne : (admSet d w r).Nonempty
  · obtain ⟨b, hb, he⟩ := VmaxB_attained d k w X H r hne
    rw [he]; exact le_VmaxAll d k w X H r b hr hb
  · unfold VmaxB; rw [dif_neg hne]; exact VmaxAll_nonneg _ _ _ _ _

/-! ### (c) The Cauchy–Schwarz reduction (the display of l.307–310) -/

/-- **(c) The display of l.307–310**, with the `o_w(1)` made explicit as `errW d k w X H`
(`= 4 W R² B²/H + E₁(4RB + E₁)`, `R = (W/φ(W))^{d+1}`, `B = 2 L^{k+1}`,
`E₁ = 4R(9(k+1)+W) L^{k+2}/√X`, `L = log 4X`):
`H⁻¹ ∑_{1≤h≤H} |T_{d,k}(X;h) - T_{d,k-1}(X;h)|² ≤
  W⁻¹ ∑_{r mod W} 𝔖_{d,w}(r)² max_{b adm} Ṽ_k(X;b,r,w) + errW`. -/
theorem wtrick_display (d k w : ℕ) (hk : 1 ≤ k) (hkd : k ≤ d) (X : ℝ) (H : ℕ)
    (hWX : (primorial w : ℝ) ≤ X) (hH : 1 ≤ H) (hHX : (H : ℝ) ^ d ≤ X) :
    (1 / (H : ℝ)) * ∑ h ∈ Icc 1 H, (H4P.HL.Tdk d k w X h - H4P.HL.Tdk d (k - 1) w X h) ^ 2 ≤
      (1 / (primorial w : ℝ)) * ∑ r ∈ range (primorial w), SdLoc d w r ^ 2 * VmaxB d k w X H r +
        errW d k w X H :=
  wtrick_reduction d k w hk hkd X H hWX hH hHX (VmaxB d k w X H) fun r _ b hb => by
    rw [← Vtilde_eq]; exact le_VmaxB d k w X H r b hb

/-- **Reduction to eq:Vk-goal (l.325–328).**
`H⁻¹ ∑_h |T_{d,k} - T_{d,k-1}|² ≤ C_d · max_{(b,r) adm} Ṽ_k(X;b,r,w) + errW`. -/
theorem wtrick_to_Vk_goal (d k w : ℕ) (hk : 1 ≤ k) (hkd : k ≤ d) (X : ℝ) (H : ℕ)
    (hWX : (primorial w : ℝ) ≤ X) (hH : 1 ≤ H) (hHX : (H : ℝ) ^ d ≤ X) :
    (1 / (H : ℝ)) * ∑ h ∈ Icc 1 H, (H4P.HL.Tdk d k w X h - H4P.HL.Tdk d (k - 1) w X h) ^ 2 ≤
      CS d * VmaxAll d k w X H + errW d k w X H := by
  refine le_trans (wtrick_display d k w hk hkd X H hWX hH hHX) (add_le_add ?_ le_rfl)
  have hV := VmaxAll_nonneg d k w X H
  calc (1 / (primorial w : ℝ)) * ∑ r ∈ range (primorial w), SdLoc d w r ^ 2 * VmaxB d k w X H r
      ≤ (1 / (primorial w : ℝ)) * ∑ r ∈ range (primorial w), SdLoc d w r ^ 2 * VmaxAll d k w X H := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun r hr => ?_) (by positivity)
        exact mul_le_mul_of_nonneg_left (VmaxB_le_VmaxAll d k w X H r (mem_range.1 hr))
          (sq_nonneg _)
    _ = ((1 / (primorial w : ℝ)) * ∑ r ∈ range (primorial w), SdLoc d w r ^ 2) *
          VmaxAll d k w X H := by rw [← sum_mul, mul_assoc]
    _ ≤ CS d * VmaxAll d k w X H := mul_le_mul_of_nonneg_right (SdLoc_sq_mean_le_C d w) hV

/-! ### The error is `o(1)`, uniformly in `w` with `W ≤ log 4X` -/

theorem rho_le_primorial (w : ℕ) : rho w ≤ primorial w := by
  unfold rho
  have hφ : (1 : ℝ) ≤ Nat.totient (primorial w) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (totient_primorial_pos w).ne'
  exact div_le_self (Nat.cast_nonneg _) hφ

theorem errW_nonneg (d k w : ℕ) {X : ℝ} (hX : 1 ≤ X) (H : ℕ) : 0 ≤ errW d k w X H := by
  have hL := one_le_log4X hX
  have hρ := rho_pos w
  unfold errW E1w Bw; positivity

/-- Explicit bound: if `X ≥ 1`, `W ≤ L = log 4X` and `H ≥ 1`, then
`errW ≤ 16 L^{2d+2k+5}/H + E₁(8 L^{d+k+2} + E₁)` with `E₁ ≤ 4(9k+10) L^{d+k+4}/√X`. -/
theorem errW_le (d k w : ℕ) {X : ℝ} (hX : 1 ≤ X) (H : ℕ) (hH : 1 ≤ H)
    (hW : (primorial w : ℝ) ≤ Real.log (4 * X)) :
    errW d k w X H ≤ 16 * Real.log (4 * X) ^ (2 * d + 2 * k + 5) / H +
      (4 * (9 * (k : ℝ) + 10) * Real.log (4 * X) ^ (d + k + 4) / Real.sqrt X) *
        (8 * Real.log (4 * X) ^ (d + k + 2) +
          4 * (9 * (k : ℝ) + 10) * Real.log (4 * X) ^ (d + k + 4) / Real.sqrt X) := by
  set L := Real.log (4 * X) with hLdef
  have hL1 : 1 ≤ L := one_le_log4X hX
  have hL0 : 0 ≤ L := by linarith
  have hρ0 : 0 < rho w := rho_pos w
  have hρL : rho w ≤ L := (rho_le_primorial w).trans hW
  have hR : rho w ^ (d + 1) ≤ L ^ (d + 1) := pow_le_pow_left₀ hρ0.le hρL _
  have hR0 : 0 ≤ rho w ^ (d + 1) := by positivity
  have hHr : (0 : ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  have hs : 0 < Real.sqrt X := Real.sqrt_pos.2 (by linarith)
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hW0 : (0 : ℝ) ≤ primorial w := Nat.cast_nonneg _
  -- E₁
  have hE1 : E1w d k w X ≤ 4 * (9 * (k : ℝ) + 10) * L ^ (d + k + 4) / Real.sqrt X := by
    unfold E1w
    rw [← hLdef]
    refine div_le_div_of_nonneg_right ?_ hs.le
    have h1 : 9 * ((k : ℝ) + 1) + (primorial w : ℝ) ≤ (9 * (k : ℝ) + 10) * L := by nlinarith
    calc 4 * rho w ^ (d + 1) * (9 * ((k : ℝ) + 1) + (primorial w : ℝ)) * L ^ (k + 2)
        ≤ 4 * L ^ (d + 1) * ((9 * (k : ℝ) + 10) * L) * L ^ (k + 2) := by gcongr
      _ = 4 * (9 * (k : ℝ) + 10) * L ^ (d + k + 4) := by ring
  have hE10 : 0 ≤ E1w d k w X := by unfold E1w; positivity
  have hRB : 4 * rho w ^ (d + 1) * Bw k X ≤ 8 * L ^ (d + k + 2) := by
    unfold Bw; rw [← hLdef]
    calc 4 * rho w ^ (d + 1) * (2 * L ^ (k + 1)) ≤ 4 * L ^ (d + 1) * (2 * L ^ (k + 1)) := by gcongr
      _ = 8 * L ^ (d + k + 2) := by ring
  have hT1 : 4 * (primorial w : ℝ) * (rho w ^ (d + 1)) ^ 2 * Bw k X ^ 2 / H ≤
      16 * L ^ (2 * d + 2 * k + 5) / H := by
    refine div_le_div_of_nonneg_right ?_ hHr.le
    unfold Bw; rw [← hLdef]
    calc 4 * (primorial w : ℝ) * (rho w ^ (d + 1)) ^ 2 * (2 * L ^ (k + 1)) ^ 2
        ≤ 4 * L * (L ^ (d + 1)) ^ 2 * (2 * L ^ (k + 1)) ^ 2 := by gcongr
      _ = 16 * L ^ (2 * d + 2 * k + 5) := by ring
  unfold errW
  have hBw0 : 0 ≤ Bw k X := by
    unfold Bw; rw [← hLdef]; exact mul_nonneg (by norm_num) (pow_nonneg hL0 _)
  have := mul_le_mul hE1 (add_le_add hRB hE1)
    (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hR0) hBw0) hE10)
    (div_nonneg (mul_nonneg (by positivity) (pow_nonneg hL0 _)) hs.le)
  linarith

/-- For fixed `w`, eventually `W ≤ log 4X` (so `errW_tendsto_uniform` applies to fixed `w`). -/
theorem fixed_w_small (w : ℕ) : ∀ᶠ X : ℝ in atTop, (primorial w : ℝ) ≤ Real.log (4 * X) := by
  have h4 : Tendsto (fun X : ℝ => 4 * X) atTop atTop :=
    Tendsto.const_mul_atTop' (by norm_num) tendsto_id
  exact (Real.tendsto_log_atTop.comp h4).eventually_ge_atTop _

/-- An `H`- and `w`-free majorant of `errW` (see `errW_le_errBound`):
`16 L^{2d+2k+5}/X^η + 8c L^{2d+2k+6}/X^{1/2} + (c L^{d+k+4}/X^{1/2})²`, `c = 4(9k+10)`. -/
noncomputable def errBound (d k : ℕ) (η X : ℝ) : ℝ :=
  16 * (Real.log (4 * X) ^ (2 * d + 2 * k + 5) / X ^ η) +
    (8 * (4 * (9 * (k : ℝ) + 10)) *
        (Real.log (4 * X) ^ (2 * d + 2 * k + 6) / X ^ ((1 : ℝ) / 2)) +
      (4 * (9 * (k : ℝ) + 10)) * (Real.log (4 * X) ^ (d + k + 4) / X ^ ((1 : ℝ) / 2)) *
        ((4 * (9 * (k : ℝ) + 10)) * (Real.log (4 * X) ^ (d + k + 4) / X ^ ((1 : ℝ) / 2))))

theorem errBound_tendsto (d k : ℕ) {η : ℝ} (hη : 0 < η) :
    Tendsto (errBound d k η) atTop (𝓝 0) := by
  set c : ℝ := 4 * (9 * (k : ℝ) + 10)
  have t1 := (tendsto_log_div_rpow (2 * d + 2 * k + 5) hη).const_mul 16
  have t2 := tendsto_log_div_rpow (d + k + 4) (by norm_num : (0 : ℝ) < 1 / 2)
  have t3 := tendsto_log_div_rpow (2 * d + 2 * k + 6) (by norm_num : (0 : ℝ) < 1 / 2)
  have hsum := t1.add ((t3.const_mul (8 * c)).add ((t2.const_mul c).mul (t2.const_mul c)))
  simp only [mul_zero, add_zero] at hsum
  exact hsum

/-- `errW ≤ errBound` whenever `X ≥ 1`, `W ≤ log 4X` and `H ≥ X^η`: the bound is uniform in `w`
and in `H`. -/
theorem errW_le_errBound (d k w : ℕ) {η : ℝ} (hη : 0 < η) {X : ℝ} (hX : 1 ≤ X) (H : ℕ)
    (hW : (primorial w : ℝ) ≤ Real.log (4 * X)) (hHX : X ^ η ≤ (H : ℝ)) :
    errW d k w X H ≤ errBound d k η X := by
  have hXη : 1 ≤ X ^ η := Real.one_le_rpow hX hη.le
  have hH1 : 1 ≤ H := by exact_mod_cast hXη.trans hHX
  refine (errW_le d k w hX H hH1 hW).trans ?_
  set c : ℝ := 4 * (9 * (k : ℝ) + 10)
  set L := Real.log (4 * X)
  have hL1 : 1 ≤ L := one_le_log4X hX
  have hs : 0 < Real.sqrt X := Real.sqrt_pos.2 (by linarith)
  have hsr : Real.sqrt X = X ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow X
  have hXη0 : 0 < X ^ η := by linarith
  have e1 : 16 * L ^ (2 * d + 2 * k + 5) / (H : ℝ) ≤ 16 * (L ^ (2 * d + 2 * k + 5) / X ^ η) := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) hXη0 hHX)
      (by norm_num)
  have e2 : c * L ^ (d + k + 4) / Real.sqrt X * (8 * L ^ (d + k + 2) +
      c * L ^ (d + k + 4) / Real.sqrt X) =
      8 * c * (L ^ (2 * d + 2 * k + 6) / X ^ ((1 : ℝ) / 2)) +
        c * (L ^ (d + k + 4) / X ^ ((1 : ℝ) / 2)) * (c * (L ^ (d + k + 4) / X ^ ((1 : ℝ) / 2))) := by
    rw [← hsr]; field_simp; ring
  unfold errBound
  rw [← e2]; linarith

/-- **The error is `o(1)` uniformly in `w`.** For any `w : ℝ → ℕ` with `W(X) ≤ log 4X` eventually
and any scale `H : ℝ → ℕ` with `H(X) ≥ X^η` (`η > 0`) eventually,
`errW d k (w X) X (H X) → 0` as `X → ∞`. -/
theorem errW_tendsto_uniform (d k : ℕ) {η : ℝ} (hη : 0 < η) (w : ℝ → ℕ) (H : ℝ → ℕ)
    (hW : ∀ᶠ X : ℝ in atTop, (primorial (w X) : ℝ) ≤ Real.log (4 * X))
    (hH : ∀ᶠ X : ℝ in atTop, X ^ η ≤ (H X : ℝ)) :
    Tendsto (fun X => errW d k (w X) X (H X)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (errBound_tendsto d k hη) ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with X hX
    exact errW_nonneg _ _ _ hX _
  · filter_upwards [eventually_ge_atTop 1, hW, hH] with X hX hWX hHX
    exact errW_le_errBound d k (w X) hη hX (H X) hWX hHX

/-- Eventually `log 4X ≤ X^η` (`η > 0`). -/
theorem log4X_le_rpow {η : ℝ} (hη : 0 < η) :
    ∀ᶠ X : ℝ in atTop, Real.log (4 * X) ≤ X ^ η := by
  have := (tendsto_log_div_rpow 1 hη).eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1))
  filter_upwards [this, eventually_gt_atTop 0] with X hX hX0
  rw [pow_one, div_le_one (Real.rpow_pos_of_pos hX0 η)] at hX; exact hX

/-! ### eq:Vk-goal ⇒ eq:telescope-goal -/

theorem avgPow_two_eq (H : ℕ) (g : ℕ → ℝ) :
    avgPow H 2 g = (1 / (H : ℝ)) * ∑ h ∈ Icc 1 H, g h ^ 2 := by
  unfold avgPow
  congr 1; refine sum_congr rfl fun h _ => ?_
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]

/-- **eq:Vk-goal ⇒ eq:telescope-goal (l.325–328), fixed `w`.** In the regime
`X^η ≤ H(X)`, `H(X)^d ≤ X` (`η > 0`): if `lim_{w→∞} limsup_X max_{(b,r) adm} Ṽ_k = 0`
(as `∀ ε > 0, ∀ᶠ w, ∀ᶠ X, VmaxAll ≤ ε`), then `lim_w limsup_X H⁻¹∑_h |T_{d,k}-T_{d,k-1}|² = 0`
in the form consumed by `H4P.HL.telescope_reduction`. -/
theorem telescope_goal_of_Vk_goal (d k : ℕ) (hk : 1 ≤ k) (hkd : k ≤ d) {η : ℝ} (hη : 0 < η)
    (H : ℝ → ℕ) (hH : ∀ᶠ X : ℝ in atTop, X ^ η ≤ (H X : ℝ))
    (hHd : ∀ᶠ X : ℝ in atTop, (H X : ℝ) ^ d ≤ X)
    (hgoal : ∀ ε : ℝ, 0 < ε → ∀ᶠ w in atTop, ∀ᶠ X : ℝ in atTop, VmaxAll d k w X (H X) ≤ ε) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ w in atTop, ∀ᶠ X : ℝ in atTop,
      avgPow (H X) 2 (fun h => H4P.HL.Tdk d k w X h - H4P.HL.Tdk d (k - 1) w X h) ≤ ε := by
  intro ε hε
  have hC := CS_nonneg d
  have hε' : 0 < ε / (2 * (CS d + 1)) := by positivity
  filter_upwards [hgoal _ hε'] with w hw
  have herr := (errW_tendsto_uniform d k hη (fun _ => w) H (fixed_w_small w) hH).eventually
    (gt_mem_nhds (half_pos hε))
  have hWX : ∀ᶠ X : ℝ in atTop, (primorial w : ℝ) ≤ X := eventually_ge_atTop _
  filter_upwards [hw, herr, hWX, hH, hHd, eventually_ge_atTop 1] with X hV he hW hHX hHd' hX1
  have hH1 : 1 ≤ H X := by exact_mod_cast (Real.one_le_rpow hX1 hη.le).trans hHX
  rw [avgPow_two_eq]
  refine (wtrick_to_Vk_goal d k w hk hkd X (H X) hW hH1 hHd').trans ?_
  have h1 : CS d * VmaxAll d k w X (H X) ≤ CS d * (ε / (2 * (CS d + 1))) :=
    mul_le_mul_of_nonneg_left hV hC
  have h2 : CS d * (ε / (2 * (CS d + 1))) ≤ ε / 2 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  linarith

/-- **The same with `w = w(X)` (as `sec:bottom-up` uses the `W`-trick).** If `W(X) ≤ log 4X`
eventually and `max_{(b,r) adm} Ṽ_k(X;b,r,w(X)) → 0`, then `H⁻¹∑_h |T_{d,k}-T_{d,k-1}|² → 0`
(with `T_{d,k}` built with `w = w(X)`). -/
theorem telescope_goal_of_Vk_goal_wX (d k : ℕ) (hk : 1 ≤ k) (hkd : k ≤ d) {η : ℝ} (hη : 0 < η)
    (H : ℝ → ℕ) (hH : ∀ᶠ X : ℝ in atTop, X ^ η ≤ (H X : ℝ))
    (hHd : ∀ᶠ X : ℝ in atTop, (H X : ℝ) ^ d ≤ X) (w : ℝ → ℕ)
    (hW : ∀ᶠ X : ℝ in atTop, (primorial (w X) : ℝ) ≤ Real.log (4 * X))
    (hgoal : Tendsto (fun X => VmaxAll d k (w X) X (H X)) atTop (𝓝 0)) :
    Tendsto (fun X => avgPow (H X) 2
      (fun h => H4P.HL.Tdk d k (w X) X h - H4P.HL.Tdk d (k - 1) (w X) X h)) atTop (𝓝 0) := by
  have hup := (hgoal.const_mul (CS d)).add (errW_tendsto_uniform d k hη w H hW hH)
  simp only [mul_zero, add_zero] at hup
  have hlogX : ∀ᶠ X : ℝ in atTop, Real.log (4 * X) ≤ X := by
    filter_upwards [log4X_le_rpow (η := 1) one_pos] with X hX
    rwa [Real.rpow_one] at hX
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards with X
    rw [avgPow_two_eq]
    exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => sq_nonneg _)
  · filter_upwards [hW, hlogX, hH, hHd, eventually_ge_atTop 1] with X hWX hlX hHX hHd' hX1
    have hH1 : 1 ≤ H X := by exact_mod_cast (Real.one_le_rpow hX1 hη.le).trans hHX
    rw [avgPow_two_eq]
    exact wtrick_to_Vk_goal d k (w X) hk hkd X (H X) (hWX.trans hlX) hH1 hHd'

end H4P.HL.C3
