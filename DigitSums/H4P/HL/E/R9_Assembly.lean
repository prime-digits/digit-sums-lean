import DigitSums.H4P.HL.E.R9_Top
import DigitSums.H4P.HL.E.R9_Requested

/-!
# Node R9 (Duet E seat): `lem:transfer-T1` from its sub-nodes (Step 4 bookkeeping and Step 6)

Paper v7.3, proof of `lem:transfer-T1`, l.345 (end of Step 4: `C_* = 3C`,
`G̃_j = C_*^{-1} f'_j 1_{[N_*]}`) and l.349 (Step 6, the cutoff).

* `pelG_smul` — Peluse's operator is homogeneous of degree `|J_k| = d - k + 2`.
* `transferLemma_of` — **`lem:transfer-T1` (`TransferLemma`) from `ModelStep` (Steps 1–5) and
  `StripBound` (Step 6's strip average)**. This proves Step 6 and the final constant
  bookkeeping of Step 4: with `C_* = 3C`, `|Λ(G̃)| = C_*^{-(d-k+2)} |Λ(f'1)| ≥ C_*^{-(d+1)} δ/2`,
  and `‖G_k - C_* G̃_k‖² ≤ (interior) + (13C)² (strip)`.
* `transferT1_of_subnodes` — R15's `TransferT1` from the sub-node statements, R8's domination,
  the size facts, and the two requested Inputs (through the open node `ModelStepFromInputs`).
-/

open Finset Filter Real
open H4P.SpecHL H4P.HL2a H4P.HL H4P.HL.C3 H4P.HL.D.R15 H4P.HL.D.R8

namespace H4P.HL.E.R9

/-- Peluse's operator is homogeneous: `Λ(cF) = c^{|J|+1} Λ(F)`, `J = [k, d]`. -/
theorem pelG_smul (d k w H r : ℕ) (c : ℝ) (F : ℕ → ℤ → ℝ)
    (hF : ∀ x, x ∉ Icc (1 : ℤ) (Ns d w H) → F 0 x = 0) :
    pelG d k w H r (fun j n => c * F j n) = c ^ ((Icc k d).card + 1) * pelG d k w H r F := by
  have h0 : ∀ x, x ∉ Icc (1 : ℤ) (Ns d w H) → c * F 0 x = 0 := fun x hx => by
    rw [hF x hx, mul_zero]
  unfold pelG
  beta_reduce
  rw [pelOp_eq_sum _ _ _ _ (fun x => c * F 0 x) _ h0, pelOp_eq_sum _ _ _ _ _ _ hF]
  have h : ∀ x : ℤ, ∀ m : ℕ, c * F 0 x * ∏ i ∈ Icc k d, c * F i (x + Ppoly (primorial w) r i m) =
      c ^ ((Icc k d).card + 1) * (F 0 x * ∏ i ∈ Icc k d, F i (x + Ppoly (primorial w) r i m)) := by
    intro x m
    rw [prod_mul_distrib, prod_const, pow_succ]
    ring
  simp only [h, ← mul_sum]
  ring

/-- **`lem:transfer-T1` from its sub-nodes.** For `1 ≤ k ≤ d` and `C ≥ 1`: `ModelStep` (Steps
1–5) and `StripBound` (Step 6's strip average) give `TransferLemma` with `C_* = 3C`. -/
theorem transferLemma_of (K : KappaData) (κ : ℝ) (χ : ℝ → ℝ) (d k : ℕ) (η C : ℝ)
    (w : ℝ → ℕ) (hk : 1 ≤ k) (hkd : k ≤ d) (hC : 1 ≤ C)
    (hsz : SizeOK κ d η w) (hM : ModelStep K κ χ d k η C w) (hS : StripBound K κ χ d k η w) :
    TransferLemma K κ χ d k η C w := by
  refine ⟨3 * C, by linarith, fun δ hδ _ ε hε _ => ?_⟩
  have hC0 : 0 < C := by linarith
  have h3C : (3 * C) ≠ 0 := by positivity
  have hcpos : 0 < (3 * C)⁻¹ := by positivity
  have hcinv : (3 * C)⁻¹ * (3 * C) = 1 := inv_mul_cancel₀ h3C
  have hc1 : (3 * C)⁻¹ ≤ 1 := by nlinarith
  have hε₂ : 0 < min (δ / 2) (ε / 2) := lt_min (by linarith) (by linarith)
  have h13 : (0 : ℝ) < (13 * C) ^ 2 := by positivity
  have hε₃ : 0 < ε / (2 * (13 * C) ^ 2) := by positivity
  filter_upwards [hM _ hε₂, hS _ hε₃, hsz] with X hMX hSX hszX
  intro H b r hv y hy u hu G hG hδG
  obtain ⟨-, -, hR, -⟩ := hszX H b r hv
  obtain ⟨f', hf'b, hf'Λ, hf'U⟩ := hMX H b r hv y hy u hu G hG
  have hkJ : k ∈ Jk d k := mem_insert_of_mem (mem_Icc.2 ⟨le_rfl, hkd⟩)
  refine ⟨fun j n => (3 * C)⁻¹ * (f' j n * indN (Ns d (w X) H) n), ?_, ?_, ?_⟩
  · unfold Bounded1
    refine ⟨fun j n => ?_, fun j n hn => ?_⟩
    -- `G̃` is `1`-bounded
    rw [abs_mul, abs_mul, abs_of_pos hcpos]
    calc (3 * C)⁻¹ * (|f' j n| * |indN (Ns d (w X) H) n|)
        ≤ (3 * C)⁻¹ * (3 * C * 1) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul (hf'b j n) (abs_indN_le _ _) (abs_nonneg _) (by linarith)) hcpos.le
      _ = 1 := by rw [mul_one, hcinv]
    -- `G̃` is supported on `[N_*]`
    show (3 * C)⁻¹ * (f' j n * indN (Ns d (w X) H) n) = 0
    rw [indN_eq_zero hn]; ring
  · -- Step 4: `|Λ(G̃)| ≥ ½ C_*^{-(d+1)} δ`
    have hF0 : ∀ x, x ∉ Icc (1 : ℤ) (Ns d (w X) H) →
        (fun j n => f' j n * indN (Ns d (w X) H) n) 0 x = 0 :=
      fun x hx => by simp only [indN_eq_zero hx, mul_zero]
    have hsm := pelG_smul d k (w X) H r (3 * C)⁻¹ (fun j n => f' j n * indN (Ns d (w X) H) n) hF0
    have hF : δ / 2 ≤ |pelG d k (w X) H r (fun j n => f' j n * indN (Ns d (w X) H) n)| := by
      have h1 := abs_sub_abs_le_abs_sub (pelG d k (w X) H r G)
        (pelG d k (w X) H r (fun j n => f' j n * indN (Ns d (w X) H) n))
      have h2 := min_le_left (δ / 2) (ε / 2)
      linarith
    have he : (Icc k d).card + 1 ≤ d + 1 := by rw [Nat.card_Icc]; omega
    have hpow : (3 * C)⁻¹ ^ (d + 1) ≤ (3 * C)⁻¹ ^ ((Icc k d).card + 1) :=
      pow_le_pow_of_le_one hcpos.le hc1 he
    show ((3 * C) ^ (d + 1))⁻¹ * δ / 2 ≤
      |pelG d k (w X) H r (fun j n => (3 * C)⁻¹ * (f' j n * indN (Ns d (w X) H) n))|
    rw [hsm, abs_mul, abs_of_nonneg (pow_nonneg hcpos.le _)]
    calc ((3 * C) ^ (d + 1))⁻¹ * δ / 2 = (3 * C)⁻¹ ^ (d + 1) * (δ / 2) := by rw [inv_pow]; ring
      _ ≤ (3 * C)⁻¹ ^ ((Icc k d).card + 1) * (δ / 2) :=
          mul_le_mul_of_nonneg_right hpow (by linarith)
      _ ≤ (3 * C)⁻¹ ^ ((Icc k d).card + 1) *
            |pelG d k (w X) H r (fun j n => f' j n * indN (Ns d (w X) H) n)| :=
          mul_le_mul_of_nonneg_left hF (pow_nonneg hcpos.le _)
  · -- Step 6: the cutoff
    intro q hq hqM
    set N := Ns d (w X) H with hNdef
    set L := L0 K κ k (w X) H with hLdef
    -- `h = G_k - C_* G̃_k = (G_k - f'_k) 1_{[N_*]}`
    have hfun : (fun n => G k n - 3 * C * ((3 * C)⁻¹ * (f' k n * indN N n))) =
        fun n => (G k n - f' k n) * indN N n := by
      funext n
      by_cases hn : n ∈ Icc (1 : ℤ) N
      · rw [indN_eq_one (mem_Icc.1 hn)]
        have h3 : 3 * C * (3 * C)⁻¹ = 1 := mul_inv_cancel₀ h3C
        linear_combination (-(f' k n)) * h3
      · rw [indN_eq_zero hn, hG.2 k hkJ n hn]
        ring
    show U1sq N q L (fun n => G k n - 3 * C * ((3 * C)⁻¹ * (f' k n * indN N n))) ≤ ε
    rw [hfun]
    set h : ℤ → ℝ := fun n => (G k n - f' k n) * indN N n with hhdef
    set m : ℤ → ℝ := fun n => mu χ κ (w X) H b r k y u n * indN N n with hmdef
    -- split into interior and strip
    have hsplit : U1sq N q L h =
        (1 / (N : ℝ)) * ∑ x ∈ (U1win N q L).filter (fun x => 1 ≤ x ∧ x + ((q * L : ℕ) : ℤ) ≤ N),
          avgL q L h x ^ 2 +
        (1 / (N : ℝ)) * ∑ x ∈ strip N q L, avgL q L h x ^ 2 := by
      unfold U1sq strip
      rw [← mul_add, sum_filter_add_sum_filter_not]
    -- interior: `h` agrees with `g = G_k - f'_k`
    have hint : ∀ x ∈ (U1win N q L).filter (fun x => 1 ≤ x ∧ x + ((q * L : ℕ) : ℤ) ≤ N),
        avgL q L h x = avgL q L (fun n => G k n - f' k n) x := by
      intro x hx
      obtain ⟨_, hx1, hx2⟩ := mem_filter.1 hx
      unfold avgL
      congr 1
      refine sum_congr rfl fun t ht => ?_
      have ht' := mem_Icc.1 ht
      have hq0 : (0 : ℤ) ≤ (q : ℤ) * t := by positivity
      have hqt : (q : ℤ) * t ≤ ((q * L : ℕ) : ℤ) := by
        push_cast
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast ht'.2) (by positivity)
      have hind : indN N (x + (q : ℤ) * t) = 1 := indN_eq_one ⟨by omega, by omega⟩
      simp only [hhdef, hind, mul_one]
    have hin : (1 / (N : ℝ)) * ∑ x ∈ (U1win N q L).filter
        (fun x => 1 ≤ x ∧ x + ((q * L : ℕ) : ℤ) ≤ N), avgL q L h x ^ 2 =
        IntU1 N q L (fun n => G k n - f' k n) := by
      unfold IntU1
      congr 1
      exact sum_congr rfl fun x hx => by rw [hint x hx]
    -- strip: `|h| ≤ 13 C μ 1_{[N_*]}`
    have hpt : ∀ n, |h n| ≤ 13 * C * m n := by
      intro n
      simp only [hhdef, hmdef]
      by_cases hn : n ∈ Icc (1 : ℤ) N
      · rw [indN_eq_one (mem_Icc.1 hn), mul_one, mul_one]
        have hμ : 1 / 4 ≤ mu χ κ (w X) H b r k y u n := by
          unfold mu; exact muP_ge χ (w X) _ hR _ _ _
        obtain ⟨a1, a2⟩ := abs_le.1 (hG.1 k hkJ n)
        obtain ⟨b1, b2⟩ := abs_le.1 (hf'b k n)
        have h3 : 3 * C ≤ 12 * C * mu χ κ (w X) H b r k y u n := by nlinarith
        exact abs_le.2 ⟨by linarith, by linarith⟩
      · rw [indN_eq_zero hn, mul_zero, mul_zero, mul_zero, abs_zero]
    have havg : ∀ x, |avgL q L h x| ≤ 13 * C * avgL q L m x := by
      intro x
      unfold avgL
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (L : ℝ))]
      calc 1 / (L : ℝ) * |∑ t ∈ Icc 1 L, h (x + (q : ℤ) * t)|
          ≤ 1 / (L : ℝ) * ∑ t ∈ Icc 1 L, |h (x + (q : ℤ) * t)| :=
            mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)
        _ ≤ 1 / (L : ℝ) * ∑ t ∈ Icc 1 L, 13 * C * m (x + (q : ℤ) * t) :=
            mul_le_mul_of_nonneg_left (sum_le_sum fun t _ => hpt _) (by positivity)
        _ = 13 * C * (1 / (L : ℝ) * ∑ t ∈ Icc 1 L, m (x + (q : ℤ) * t)) := by
            rw [← mul_sum]; ring
    have hsq : ∀ x, avgL q L h x ^ 2 ≤ (13 * C) ^ 2 * avgL q L m x ^ 2 := by
      intro x
      rw [← sq_abs, ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (havg x) 2
    have hstrip : (1 / (N : ℝ)) * ∑ x ∈ strip N q L, avgL q L h x ^ 2 ≤ ε / 2 := by
      calc (1 / (N : ℝ)) * ∑ x ∈ strip N q L, avgL q L h x ^ 2
          ≤ (1 / (N : ℝ)) * ∑ x ∈ strip N q L, (13 * C) ^ 2 * avgL q L m x ^ 2 :=
            mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => hsq x) (by positivity)
        _ = (13 * C) ^ 2 * ((1 / (N : ℝ)) * ∑ x ∈ strip N q L, avgL q L m x ^ 2) := by
            rw [← mul_sum]; ring
        _ ≤ (13 * C) ^ 2 * (ε / (2 * (13 * C) ^ 2)) :=
            mul_le_mul_of_nonneg_left (hSX H b r hv y hy u hu q hq hqM) h13.le
        _ = ε / 2 := by field_simp
    have hU := hf'U q hq hqM
    have h2 := min_le_right (δ / 2) (ε / 2)
    rw [hsplit, hin]
    linarith

/-- **The open core of R9 (nodes R9.1–R9.5, see the plan in the report), as an implication from
the two requested Inputs**: TZ18 Thm 2.6 and TZ18 Thm 3.5 give `ModelStep`. -/
def ModelStepFromInputs (K : KappaData) (κ : ℝ) (χ : ℝ → ℝ) (d k : ℕ) (η C : ℝ)
    (w : ℝ → ℕ) : Prop :=
  Requested.TZ18_Thm2_6 → Requested.TZ18_Thm3_5 → ModelStep K κ χ d k η C w

/-- **R15's `TransferT1` from the R9 sub-nodes, R8's domination, the size facts and the two
requested Inputs.** -/
theorem transferT1_of_subnodes (K : KappaData) (κ : ℝ) (χ : ℝ → ℝ) (d k : ℕ) (η C : ℝ)
    (w : ℝ → ℕ) (hd : 1 ≤ d) (hk : 1 ≤ k) (hkd : k ≤ d) (hC : 1 ≤ C)
    (hI1 : Requested.TZ18_Thm2_6) (hI2 : Requested.TZ18_Thm3_5)
    (hModel : ModelStepFromInputs K κ χ d k η C w) (hS : StripBound K κ χ d k η w)
    (hD : R8Dom χ κ d k η C w) (hsz : SizeOK κ d η w) :
    TransferT1 K κ d k η w :=
  transferT1_of K κ χ d k η C w hd hk
    (transferLemma_of K κ χ d k η C w hk hkd hC hsz (hModel hI1 hI2) hS) hD hsz

end H4P.HL.E.R9
