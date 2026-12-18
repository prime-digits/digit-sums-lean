import Mathlib
import DigitSums.H1.RedMCauchyY
import DigitSums.H1.RedMSqDiscard

/-!
# Trivial bound for `G(q₁, q₂)` and discard of large `g = (q₁, q₂)` (`prop:both`, ll. 2115–2117)

Source: `/tmp/final/P1.tex`, proof of `prop:both`, ll. 2115–2117: "For `g ≍ D` the trivial bound
is `≪ (1/D + 1/A)(1 + L₀/D)` by compatibility of the two `m` variables and interval counting.
Discard `g > N^{2ε} √L₀` at power cost."

* `norm_cauchyG_le`: for units `b_q`, `|c_m| ≤ M_c` on `m ∼ A`, `0 ≤ V ≤ V_m` on `Y' ⊆ [0, Y_m]`:
  `|G(q₁,q₂)| ≤ M_c² V_m (A + 1)(A/g + 2)(Y_m/l + 2)`, `g = (q₁,q₂)`, `l = [q₁,q₂]`
  (the pair `(m, m')` must satisfy `m' b_{q₁} ≡ m b_{q₂} (mod g)`, and then `y` lies in one class
  modulo `l`).
* `cauchyG_large_gcd`: for `Q, D₀ ≥ 1`,
  `Σ_{q₁,q₂∼Q, (q₁,q₂) > D₀} |G(q₁,q₂)|
    ≤ 16 M_c² V_m (A + 1)(2AY_m/D₀ + 4AQ²/D₀² + 4QY_m/D₀ + 8Q²/D₀)`.
  After the normalization `1/(B A²)` of l. 2111, with `Y_m ≍ B`, `Q²/B = L₀`, `Q/A = U`, this is
  `≪ 1/D₀ + L₀/D₀² + U/D₀ + L₀/(AD₀)`, the text's bound summed over `g > D₀`; for
  `D₀ = N^{2ε}√L₀` every term saves `N^{-2ε}` (`U ≤ √L₀` as `a ≥ 1/3`, `L₀ ≤ A`).

Rigor: proved in Lean (standard axioms).
-/

open Finset
open scoped BigOperators ComplexConjugate

noncomputable section

namespace DigitSums.H1.RedM

/-- A finite set of naturals in `[lo, hi]` (`lo ≤ hi + 1`), pairwise congruent mod `g ≥ 1`, has
at most `(hi - lo)/g + 2` elements. -/
lemma card_congr_le (S : Finset ℕ) (lo hi g : ℕ) (hg : 0 < g) (hlh : lo ≤ hi + 1)
    (hS : ∀ y ∈ S, lo ≤ y ∧ y ≤ hi) (hc : ∀ y ∈ S, ∀ y' ∈ S, y ≡ y' [MOD g]) :
    (S.card : ℝ) ≤ ((hi : ℝ) - lo) / g + 2 := by
  classical
  have hgr : (0 : ℝ) < g := by exact_mod_cast hg
  have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have hlo : -1 ≤ ((hi : ℝ) - lo) / g := by
    rw [le_div_iff₀ hgr]
    have : (lo : ℝ) ≤ hi + 1 := by exact_mod_cast hlh
    nlinarith
  rcases S.eq_empty_or_nonempty with hE | ⟨y0, hy0⟩
  · rw [hE]; simp only [card_empty, Nat.cast_zero]; linarith
  have hsub : S ⊆ (Icc lo hi).filter (fun y => y ≡ y0 [MOD g]) := by
    intro y hy
    rw [mem_filter, mem_Icc]
    exact ⟨hS y hy, hc y hy y0 hy0⟩
  have h1 := DigitSums.H1.SquareDiscard_aux_nat lo hi g y0 hg
  have h2 := (Finset.card_le_card hsub).trans h1
  have hhi : ((hi / g : ℕ) : ℝ) ≤ (hi : ℝ) / g := Nat.cast_div_le
  have hlo' : (lo : ℝ) / g - 1 < ((lo / g : ℕ) : ℝ) := by
    have := Nat.lt_div_mul_add hg (a := lo)
    have h3 : (lo : ℝ) < ((lo / g : ℕ) : ℝ) * g + g := by exact_mod_cast this
    rw [div_sub_one hgr.ne', div_lt_iff₀ hgr]
    linarith
  have h5 : ((hi / g + 1 - lo / g : ℕ) : ℝ) ≤ ((hi : ℝ) - lo) / g + 2 := by
    by_cases hc' : lo / g ≤ hi / g + 1
    · rw [Nat.cast_sub hc']; push_cast
      rw [sub_div]; linarith
    · rw [Nat.sub_eq_zero_of_le (by omega)]; simp only [Nat.cast_zero]; linarith
  calc (S.card : ℝ) ≤ ((hi / g + 1 - lo / g : ℕ) : ℝ) := by exact_mod_cast h2
    _ ≤ _ := h5

/-- Elements of `Spec.dy A` lie in `[⌊A⌋ + 1, ⌊2A⌋]`. -/
lemma dy_bounds (A : ℝ) (hA : 0 ≤ A) (m : ℕ) (hm : m ∈ Spec.dy A) :
    ⌊A⌋₊ + 1 ≤ m ∧ m ≤ ⌊2 * A⌋₊ := by
  unfold Spec.dy at hm
  rw [mem_filter, mem_range] at hm
  exact ⟨Nat.floor_lt hA |>.2 hm.2, by omega⟩

/-- Compatibility: a solution `y` forces `m' b₁ ≡ m b₂ (mod (q₁, q₂))`. -/
lemma compat_of_sol (q1 q2 m m' y b1 b2 : ℕ) (h1 : m * y ≡ b1 [MOD q1])
    (h2 : m' * y ≡ b2 [MOD q2]) : m' * b1 ≡ m * b2 [MOD Nat.gcd q1 q2] := by
  have g1 : m * y ≡ b1 [MOD Nat.gcd q1 q2] := Nat.ModEq.of_dvd (Nat.gcd_dvd_left q1 q2) h1
  have g2 : m' * y ≡ b2 [MOD Nat.gcd q1 q2] := Nat.ModEq.of_dvd (Nat.gcd_dvd_right q1 q2) h2
  have e1 : m' * (m * y) ≡ m' * b1 [MOD Nat.gcd q1 q2] := Nat.ModEq.mul_left m' g1
  have e2 : m * (m' * y) ≡ m * b2 [MOD Nat.gcd q1 q2] := Nat.ModEq.mul_left m g2
  have e3 : m' * (m * y) = m * (m' * y) := by ring
  rw [e3] at e1
  exact e1.symm.trans e2

/-- **Trivial bound for `G(q₁,q₂)`** (`prop:both`, ll. 2115–2116).
Rigor: proved in Lean (standard axioms). -/
theorem norm_cauchyG_le (A α : ℝ) (hA : 0 ≤ A) (Y' : Finset ℕ) (Ym : ℕ)
    (hY : ∀ y ∈ Y', y ≤ Ym) (V : ℕ → ℝ) (Vm : ℝ) (hV : ∀ y ∈ Y', 0 ≤ V y ∧ V y ≤ Vm)
    (c : ℕ → ℂ) (Mc : ℝ) (hc : ∀ m ∈ Spec.dy A, ‖c m‖ ≤ Mc) (b : ℕ → ℕ)
    (hb : ∀ q, Nat.Coprime (b q) q) (q1 q2 : ℕ) (hq1 : 0 < q1) (hq2 : 0 < q2) (hVm : 0 ≤ Vm)
    (hMc : 0 ≤ Mc) :
    ‖cauchyG (Spec.dy A) Y' V α c b q1 q2‖
      ≤ Mc ^ 2 * Vm * ((A + 1) * ((A / Nat.gcd q1 q2 + 2) * (Ym / Nat.lcm q1 q2 + 2))) := by
  classical
  set g := Nat.gcd q1 q2 with hgdef
  set l := Nat.lcm q1 q2 with hldef
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_left _ hq1
  have hl0 : 0 < l := Nat.lcm_pos hq1 hq2
  have hgr : (0 : ℝ) < g := by exact_mod_cast hg0
  have hlr : (0 : ℝ) < l := by exact_mod_cast hl0
  set cond : ℕ → ℕ → ℕ → Prop := fun m m' y =>
    m * y ≡ b q1 [MOD q1] ∧ m' * y ≡ b q2 [MOD q2] with hcond
  set compat : ℕ → ℕ → Prop := fun m m' => m' * b q1 ≡ m * b q2 [MOD g] with hcompat
  -- the `y`-count
  have hycount : ∀ m m', (((Y'.filter (fun y => cond m m' y)).card : ℕ) : ℝ)
      ≤ if compat m m' then (Ym : ℝ) / l + 2 else 0 := by
    intro m m'
    split_ifs with hcp
    · have := card_congr_le (Y'.filter (fun y => cond m m' y)) 0 Ym l hl0 (by omega)
        (fun y hy => ⟨Nat.zero_le _, hY y (mem_filter.1 hy).1⟩) (fun y hy y' hy' => ?_)
      · simpa using this
      · obtain ⟨_, h1, h2⟩ := mem_filter.1 hy
        obtain ⟨_, h1', h2'⟩ := mem_filter.1 hy'
        exact Nat.mod_lcm (modEq_of_mul q1 m y y' (b q1) (hb q1) h1 h1')
          (modEq_of_mul q2 m' y y' (b q2) (hb q2) h2 h2')
    · have : Y'.filter (fun y => cond m m' y) = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro y hy
        obtain ⟨_, h1, h2⟩ := mem_filter.1 hy
        exact hcp (compat_of_sol q1 q2 m m' y (b q1) (b q2) h1 h2)
      rw [this]; simp
  -- the `m'`-count
  have hm'count : ∀ m, ((((Spec.dy A).filter (fun m' => compat m m')).card : ℕ) : ℝ)
      ≤ A / g + 2 := by
    intro m
    have hb1 : Nat.Coprime (b q1) g :=
      Nat.Coprime.coprime_dvd_right (Nat.gcd_dvd_left q1 q2) (hb q1)
    have h := card_congr_le ((Spec.dy A).filter (fun m' => compat m m')) (⌊A⌋₊ + 1) ⌊2 * A⌋₊ g
      hg0 (by have := Nat.floor_le_floor (show A ≤ 2 * A by linarith); omega)
      (fun y hy => dy_bounds A hA y (mem_filter.1 hy).1) (fun y hy y' hy' => ?_)
    · have e1 : ((⌊2 * A⌋₊ : ℕ) : ℝ) ≤ 2 * A := Nat.floor_le (by linarith)
      have e2 : A - 1 < ((⌊A⌋₊ : ℕ) : ℝ) := Nat.sub_one_lt_floor A
      refine h.trans ?_
      have : ((⌊2 * A⌋₊ : ℝ) - ((⌊A⌋₊ + 1 : ℕ) : ℝ)) ≤ A := by push_cast; linarith
      gcongr
    · have h1 := (mem_filter.1 hy).2
      have h2 := (mem_filter.1 hy').2
      simp only [hcompat] at h1 h2
      have := h1.trans h2.symm
      rw [mul_comm y, mul_comm y'] at this
      exact Nat.ModEq.cancel_left_of_coprime (by rw [Nat.gcd_comm]; exact hb1) this
  -- termwise bound
  have hterm : ∀ m ∈ Spec.dy A, ∀ m' ∈ Spec.dy A,
      ‖c m * conj (c m') * ∑ y ∈ Y', (V y : ℂ) *
        (if m * y ≡ b q1 [MOD q1] ∧ m' * y ≡ b q2 [MOD q2]
          then Spec.e (α * (m * y : ℕ)) * conj (Spec.e (α * (m' * y : ℕ))) else 0)‖
      ≤ Mc ^ 2 * Vm * (if compat m m' then (Ym : ℝ) / l + 2 else 0) := by
    intro m hm m' hm'
    rw [norm_mul, norm_mul, Complex.norm_conj]
    have hsum : ‖∑ y ∈ Y', (V y : ℂ) *
        (if m * y ≡ b q1 [MOD q1] ∧ m' * y ≡ b q2 [MOD q2]
          then Spec.e (α * (m * y : ℕ)) * conj (Spec.e (α * (m' * y : ℕ))) else 0)‖
        ≤ Vm * (if compat m m' then (Ym : ℝ) / l + 2 else 0) := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ y ∈ Y', ‖(V y : ℂ) *
            (if m * y ≡ b q1 [MOD q1] ∧ m' * y ≡ b q2 [MOD q2]
              then Spec.e (α * (m * y : ℕ)) * conj (Spec.e (α * (m' * y : ℕ))) else 0)‖
          ≤ ∑ y ∈ Y', (if cond m m' y then Vm else 0) := by
            refine Finset.sum_le_sum fun y hy => ?_
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hV y hy).1]
            simp only [hcond]
            split_ifs
            · rw [norm_mul, Complex.norm_conj, IntervalFourierAux.norm_e,
                IntervalFourierAux.norm_e, mul_one, mul_one]
              exact (hV y hy).2
            · simp
        _ = Vm * (((Y'.filter (fun y => cond m m' y)).card : ℕ) : ℝ) := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ _ := mul_le_mul_of_nonneg_left (hycount m m') hVm
    have hcm := hc m hm
    have hcm' := hc m' hm'
    calc ‖c m‖ * ‖c m'‖ * _ ≤ Mc * Mc * (Vm * (if compat m m' then (Ym : ℝ) / l + 2 else 0)) := by
          gcongr
      _ = _ := by ring
  unfold cauchyG
  calc _ ≤ ∑ m ∈ Spec.dy A, ∑ m' ∈ Spec.dy A,
        Mc ^ 2 * Vm * (if compat m m' then (Ym : ℝ) / l + 2 else 0) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm =>
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun m' hm' => hterm m hm m' hm'))
    _ = ∑ m ∈ Spec.dy A, Mc ^ 2 * Vm * ((Ym : ℝ) / l + 2) *
          ((((Spec.dy A).filter (fun m' => compat m m')).card : ℕ) : ℝ) := by
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [← Finset.mul_sum]
        simp_rw [← Finset.sum_filter]
        rw [Finset.sum_const, nsmul_eq_mul]
        ring
    _ ≤ ∑ _m ∈ Spec.dy A, Mc ^ 2 * Vm * ((Ym : ℝ) / l + 2) * (A / g + 2) :=
        Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_left (hm'count m) (by positivity)
    _ = ((Spec.dy A).card : ℝ) * (Mc ^ 2 * Vm * ((Ym : ℝ) / l + 2) * (A / g + 2)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (A + 1) * (Mc ^ 2 * Vm * ((Ym : ℝ) / l + 2) * (A / g + 2)) :=
        mul_le_mul_of_nonneg_right (card_dy_le A hA) (by positivity)
    _ = _ := by ring

/-- Multiples of `g ≥ 1` among `q ∈ (Q, 2Q]`: at most `4Q/g` (`Q ≥ 1`). -/
lemma card_dyadic_dvd_le (Q : ℝ) (hQ : 1 ≤ Q) (g : ℕ) (hg : 0 < g) :
    ((((Spec.dyadic Q).filter (g ∣ ·)).card : ℕ) : ℝ) ≤ 4 * Q / g := by
  have hab : ⌊Q⌋₊ ≤ ⌊2 * Q⌋₊ := Nat.floor_le_floor (by linarith)
  have hb : ((⌊2 * Q⌋₊ : ℕ) : ℝ) ≤ 2 * Q := Nat.floor_le (by linarith)
  have ha : Q - 1 < ((⌊Q⌋₊ : ℕ) : ℝ) := Nat.sub_one_lt_floor Q
  have hgr : (0 : ℝ) < g := by exact_mod_cast hg
  obtain ⟨h1, h2⟩ := card_Ioc_dvd_le ⌊Q⌋₊ ⌊2 * Q⌋₊ g hab hg
  have heq : (Spec.dyadic Q).filter (g ∣ ·) = (Ioc ⌊Q⌋₊ ⌊2 * Q⌋₊).filter (g ∣ ·) := rfl
  rw [heq]
  by_cases h0 : ((Ioc ⌊Q⌋₊ ⌊2 * Q⌋₊).filter (g ∣ ·)).card = 0
  · rw [h0]; simp only [Nat.cast_zero]; positivity
  · have hgb : (g : ℝ) ≤ 2 * Q := (Nat.cast_le.2 (h2 h0)).trans hb
    calc _ ≤ (((⌊2 * Q⌋₊ : ℕ) : ℝ) - (⌊Q⌋₊ : ℕ)) / g + 1 := h1
      _ ≤ 2 * Q / g + 2 * Q / g := by
          gcongr
          · linarith
          · rw [le_div_iff₀ hgr]; linarith
      _ = 4 * Q / g := by ring

/-- **Discard of large `g = (q₁, q₂)`** (`prop:both`, ll. 2115–2117).
Rigor: proved in Lean (standard axioms). -/
theorem cauchyG_large_gcd (A α Q D0 : ℝ) (hA : 0 ≤ A) (hQ : 1 ≤ Q) (hD0 : 1 ≤ D0)
    (Y' : Finset ℕ) (Ym : ℕ) (hY : ∀ y ∈ Y', y ≤ Ym) (V : ℕ → ℝ) (Vm : ℝ)
    (hV : ∀ y ∈ Y', 0 ≤ V y ∧ V y ≤ Vm) (hVm : 0 ≤ Vm) (c : ℕ → ℂ) (Mc : ℝ) (hMc : 0 ≤ Mc)
    (hc : ∀ m ∈ Spec.dy A, ‖c m‖ ≤ Mc) (b : ℕ → ℕ) (hb : ∀ q, Nat.Coprime (b q) q) :
    ∑ q1 ∈ Spec.dyadic Q, ∑ q2 ∈ Spec.dyadic Q,
        (if D0 < Nat.gcd q1 q2 then ‖cauchyG (Spec.dy A) Y' V α c b q1 q2‖ else 0)
      ≤ 16 * (Mc ^ 2 * Vm * (A + 1)) * (2 * A * Ym / D0 + 4 * A * Q ^ 2 / D0 ^ 2
          + 4 * Q * Ym / D0 + 8 * Q ^ 2 / D0) := by
  classical
  set K := Mc ^ 2 * Vm * (A + 1) with hK
  have hK0 : 0 ≤ K := by positivity
  have hQ0 : (0 : ℝ) < Q := by linarith
  set H : ℕ → ℝ := fun g => (A / g + 2) * ((Ym : ℝ) * g / Q ^ 2 + 2) with hH
  have hdy : ∀ q ∈ Spec.dyadic Q, Q < (q : ℝ) ∧ q ≤ ⌊2 * Q⌋₊ := by
    intro q hq
    unfold Spec.dyadic at hq
    rw [mem_Ioc] at hq
    refine ⟨?_, hq.2⟩
    have := Nat.lt_floor_add_one Q
    have h2 : ((⌊Q⌋₊ + 1 : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq.1
    push_cast at h2; linarith
  -- per pair
  have hpair : ∀ q1 ∈ Spec.dyadic Q, ∀ q2 ∈ Spec.dyadic Q,
      ‖cauchyG (Spec.dy A) Y' V α c b q1 q2‖ ≤ K * H (Nat.gcd q1 q2) := by
    intro q1 hq1 q2 hq2
    have hq1r := (hdy q1 hq1).1
    have hq2r := (hdy q2 hq2).1
    have hq1p : 0 < q1 := by have : (0 : ℝ) < q1 := by linarith
                             exact_mod_cast this
    have hq2p : 0 < q2 := by have : (0 : ℝ) < q2 := by linarith
                             exact_mod_cast this
    have hgp : 0 < Nat.gcd q1 q2 := Nat.gcd_pos_of_pos_left _ hq1p
    have hlp : 0 < Nat.lcm q1 q2 := Nat.lcm_pos hq1p hq2p
    have hgr : (0 : ℝ) < Nat.gcd q1 q2 := by exact_mod_cast hgp
    have hlr : (0 : ℝ) < Nat.lcm q1 q2 := by exact_mod_cast hlp
    have hgl : ((Nat.gcd q1 q2 : ℕ) : ℝ) * (Nat.lcm q1 q2 : ℕ) = (q1 : ℝ) * q2 := by
      exact_mod_cast Nat.gcd_mul_lcm q1 q2
    have hl : (Ym : ℝ) / (Nat.lcm q1 q2 : ℕ) ≤ (Ym : ℝ) * (Nat.gcd q1 q2 : ℕ) / Q ^ 2 := by
      rw [div_le_div_iff₀ hlr (by positivity)]
      have : Q ^ 2 ≤ (Nat.gcd q1 q2 : ℝ) * (Nat.lcm q1 q2 : ℕ) := by
        rw [hgl]; nlinarith
      have hY0 : (0 : ℝ) ≤ Ym := Nat.cast_nonneg _
      nlinarith
    refine (norm_cauchyG_le A α hA Y' Ym hY V Vm hV c Mc hc b hb q1 q2 hq1p hq2p hVm hMc).trans ?_
    simp only [hK, hH]
    have : (0 : ℝ) ≤ A / (Nat.gcd q1 q2 : ℕ) + 2 := by positivity
    have e : Mc ^ 2 * Vm * ((A + 1) * ((A / (Nat.gcd q1 q2 : ℕ) + 2) *
        ((Ym : ℝ) / (Nat.lcm q1 q2 : ℕ) + 2)))
        = Mc ^ 2 * Vm * (A + 1) * ((A / (Nat.gcd q1 q2 : ℕ) + 2) *
        ((Ym : ℝ) / (Nat.lcm q1 q2 : ℕ) + 2)) := by ring
    rw [e]
    gcongr
  set S := (Spec.dyadic Q ×ˢ Spec.dyadic Q).filter (fun p => D0 < Nat.gcd p.1 p.2) with hS
  set Gs := (Icc 1 ⌊2 * Q⌋₊).filter (fun g : ℕ => D0 < g) with hGs
  have hmaps : ∀ p ∈ S, Nat.gcd p.1 p.2 ∈ Gs := by
    intro p hp
    rw [hS, mem_filter, mem_product] at hp
    rw [hGs, mem_filter, mem_Icc]
    have hq1p : 0 < p.1 := by
      have := (hdy p.1 hp.1.1).1
      have : (0 : ℝ) < p.1 := by linarith
      exact_mod_cast this
    refine ⟨⟨Nat.gcd_pos_of_pos_left _ hq1p, ?_⟩, hp.2⟩
    exact (Nat.gcd_le_left _ hq1p).trans (hdy p.1 hp.1.1).2
  have hfib : ∀ g ∈ Gs, (((S.filter (fun p => Nat.gcd p.1 p.2 = g)).card : ℕ) : ℝ)
      ≤ (4 * Q / g) ^ 2 := by
    intro g hg
    rw [hGs, mem_filter, mem_Icc] at hg
    have hsub : S.filter (fun p => Nat.gcd p.1 p.2 = g)
        ⊆ ((Spec.dyadic Q).filter (g ∣ ·)) ×ˢ ((Spec.dyadic Q).filter (g ∣ ·)) := by
      intro p hp
      rw [mem_filter, hS, mem_filter, mem_product] at hp
      rw [mem_product, mem_filter, mem_filter]
      refine ⟨⟨hp.1.1.1, ?_⟩, ⟨hp.1.1.2, ?_⟩⟩
      · rw [← hp.2]; exact Nat.gcd_dvd_left _ _
      · rw [← hp.2]; exact Nat.gcd_dvd_right _ _
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_product] at h1
    have h2 := card_dyadic_dvd_le Q hQ g hg.1.1
    calc (((S.filter (fun p => Nat.gcd p.1 p.2 = g)).card : ℕ) : ℝ)
        ≤ ((((Spec.dyadic Q).filter (g ∣ ·)).card : ℕ) : ℝ) *
          ((((Spec.dyadic Q).filter (g ∣ ·)).card : ℕ) : ℝ) := by exact_mod_cast h1
      _ ≤ (4 * Q / g) * (4 * Q / g) := mul_le_mul h2 h2 (Nat.cast_nonneg _) (by positivity)
      _ = (4 * Q / g) ^ 2 := by ring
  -- rewrite the double sum over `S`
  have hrewrite : ∑ q1 ∈ Spec.dyadic Q, ∑ q2 ∈ Spec.dyadic Q,
      (if D0 < Nat.gcd q1 q2 then ‖cauchyG (Spec.dy A) Y' V α c b q1 q2‖ else 0)
      = ∑ p ∈ S, ‖cauchyG (Spec.dy A) Y' V α c b p.1 p.2‖ := by
    rw [hS, Finset.sum_filter, Finset.sum_product]
  rw [hrewrite]
  have hGsum : ∑ p ∈ S, ‖cauchyG (Spec.dy A) Y' V α c b p.1 p.2‖
      ≤ ∑ g ∈ Gs, (4 * Q / g) ^ 2 * (K * H g) := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_le_sum fun g hg => ?_
    calc ∑ p ∈ S.filter (fun p => Nat.gcd p.1 p.2 = g), ‖cauchyG (Spec.dy A) Y' V α c b p.1 p.2‖
        ≤ ∑ _p ∈ S.filter (fun p => Nat.gcd p.1 p.2 = g), K * H g := by
          refine Finset.sum_le_sum fun p hp => ?_
          rw [mem_filter] at hp
          have hp1 := hp.1
          rw [hS, mem_filter, mem_product] at hp1
          rw [← hp.2]
          exact hpair p.1 hp1.1.1 p.2 hp1.1.2
      _ = (((S.filter (fun p => Nat.gcd p.1 p.2 = g)).card : ℕ) : ℝ) * (K * H g) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (4 * Q / g) ^ 2 * (K * H g) := by
          refine mul_le_mul_of_nonneg_right (hfib g hg) ?_
          rw [hGs, mem_filter, mem_Icc] at hg
          have : (0 : ℝ) < g := by exact_mod_cast hg.1.1
          positivity
  refine hGsum.trans ?_
  -- evaluate the sum over `g`
  have hD0' : (0 : ℝ) < D0 := by linarith
  have hgpos : ∀ g ∈ Gs, (0 : ℝ) < g ∧ D0 < g := by
    intro g hg
    rw [hGs, mem_filter, mem_Icc] at hg
    exact ⟨by exact_mod_cast hg.1.1, hg.2⟩
  have hexp : ∀ g ∈ Gs, (4 * Q / g) ^ 2 * (K * H g)
      = 16 * K * (A * Ym * (1 / (g : ℝ) ^ 2) + 2 * A * Q ^ 2 * (1 / (g : ℝ) ^ 3)
          + 2 * Ym * (1 / (g : ℝ)) + 4 * Q ^ 2 * (1 / (g : ℝ) ^ 2)) := by
    intro g hg
    have := (hgpos g hg).1
    simp only [hH]
    field_simp
    ring
  rw [Finset.sum_congr rfl hexp, ← Finset.mul_sum, Finset.sum_add_distrib,
    Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, ← Finset.mul_sum]
  have hs2 : ∑ g ∈ Gs, 1 / (g : ℝ) ^ 2 ≤ 2 / D0 := DigitSums.H1.SquareDiscard_aux_tail D0 hD0 _
  have hs3 : ∑ g ∈ Gs, 1 / (g : ℝ) ^ 3 ≤ 2 / D0 ^ 2 := by
    calc ∑ g ∈ Gs, 1 / (g : ℝ) ^ 3 ≤ ∑ g ∈ Gs, (1 / D0) * (1 / (g : ℝ) ^ 2) := by
          refine Finset.sum_le_sum fun g hg => ?_
          obtain ⟨h1, h2⟩ := hgpos g hg
          rw [div_mul_div_comm, one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
          have : D0 * (g : ℝ) ^ 2 ≤ (g : ℝ) ^ 3 := by
            rw [pow_succ]; nlinarith [sq_nonneg (g : ℝ)]
          linarith
      _ = (1 / D0) * ∑ g ∈ Gs, 1 / (g : ℝ) ^ 2 := by rw [Finset.mul_sum]
      _ ≤ (1 / D0) * (2 / D0) := mul_le_mul_of_nonneg_left hs2 (by positivity)
      _ = 2 / D0 ^ 2 := by ring
  have hs1 : ∑ g ∈ Gs, 1 / (g : ℝ) ≤ 2 * Q / D0 := by
    calc ∑ g ∈ Gs, 1 / (g : ℝ) ≤ ∑ _g ∈ Gs, 1 / D0 := by
          refine Finset.sum_le_sum fun g hg => ?_
          obtain ⟨h1, h2⟩ := hgpos g hg
          exact one_div_le_one_div_of_le hD0' h2.le
      _ = (Gs.card : ℝ) * (1 / D0) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * Q) * (1 / D0) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have h1 : Gs.card ≤ ⌊2 * Q⌋₊ := by
            calc Gs.card ≤ (Icc 1 ⌊2 * Q⌋₊).card := Finset.card_filter_le _ _
              _ = ⌊2 * Q⌋₊ := by simp
          exact (Nat.cast_le.2 h1).trans (Nat.floor_le (by linarith))
      _ = 2 * Q / D0 := by ring
  have hY0 : (0 : ℝ) ≤ Ym := Nat.cast_nonneg _
  have hAY : 0 ≤ A * Ym := mul_nonneg hA hY0
  have hAQ : 0 ≤ 2 * A * Q ^ 2 := by positivity
  have hY2 : 0 ≤ 2 * (Ym : ℝ) := by positivity
  have hQ2 : 0 ≤ 4 * Q ^ 2 := by positivity
  have e1 := mul_le_mul_of_nonneg_left hs2 hAY
  have e2 := mul_le_mul_of_nonneg_left hs3 hAQ
  have e3 := mul_le_mul_of_nonneg_left hs1 hY2
  have e4 := mul_le_mul_of_nonneg_left hs2 hQ2
  have hsum : A * Ym * ∑ g ∈ Gs, 1 / (g : ℝ) ^ 2 + 2 * A * Q ^ 2 * ∑ g ∈ Gs, 1 / (g : ℝ) ^ 3
      + 2 * Ym * ∑ g ∈ Gs, 1 / (g : ℝ) + 4 * Q ^ 2 * ∑ g ∈ Gs, 1 / (g : ℝ) ^ 2
      ≤ 2 * A * Ym / D0 + 4 * A * Q ^ 2 / D0 ^ 2 + 4 * Q * Ym / D0 + 8 * Q ^ 2 / D0 := by
    have f1 : A * Ym * (2 / D0) = 2 * A * Ym / D0 := by ring
    have f2 : 2 * A * Q ^ 2 * (2 / D0 ^ 2) = 4 * A * Q ^ 2 / D0 ^ 2 := by ring
    have f3 : 2 * (Ym : ℝ) * (2 * Q / D0) = 4 * Q * Ym / D0 := by ring
    have f4 : 4 * Q ^ 2 * (2 / D0) = 8 * Q ^ 2 / D0 := by ring
    linarith
  exact mul_le_mul_of_nonneg_left hsum (by positivity)

end DigitSums.H1.RedM
