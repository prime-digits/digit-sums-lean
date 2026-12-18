import DigitSums.H4P.HL.E.R13_MajorKernel
import DigitSums.H4P.HL_MuPhiTail

/-!
# R13.6d/e (Duet E): the diagonal of the major arcs (`lem:parseval-sharp`, l.288–292)

Paper: `notes/duet/out/D/h4-v7.2/H4-final-v7.3.tex`, l.288–291:

> If `q(a₂/q₂ - a₁/q₁) ∈ ℤ`, write `q = q' W^ς = q_⊥ q_W` … then `(q₁,W) = (q₂,W) = 1` forces
> `q_W ∣ a` …, so at most `q_⊥ ≤ Q₀` values `a = q_W a'` survive. Using `K ≤ 1`, …, and
> Cauchy–Schwarz on `x ↦ x - a'/q_⊥` on `ℚ/ℤ` gives
> `≪ ∑_{a'} ∑_{r > w, (r,W)=1} φ(r) μ(r)²/φ(r)⁴ ≤ q_⊥ ∑_{r>w} μ(r)²/φ(r)³ ≪ Q₀/w² = o(1)`.

The arcs are indexed by reduced fractions `a/q₀ ∈ [0,1)`, `1 ≤ q₀ ≤ R` (`arcs R`); a pair of arcs
`(p₁, p₂)` is *diagonal* when `q(c₂ - c₁) ∈ ℤ` (`diag`). The singular factor of an arc is bounded
by `γ(q₀) = μ(q₀)²/φ(q₀)` when `q₀ > 1`, `(q₀, W) = 1`, and by `0` otherwise (`gB`).

## Main results (DRAFT: written, not compiled)

* `ctr_inj`: distinct arcs have centres distinct mod `1`.
* `card_diag_le` (**R13.6d**, via `HL_WPrimary.card_surviving_le`): for an arc `p₁` with
  `(q₁, W) = 1`, at most `q_⊥` arcs `p₂` with `(q₂, W) = 1` are diagonal to `p₁`
  (`q = q_W q_⊥`, every prime of `q_W` divides `W`).
* `diag_sum_le` (**R13.6e**, the `ℚ/ℤ` Cauchy–Schwarz, here as `xy ≤ (x² + y²)/2` plus the count):
  `∑_{(p₁,p₂) diagonal} γ₁² γ₂² ≤ q_⊥ ∑_p γ_p⁴`.
* `sum_arcs_eq`: `∑_{p ∈ arcs R} g(q₀(p)) = ∑_{q₀ ≤ R} φ(q₀) g(q₀)`.
* `sum_gB_pow_four_le` (**R13.6e**, via `HL_MuPhiTail.coprime_tail_le`):
  `∑_{p ∈ arcs R} γ_p⁴ ≤ 2e^{14}/w²` for `W = ∏_{p ≤ w} p`, `w ≥ 1`.
-/

open Finset Filter
open scoped Classical

namespace H4P.HL.E.R13Major

open H4P.SpecHL H4P.HL H4P.HL.E.R13

/-- The arcs: `(q₀, a)` with `1 ≤ q₀ ≤ R`, `0 ≤ a < q₀`, `(a, q₀) = 1`. -/
def arcs (R : ℕ) : Finset (ℕ × ℕ) :=
  (Icc 1 R ×ˢ range R).filter (fun p => p.2 < p.1 ∧ Nat.Coprime p.2 p.1)

/-- The centre `a/q₀` of the arc `p = (q₀, a)`. -/
noncomputable def ctr (p : ℕ × ℕ) : ℝ := (p.2 : ℝ) / p.1

/-- `γ(q₀) = μ(q₀)²/φ(q₀)` if `q₀ > 1` and `(q₀, W) = 1`, else `0`: the bound for the singular
factor of the arc (l.288). -/
noncomputable def gB (W q₀ : ℕ) : ℝ :=
  if Nat.Coprime q₀ W ∧ 1 < q₀ then
    ((ArithmeticFunction.moebius q₀ : ℝ)) ^ 2 / ((Nat.totient q₀ : ℕ) : ℝ) else 0

/-- The pair of arcs `(p₁, p₂)` is diagonal for `q`: `q(c₂ - c₁) ∈ ℤ`. -/
def diag (q : ℕ) (p₁ p₂ : ℕ × ℕ) : Prop := ∃ j : ℤ, (q : ℝ) * (ctr p₂ - ctr p₁) = j

theorem mem_arcs {R : ℕ} {p : ℕ × ℕ} :
    p ∈ arcs R ↔ (1 ≤ p.1 ∧ p.1 ≤ R) ∧ p.2 < R ∧ p.2 < p.1 ∧ Nat.Coprime p.2 p.1 := by
  unfold arcs
  simp only [mem_filter, mem_product, mem_Icc, mem_range]
  tauto

theorem diag_symm {q : ℕ} {p₁ p₂ : ℕ × ℕ} (h : diag q p₁ p₂) : diag q p₂ p₁ := by
  obtain ⟨j, hj⟩ := h
  exact ⟨-j, by push_cast; linear_combination -hj⟩

/-! ### Elementary facts on `γ` -/

theorem moebius_sq_le_one (n : ℕ) : ((ArithmeticFunction.moebius n : ℝ)) ^ 2 ≤ 1 := by
  have h : |((ArithmeticFunction.moebius n : ℤ) : ℝ)| ≤ 1 := by
    have := ArithmeticFunction.abs_moebius_le_one (n := n)
    exact_mod_cast this
  rw [sq_le_one_iff_abs_le_one]; exact h

theorem gB_nonneg (W q₀ : ℕ) : 0 ≤ gB W q₀ := by
  unfold gB; split_ifs
  · positivity
  · exact le_rfl

theorem gB_le_one (W q₀ : ℕ) : gB W q₀ ≤ 1 := by
  unfold gB; split_ifs with h
  · have hφ : (1 : ℝ) ≤ ((Nat.totient q₀ : ℕ) : ℝ) := by
      exact_mod_cast Nat.totient_pos.2 (by have := h.2; omega)
    rw [div_le_one (by linarith)]
    exact (moebius_sq_le_one q₀).trans hφ
  · norm_num

theorem gB_ne_zero_coprime {W q₀ : ℕ} (h : gB W q₀ ≠ 0) : Nat.Coprime q₀ W ∧ 1 < q₀ := by
  unfold gB at h; split_ifs at h with h'
  · exact h'
  · exact absurd rfl h

/-- `(q₀, W) = 1` and `q₀ > 1` force `q₀ > w` for `W = ∏_{p ≤ w} p`. -/
theorem lt_of_coprime_primorial {q₀ w : ℕ} (hc : Nat.Coprime q₀ (primorial w)) (h1 : 1 < q₀) :
    w < q₀ := by
  by_contra hle
  push_neg at hle
  have hp : (Nat.minFac q₀).Prime := Nat.minFac_prime (by omega)
  have hple : Nat.minFac q₀ ≤ q₀ := Nat.minFac_le (by omega)
  have hmem : Nat.minFac q₀ ∈ HL2a.primesUpTo w := by
    unfold HL2a.primesUpTo
    rw [mem_filter, mem_range]
    exact ⟨by omega, hp⟩
  exact (HL2a.coprime_primorial_iff q₀ w).1 hc _ hmem (Nat.minFac_dvd q₀)

/-! ### Distinct arcs have distinct centres mod `1` -/

theorem ctr_inj {R : ℕ} {p p' : ℕ × ℕ} (hp : p ∈ arcs R) (hp' : p' ∈ arcs R)
    (h : ∃ m : ℤ, ctr p - ctr p' = m) : p = p' := by
  obtain ⟨m, hm⟩ := h
  obtain ⟨q, a⟩ := p
  obtain ⟨q', a'⟩ := p'
  rw [mem_arcs] at hp hp'
  obtain ⟨⟨hq1, -⟩, -, haq, hcop⟩ := hp
  obtain ⟨⟨hq1', -⟩, -, haq', hcop'⟩ := hp'
  simp only [ctr] at hm
  have hq0 : (q : ℝ) ≠ 0 := by
    have : (0 : ℝ) < q := by exact_mod_cast hq1
    exact ne_of_gt this
  have hq0' : (q' : ℝ) ≠ 0 := by
    have : (0 : ℝ) < q' := by exact_mod_cast hq1'
    exact ne_of_gt this
  have hint : (a : ℤ) * q' - a' * q = m * q * q' := by
    have h' : (a : ℝ) * q' - a' * q = m * q * q' := by
      field_simp at hm
      linear_combination hm
    exact_mod_cast h'
  -- `q ∣ q'` and `q' ∣ q`
  have h1 : (q : ℤ) ∣ ((a * q' : ℕ) : ℤ) := ⟨a' + m * q', by push_cast; linear_combination hint⟩
  have h2 : (q' : ℤ) ∣ ((a' * q : ℕ) : ℤ) := ⟨a - m * q, by push_cast; linear_combination -hint⟩
  have hqq' : q ∣ q' := hcop.symm.dvd_of_dvd_mul_left (Int.natCast_dvd_natCast.1 h1)
  have hq'q : q' ∣ q := hcop'.symm.dvd_of_dvd_mul_left (Int.natCast_dvd_natCast.1 h2)
  have hqe : q = q' := Nat.dvd_antisymm hqq' hq'q
  rw [← hqe] at hint haq'
  rw [← hqe]
  -- then `a - a' = m q` with `0 ≤ a, a' < q`, so `m = 0`
  have hqz : (0 : ℤ) < q := by exact_mod_cast hq1
  have hdiff : ((a : ℤ) - a') * q = (m * q) * q := by linear_combination hint
  have hdiff' : (a : ℤ) - a' = m * q := mul_right_cancel₀ (ne_of_gt hqz) hdiff
  have ha1 : (a : ℤ) < q := by exact_mod_cast haq
  have ha2 : (a' : ℤ) < q := by exact_mod_cast haq'
  have ha3 : (0 : ℤ) ≤ a := Nat.cast_nonneg a
  have ha4 : (0 : ℤ) ≤ a' := Nat.cast_nonneg a'
  have hm0 : m = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hm1 : m ≤ -1 := by omega
      have := mul_le_mul_of_nonneg_right hm1 hqz.le
      nlinarith
    · have hm1 : 1 ≤ m := by omega
      have := mul_le_mul_of_nonneg_right hm1 hqz.le
      nlinarith
  rw [hm0, zero_mul, sub_eq_zero] at hdiff'
  have : a = a' := by exact_mod_cast hdiff'
  rw [this]

/-! ### R13.6d: the count of diagonal partners -/

/-- The shift `a ∈ [0, q)` of a diagonal pair: `a ≡ q(c₂ - c₁) (mod q)`. -/
noncomputable def sh (q : ℕ) (x y : ℕ × ℕ) : ℕ := (round ((q : ℝ) * (ctr y - ctr x)) % (q : ℤ)).toNat

theorem sh_spec {q : ℕ} (hq : 0 < q) {x y : ℕ × ℕ} (j : ℤ) (hj : (q : ℝ) * (ctr y - ctr x) = j) :
    ((sh q x y : ℕ) : ℤ) = j % q ∧ sh q x y < q ∧
      ((sh q x y : ℕ) : ℝ) / q = (ctr y - ctr x) + ((-(j / (q : ℤ)) : ℤ) : ℝ) := by
  have hqz : (0 : ℤ) < q := by exact_mod_cast hq
  have hround : round ((q : ℝ) * (ctr y - ctr x)) = j := by rw [hj, round_intCast]
  have h0 : 0 ≤ j % (q : ℤ) := Int.emod_nonneg j (ne_of_gt hqz)
  have h1 : j % (q : ℤ) < q := Int.emod_lt_of_pos j hqz
  have hcast : ((sh q x y : ℕ) : ℤ) = j % q := by
    unfold sh; rw [hround]; exact Int.toNat_of_nonneg h0
  refine ⟨hcast, ?_, ?_⟩
  · have : ((sh q x y : ℕ) : ℤ) < q := by rw [hcast]; exact h1
    exact_mod_cast this
  · have hq0 : (q : ℝ) ≠ 0 := by
      have : (0 : ℝ) < q := by exact_mod_cast hq
      exact ne_of_gt this
    have hdec : j % (q : ℤ) + j / (q : ℤ) * q = j := Int.emod_add_ediv_mul j q
    have hR0 : ((sh q x y : ℕ) : ℝ) = ((j % (q : ℤ) : ℤ) : ℝ) := by
      rw [← hcast, Int.cast_natCast]
    have h' : ((j % (q : ℤ) : ℤ) : ℝ) + ((j / (q : ℤ) : ℤ) : ℝ) * (q : ℝ) = (j : ℝ) := by
      exact_mod_cast hdec
    have hR : ((sh q x y : ℕ) : ℝ) = (j : ℝ) - ((j / (q : ℤ) : ℤ) : ℝ) * q := by
      rw [hR0]; linarith
    rw [hR, ← hj]
    push_cast
    field_simp
    ring

/-- **R13.6d** (l.288, via `HL_WPrimary.card_surviving_le`): for an arc `x` with `(q_x, W) = 1`,
at most `q_⊥` arcs `y` with `(q_y, W) = 1` are diagonal to `x`, where `q = q_W q_⊥` and every
prime factor of `q_W` divides `W`. -/
theorem card_diag_le (W qW qperp R : ℕ) (hqW0 : 0 < qW) (hqp : 0 < qperp)
    (hqW : ∀ p : ℕ, p.Prime → p ∣ qW → p ∣ W) (P : ℕ × ℕ → Prop) [DecidablePred P]
    (hP : ∀ y ∈ arcs R, P y → Nat.Coprime y.1 W)
    (x : ℕ × ℕ) (hx : x ∈ arcs R) (hxW : Nat.Coprime x.1 W) :
    ((arcs R).filter (fun y => diag (qW * qperp) x y ∧ P y)).card ≤ qperp := by
  have hq : 0 < qW * qperp := Nat.mul_pos hqW0 hqp
  refine le_trans (card_le_card_of_injOn (sh (qW * qperp) x) ?_ ?_)
    (card_surviving_le W qW qperp hqW0 hqp hqW)
  · intro y hy
    rw [mem_coe, mem_filter] at hy
    obtain ⟨hyA, ⟨j, hj⟩, hPy⟩ := hy
    obtain ⟨-, hlt, hreal⟩ := sh_spec hq j hj
    rw [mem_coe, mem_filter, mem_range]
    refine ⟨hlt, x.1, y.1, (x.2 : ℤ), (y.2 : ℤ), -(j / ((qW * qperp : ℕ) : ℤ)), ?_, ?_, hxW,
      hP y hyA hPy, ?_⟩
    · exact (mem_arcs.1 hx).1.1
    · exact (mem_arcs.1 hyA).1.1
    · rw [Int.cast_natCast, hreal]
      simp only [ctr]
      push_cast
      ring
  · intro y hy y' hy' heq
    rw [mem_coe, mem_filter] at hy hy'
    obtain ⟨hyA, ⟨j, hj⟩, -⟩ := hy
    obtain ⟨hyA', ⟨j', hj'⟩, -⟩ := hy'
    obtain ⟨hc, -, -⟩ := sh_spec hq j hj
    obtain ⟨hc', -, -⟩ := sh_spec hq j' hj'
    have hmod : j % ((qW * qperp : ℕ) : ℤ) = j' % ((qW * qperp : ℕ) : ℤ) := by
      rw [← hc, ← hc', heq]
    have hd1 := Int.emod_add_ediv_mul j ((qW * qperp : ℕ) : ℤ)
    have hd2 := Int.emod_add_ediv_mul j' ((qW * qperp : ℕ) : ℤ)
    have hqR : ((qW * qperp : ℕ) : ℝ) ≠ 0 := by
      have : (0 : ℝ) < ((qW * qperp : ℕ) : ℝ) := by exact_mod_cast hq
      exact ne_of_gt this
    refine ctr_inj hyA hyA' ⟨j / ((qW * qperp : ℕ) : ℤ) - j' / ((qW * qperp : ℕ) : ℤ), ?_⟩
    -- `ctr y - ctr y' = (j - j')/q`
    have hjj : (j : ℝ) - j' = ((j / ((qW * qperp : ℕ) : ℤ) - j' / ((qW * qperp : ℕ) : ℤ) : ℤ) : ℝ) *
        ((qW * qperp : ℕ) : ℝ) := by
      have : (j : ℤ) - j' = (j / ((qW * qperp : ℕ) : ℤ) - j' / ((qW * qperp : ℕ) : ℤ)) *
          ((qW * qperp : ℕ) : ℤ) := by linear_combination hmod - hd1 + hd2
      exact_mod_cast this
    have e1 : ctr y - ctr y' = ((j : ℝ) - j') / ((qW * qperp : ℕ) : ℝ) := by
      rw [eq_div_iff hqR, ← hj, ← hj']; ring
    rw [e1, hjj, mul_div_cancel_right₀ _ hqR]

/-! ### R13.6e: the `ℚ/ℤ` Cauchy–Schwarz -/

/-- **R13.6e**: `∑_{p₁,p₂ diagonal} γ₁² γ₂² ≤ q_⊥ ∑_p γ_p⁴`, where `γ` vanishes off the arcs
coprime to `W`. -/
theorem diag_sum_le (W qW qperp R : ℕ) (hqW0 : 0 < qW) (hqp : 0 < qperp)
    (hqW : ∀ p : ℕ, p.Prime → p ∣ qW → p ∣ W) (γ : ℕ × ℕ → ℝ) (hγ0 : ∀ p, 0 ≤ γ p)
    (hγW : ∀ p ∈ arcs R, γ p ≠ 0 → Nat.Coprime p.1 W) :
    ∑ p₁ ∈ arcs R, ∑ p₂ ∈ arcs R,
        (if diag (qW * qperp) p₁ p₂ then γ p₁ ^ 2 * γ p₂ ^ 2 else 0) ≤
      qperp * ∑ p ∈ arcs R, γ p ^ 4 := by
  set q := qW * qperp with hqdef
  -- `u x y = γ_x⁴ 1[diag(x,y), γ_y ≠ 0]`
  set u : ℕ × ℕ → ℕ × ℕ → ℝ := fun x y => if diag q x y ∧ γ y ≠ 0 then γ x ^ 4 else 0 with hu
  have hu0 : ∀ x y, 0 ≤ u x y := fun x y => by
    simp only [hu]; split_ifs
    · positivity
    · exact le_rfl
  -- pointwise AM–GM
  have hpt : ∀ p₁ p₂, (if diag q p₁ p₂ then γ p₁ ^ 2 * γ p₂ ^ 2 else 0) ≤
      u p₁ p₂ / 2 + u p₂ p₁ / 2 := by
    intro p₁ p₂
    by_cases hd : diag q p₁ p₂
    · rw [if_pos hd]
      by_cases h1 : γ p₁ = 0
      · rw [h1]
        have := hu0 p₁ p₂; have := hu0 p₂ p₁
        nlinarith
      · by_cases h2 : γ p₂ = 0
        · rw [h2]
          have := hu0 p₁ p₂; have := hu0 p₂ p₁
          nlinarith
        · have e1 : u p₁ p₂ = γ p₁ ^ 4 := by simp only [hu]; rw [if_pos ⟨hd, h2⟩]
          have e2 : u p₂ p₁ = γ p₂ ^ 4 := by simp only [hu]; rw [if_pos ⟨diag_symm hd, h1⟩]
          rw [e1, e2]
          nlinarith [sq_nonneg (γ p₁ ^ 2 - γ p₂ ^ 2)]
    · rw [if_neg hd]
      have := hu0 p₁ p₂; have := hu0 p₂ p₁
      linarith
  -- row sums of `u`
  have hrow : ∀ x ∈ arcs R, ∑ y ∈ arcs R, u x y ≤ qperp * γ x ^ 4 := by
    intro x hx
    have hs : ∑ y ∈ arcs R, u x y =
        ((arcs R).filter (fun y => diag q x y ∧ γ y ≠ 0)).card * γ x ^ 4 := by
      simp only [hu]
      rw [← sum_filter, sum_const, nsmul_eq_mul]
    rw [hs]
    by_cases hγx : γ x = 0
    · rw [hγx]; simp
    · have hc := card_diag_le W qW qperp R hqW0 hqp hqW (fun y => γ y ≠ 0)
        (fun y hy hy0 => hγW y hy hy0) x hx (hγW x hx hγx)
      have hc' : (((arcs R).filter (fun y => diag q x y ∧ γ y ≠ 0)).card : ℝ) ≤ qperp := by
        exact_mod_cast hc
      exact mul_le_mul_of_nonneg_right hc' (by positivity)
  calc ∑ p₁ ∈ arcs R, ∑ p₂ ∈ arcs R, (if diag q p₁ p₂ then γ p₁ ^ 2 * γ p₂ ^ 2 else 0)
      ≤ ∑ p₁ ∈ arcs R, ∑ p₂ ∈ arcs R, (u p₁ p₂ / 2 + u p₂ p₁ / 2) :=
        sum_le_sum fun p₁ _ => sum_le_sum fun p₂ _ => hpt p₁ p₂
    _ = (∑ p₁ ∈ arcs R, ∑ p₂ ∈ arcs R, u p₁ p₂) / 2 +
          (∑ p₂ ∈ arcs R, ∑ p₁ ∈ arcs R, u p₂ p₁) / 2 := by
        simp only [sum_add_distrib, sum_div]
        congr 1
        exact Finset.sum_comm
    _ ≤ (∑ x ∈ arcs R, qperp * γ x ^ 4) / 2 + (∑ x ∈ arcs R, qperp * γ x ^ 4) / 2 := by
        have hA : ∑ x ∈ arcs R, ∑ y ∈ arcs R, u x y ≤ ∑ x ∈ arcs R, qperp * γ x ^ 4 :=
          sum_le_sum hrow
        linarith
    _ = qperp * ∑ p ∈ arcs R, γ p ^ 4 := by rw [← mul_sum]; ring

/-! ### The `μ²/φ³` tail -/

theorem sum_arcs_eq (R : ℕ) (g : ℕ → ℝ) :
    ∑ p ∈ arcs R, g p.1 = ∑ q₀ ∈ Icc 1 R, ((Nat.totient q₀ : ℕ) : ℝ) * g q₀ := by
  unfold arcs
  rw [sum_filter, sum_product]
  refine sum_congr rfl fun q₀ hq₀ => ?_
  dsimp only
  have hq₀R : q₀ ≤ R := (mem_Icc.1 hq₀).2
  have hset : (range R).filter (fun a => a < q₀ ∧ Nat.Coprime a q₀) =
      (range q₀).filter (fun a => Nat.Coprime q₀ a) := by
    ext a
    simp only [mem_filter, mem_range]
    constructor
    · rintro ⟨-, h1, h2⟩; exact ⟨h1, h2.symm⟩
    · rintro ⟨h1, h2⟩; exact ⟨by omega, h1, h2.symm⟩
  rw [← sum_filter, hset, sum_const, nsmul_eq_mul, Nat.totient_eq_card_coprime]

/-- `φ(q₀) γ(q₀)⁴ ≤ φ(q₀) μ(q₀)²/φ(q₀)⁴` when `γ(q₀) ≠ 0`. -/
theorem totient_gB_pow_four_le (W q₀ : ℕ) (h : Nat.Coprime q₀ W ∧ 1 < q₀) :
    ((Nat.totient q₀ : ℕ) : ℝ) * gB W q₀ ^ 4 ≤
      ((Nat.totient q₀ : ℕ) : ℝ) * (((ArithmeticFunction.moebius q₀ : ℝ)) ^ 2 /
        ((Nat.totient q₀ : ℕ) : ℝ) ^ 4) := by
  unfold gB
  rw [if_pos h]
  have hφ : (0 : ℝ) < ((Nat.totient q₀ : ℕ) : ℝ) := by
    exact_mod_cast Nat.totient_pos.2 (by have := h.2; omega)
  have hm0 : 0 ≤ ((ArithmeticFunction.moebius q₀ : ℝ)) ^ 2 := sq_nonneg _
  have hm1 := moebius_sq_le_one q₀
  have h8 : (((ArithmeticFunction.moebius q₀ : ℝ)) ^ 2) ^ 4 ≤ ((ArithmeticFunction.moebius q₀ : ℝ)) ^ 2 :=
    pow_le_of_le_one hm0 hm1 (by norm_num)
  rw [div_pow]
  refine mul_le_mul_of_nonneg_left ?_ hφ.le
  exact div_le_div_of_nonneg_right h8 (by positivity)

/-- **R13.6e** (via `HL_MuPhiTail.coprime_tail_le`): `∑_{p ∈ arcs R} γ_p⁴ ≤ 2e^{14}/w²`
for `W = ∏_{p ≤ w} p`, `w ≥ 1`. -/
theorem sum_gB_pow_four_le (w R : ℕ) (hw : 1 ≤ w) :
    ∑ p ∈ arcs R, gB (primorial w) p.1 ^ 4 ≤ 2 * Real.exp 14 / (w : ℝ) ^ 2 := by
  rw [sum_arcs_eq R (fun q₀ => gB (primorial w) q₀ ^ 4)]
  refine le_trans ?_ (coprime_tail_le w R (primorial w) hw)
  -- restrict to `q₀` with `γ(q₀) ≠ 0`
  have hsplit : ∑ q₀ ∈ Icc 1 R, ((Nat.totient q₀ : ℕ) : ℝ) * gB (primorial w) q₀ ^ 4 =
      ∑ q₀ ∈ (Icc 1 R).filter (fun q₀ => Nat.Coprime q₀ (primorial w) ∧ 1 < q₀),
        ((Nat.totient q₀ : ℕ) : ℝ) * gB (primorial w) q₀ ^ 4 := by
    rw [sum_filter]
    refine sum_congr rfl fun q₀ _ => ?_
    split_ifs with h
    · rfl
    · unfold gB; rw [if_neg h]; ring
  rw [hsplit]
  calc ∑ q₀ ∈ (Icc 1 R).filter (fun q₀ => Nat.Coprime q₀ (primorial w) ∧ 1 < q₀),
        ((Nat.totient q₀ : ℕ) : ℝ) * gB (primorial w) q₀ ^ 4
      ≤ ∑ q₀ ∈ (Icc 1 R).filter (fun q₀ => Nat.Coprime q₀ (primorial w) ∧ 1 < q₀),
        ((Nat.totient q₀ : ℕ) : ℝ) * (((ArithmeticFunction.moebius q₀ : ℝ)) ^ 2 /
          ((Nat.totient q₀ : ℕ) : ℝ) ^ 4) :=
        sum_le_sum fun q₀ hq₀ => totient_gB_pow_four_le _ _ (mem_filter.1 hq₀).2
    _ ≤ ∑ r ∈ (Ioc w R).filter (fun r => Nat.Coprime r (primorial w)),
        ((Nat.totient r : ℕ) : ℝ) * (((ArithmeticFunction.moebius r : ℝ)) ^ 2 /
          ((Nat.totient r : ℕ) : ℝ) ^ 4) := by
        refine sum_le_sum_of_subset_of_nonneg (fun q₀ hq₀ => ?_) fun r _ _ => by positivity
        rw [mem_filter, mem_Icc] at hq₀
        rw [mem_filter, mem_Ioc]
        exact ⟨⟨lt_of_coprime_primorial hq₀.2.1 hq₀.2.2, hq₀.1.2⟩, hq₀.2.1⟩

end H4P.HL.E.R13Major
