import DigitSums.H4P.HL.E.R13_MajorAssembly
import DigitSums.H4P.HL.D.R2_BaseTerm

/-!
# R13.6b (Duet E): the single-arc `L²` bound from the arc approximation (`lem:parseval-sharp`)

Paper: `notes/duet/out/D/h4-v7.2/H4-final-v7.3.tex`, l.288:

> On a major arc `α = a/q₀ + ξ`, by Siegel–Walfisz [MV07, Corollary 11.19] (numbering not
> verified) `f̂(α) = g(q₀, a)·1̂(ξ) + O(X' L^{-B})` with `|g| ≤ μ²(q₀)/φ(q₀)` …

**Finding (gap, l.288).** The paper states this approximation without the partial summation
(Siegel–Walfisz counts primes in progressions on windows; `f̂` carries the phase `e(-nξ)` and a
sum over `n ↦ Wn + b'`) and without evaluating the singular factor `g` (a Ramanujan sum when
`(q₀, W) = 1`; zero when `(q₀, W) > 1`, by the `W`-trick; zero when `q₀ = 1`, where the `-1` in
`f` cancels the main term). We split this step into:

* `ramanujan_coprime` (**R13.6b-ii-α**, proved here): `∑_{u < q, (u,q)=1} e(ut/q) = μ(q)` for
  `(t, q) = 1` — the evaluation of `g` for `(q₀, W) = 1`.
* `ArcApprox` (**R13.6b-ii**, open, named): the pointwise approximation on one arc, with the
  singular factor bounded by `gB W q₀`.
* `SWtoArcApprox` (open, named): `SiegelWalfisz → ArcApprox` for `1 ≤ k ≤ d`, `w → ∞`,
  `W ≤ log X` (plan below).
* `arcL2_of_arcApprox` (**R13.6b-iii**, proved here): `ArcApprox → ArcL2`, via Parseval for `1̂`
  (`integral_Fsq_shift`) and `|arc| ≤ 2ρ` (`integral_arcSet_le`).
* `majorArcBound_of_SW` (**R13.6**): `SiegelWalfisz` + `SWtoArcApprox` ⇒ `MajorArcBound` (for
  the `k`, `η`, `w` where it is used).

### Plan for `SWtoArcApprox` (not formalised here; estimated 600–900 lines)

1. (R13.6b-i, ~200 l.) SW on subintervals: from the window form `(X, 2X]` by dyadic halving
   (`(Y, Z] = (Z/2, Z] − (Z/2, Y]`, recursively, error geometric), for moduli `≤ (log X)^N`.
2. (~80 l.) Drop prime powers: `∑_{m ≤ x} (Λ - Λ_prime)(m) ≪ √x log x`.
3. (~150 l.) Residue decomposition: for `α = a/q₀ + ξ`, split `n` mod `q₀`; `Wn + b' ≡ c`
   mod `W q₀`; for `(q₀, W) = 1` the classes are those of `(Wu + b', q₀) = 1`, giving
   `(φ(W)/W)·(W/(φ(W)φ(q₀)))·∑_u e(-ua/q₀) = μ(q₀)/φ(q₀)·e(·)` by `ramanujan_coprime`
   (after the bijection `u ↦ Wu + b'` mod `q₀`); for `(q₀, W) > 1` the density condition is
   periodic modulo a proper divisor and the sum vanishes (`HL_Parseval.sum_e_div`).
4. (~150 l.) Partial summation in `n` against `e(-nξ)`, `|ξ| ≤ L^D/X'`: costs a factor
   `1 + 2^{d+1} L^D`, absorbed since SW saves any power of `L`.
5. (~60 l.) The `-1` term: `|∑_{n ∈ I} e(-nα)| ≪ q₀ (1 + |I||ξ|)` for `q₀ > 1`;
   for `q₀ = 1` it cancels the main term exactly.

## Main results (DRAFT: written, not compiled — `/home/claude/gate/READY` was absent)
-/

open Finset MeasureTheory Filter
open scoped Classical

namespace H4P.HL.E.R13Major

open H4P.SpecHL H4P.HL H4P.HL.E.R13

/-! ### R13.6b-ii-α: the Ramanujan sum at an argument coprime to the modulus -/

/-- `∑_{d ∣ n} μ(d) = [n = 1]`. -/
theorem sum_moebius_divisors (n : ℕ) :
    ∑ d ∈ n.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℂ) = if n = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℂ => f n)
    (ArithmeticFunction.coe_moebius_mul_coe_zeta (R := ℂ))
  simp only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.intCoe_apply,
    ArithmeticFunction.one_apply] at h
  exact h

/-- The multiples of `d ∣ q` below `q`. -/
theorem filter_dvd_range (q d : ℕ) (hd : d ∣ q) (hd0 : 0 < d) :
    (range q).filter (fun u => d ∣ u) = (range (q / d)).image (fun v => d * v) := by
  ext u
  simp only [mem_filter, mem_range, mem_image]
  constructor
  · rintro ⟨hu, v, rfl⟩
    refine ⟨v, ?_, rfl⟩
    rw [Nat.lt_div_iff_mul_lt' hd]; exact hu
  · rintro ⟨v, hv, rfl⟩
    refine ⟨?_, dvd_mul_right d v⟩
    rw [Nat.lt_div_iff_mul_lt' hd] at hv; exact hv

/-- For `d ∣ q`: `∑_{u < q, d ∣ u} e(ut/q) = (q/d)·[q/d ∣ t]`. -/
theorem sum_dvd_e (q d : ℕ) (hq : 0 < q) (hd : d ∣ q) (t : ℤ) :
    ∑ u ∈ (range q).filter (fun u => d ∣ u), e ((u : ℝ) * t / q) =
      if ((q / d : ℕ) : ℤ) ∣ t then ((q / d : ℕ) : ℂ) else 0 := by
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd hq
  have hm0 : 0 < q / d := Nat.div_pos (Nat.le_of_dvd hq hd) hd0
  rw [filter_dvd_range q d hd hd0, sum_image (fun v _ v' _ h => Nat.eq_of_mul_eq_mul_left hd0 h)]
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = q / d := ⟨_, rfl⟩
  have hqdm : q = d * m := by rw [hm, Nat.mul_div_cancel' hd]
  rw [← hm] at hm0 ⊢
  have hdR : (d : ℝ) ≠ 0 := by
    have : (0 : ℝ) < d := by exact_mod_cast hd0
    exact ne_of_gt this
  have h : ∀ v : ℕ, e (((d * v : ℕ) : ℝ) * t / q) = e ((v : ℝ) * t / m) := by
    intro v
    congr 1
    rw [hqdm]; push_cast
    rw [mul_assoc, mul_div_mul_left _ _ hdR]
  simp only [h]
  exact sum_e_div m hm0 t

/-- **R13.6b-ii-α (Ramanujan).** For `(t, q) = 1`: `∑_{u < q, (u,q) = 1} e(ut/q) = μ(q)`. -/
theorem ramanujan_coprime (q : ℕ) (hq : 0 < q) (t : ℤ) (ht : Int.gcd t q = 1) :
    ∑ u ∈ (range q).filter (fun u => Nat.Coprime u q), e ((u : ℝ) * t / q) =
      ((ArithmeticFunction.moebius q : ℤ) : ℂ) := by
  set g : ℕ → ℂ := fun u => e ((u : ℝ) * t / q) with hg
  -- `1[(u,q)=1] = ∑_{d ∣ q, d ∣ u} μ(d)`
  have hdiv : ∀ u : ℕ, (Nat.gcd u q).divisors = q.divisors.filter (fun d => d ∣ u) := by
    intro u
    ext d
    have hg0 : Nat.gcd u q ≠ 0 := Nat.gcd_ne_zero_right hq.ne'
    simp only [Nat.mem_divisors, mem_filter, Nat.dvd_gcd_iff]
    constructor
    · rintro ⟨⟨h1, h2⟩, _⟩; exact ⟨⟨h2, hq.ne'⟩, h1⟩
    · rintro ⟨⟨h2, _⟩, h1⟩; exact ⟨⟨h1, h2⟩, hg0⟩
  have step1 : ∑ u ∈ (range q).filter (fun u => Nat.Coprime u q), g u =
      ∑ u ∈ range q, ∑ d ∈ q.divisors,
        (if d ∣ u then ((ArithmeticFunction.moebius d : ℤ) : ℂ) else 0) * g u := by
    rw [sum_filter]
    refine sum_congr rfl fun u _ => ?_
    rw [← sum_mul, ← sum_filter, ← hdiv u, sum_moebius_divisors]
    by_cases h : Nat.Coprime u q
    · rw [if_pos h, if_pos h, one_mul]
    · rw [if_neg h, if_neg h, zero_mul]
  have step2 : ∑ u ∈ range q, ∑ d ∈ q.divisors,
        (if d ∣ u then ((ArithmeticFunction.moebius d : ℤ) : ℂ) else 0) * g u =
      ∑ d ∈ q.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℂ) *
        ∑ u ∈ (range q).filter (fun u => d ∣ u), g u := by
    rw [sum_comm]
    refine sum_congr rfl fun d _ => ?_
    rw [mul_sum, sum_filter]
    refine sum_congr rfl fun u _ => ?_
    split_ifs <;> simp
  have step3 : ∀ d ∈ q.divisors, ∑ u ∈ (range q).filter (fun u => d ∣ u), g u =
      if d = q then 1 else 0 := by
    intro d hd
    have hdq : d ∣ q := (Nat.mem_divisors.1 hd).1
    rw [hg, sum_dvd_e q d hq hdq t]
    by_cases hdq' : d = q
    · rw [hdq']
      simp [Nat.div_self hq]
    · have hnd : ¬ (((q / d : ℕ) : ℤ) ∣ t) := by
        intro hdvd
        -- `q/d ∣ t` and `q/d ∣ q` force `q/d = 1`, i.e. `d = q`
        have h1 : (q / d) ∣ Int.gcd t q :=
          Int.dvd_gcd hdvd (by exact_mod_cast Nat.div_dvd_of_dvd hdq)
        rw [ht] at h1
        have h2 : q / d = 1 := Nat.dvd_one.1 h1
        apply hdq'
        have := Nat.div_mul_cancel hdq
        rw [h2, one_mul] at this
        exact this
      rw [if_neg hnd, if_neg hdq']
  rw [step1, step2]
  have step4 : ∑ d ∈ q.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℂ) *
        ∑ u ∈ (range q).filter (fun u => d ∣ u), g u =
      ∑ d ∈ q.divisors, (if d = q then ((ArithmeticFunction.moebius d : ℤ) : ℂ) else 0) :=
    sum_congr rfl fun d hd => by rw [step3 d hd, mul_ite, mul_one, mul_zero]
  rw [step4, sum_ite_eq', if_pos (Nat.mem_divisors.2 ⟨dvd_rfl, hq.ne'⟩)]

/-! ### Periodicity, Parseval for a shifted `F`, and the measure of an arc -/

theorem fhat_add_one (S : Finset ℤ) (g : ℤ → ℂ) (α : ℝ) : fhat S g (α + 1) = fhat S g α := by
  unfold fhat
  refine sum_congr rfl fun n _ => ?_
  have h : -((n : ℝ) * (α + 1)) = -((n : ℝ) * α) + ((-n : ℤ) : ℝ) := by push_cast; ring
  rw [h, e_add', e_int_mul, mul_one]

theorem Fsq_periodic (S : Finset ℤ) (f : ℤ → ℝ) : Function.Periodic (Fsq S f) 1 := by
  intro α
  unfold Fsq
  rw [fhat_add_one]

/-- Parseval for a shifted `F`: `∫₀¹ F(α - c) dα = ∑ f²`. -/
theorem integral_Fsq_shift (S : Finset ℤ) (f : ℤ → ℝ) (c : ℝ) :
    ∫ α in (0 : ℝ)..1, Fsq S f (α - c) = ∑ n ∈ S, f n ^ 2 := by
  rw [intervalIntegral.integral_comp_sub_right]
  have h := (Fsq_periodic S f).intervalIntegral_add_eq (0 - c) 0
  rw [show (1 : ℝ) - c = 0 - c + 1 by ring, h, zero_add, integral_Fsq]

/-- `|x| ≤ ‖x‖` for `|x| ≤ 1/2`. -/
theorem abs_le_distZ {x : ℝ} (hx : |x| ≤ 1 / 2) : |x| ≤ distZ x := by
  unfold distZ
  rcases eq_or_ne (round x) 0 with h | h
  · rw [h]; simp
  · have h1 : (1 : ℝ) ≤ |((round x : ℤ) : ℝ)| := by
      have : (1 : ℤ) ≤ |round x| := Int.one_le_abs h
      exact_mod_cast this
    have h2 : |((round x : ℤ) : ℝ)| - |x| ≤ |((round x : ℤ) : ℝ) - x| :=
      abs_sub_abs_le_abs_sub _ _
    rw [abs_sub_comm] at h2
    linarith

theorem integral_indicator_Icc_le (a b u v : ℝ) (hab : a ≤ b) (huv : u ≤ v) :
    ∫ x in a..b, (Set.Icc u v).indicator (fun _ => (1 : ℝ)) x ≤ v - u := by
  rw [intervalIntegral.integral_of_le hab, setIntegral_indicator measurableSet_Icc,
    setIntegral_const, smul_eq_mul, mul_one]
  calc volume.real (Set.Ioc a b ∩ Set.Icc u v) ≤ volume.real (Set.Icc u v) :=
        measureReal_mono Set.inter_subset_right measure_Icc_lt_top.ne
    _ = v - u := Real.volume_real_Icc_of_le huv

/-- **The measure of an arc**: `∫₀¹ 1_{‖α - c‖ ≤ ρ} ≤ 2ρ`. -/
theorem integral_arcSet_le (ρ c : ℝ) (hρ : 0 ≤ ρ) :
    ∫ α in (0 : ℝ)..1, (arcSet ρ c).indicator (fun _ => (1 : ℝ)) α ≤ 2 * ρ := by
  have hper : Function.Periodic ((arcSet ρ c).indicator (fun _ => (1 : ℝ))) 1 := by
    intro α
    have hmem : α + 1 ∈ arcSet ρ c ↔ α ∈ arcSet ρ c := by
      show distZ (α + 1 - c) ≤ ρ ↔ distZ (α - c) ≤ ρ
      rw [show α + 1 - c = (α - c) + ((1 : ℤ) : ℝ) by push_cast; ring, distZ_add_int]
    by_cases h : α ∈ arcSet ρ c
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hmem.2 h)]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (fun h' => h (hmem.1 h'))]
  have h1 := hper.intervalIntegral_add_eq 0 (c - 1 / 2)
  rw [zero_add] at h1
  rw [h1]
  have hle : c - 1 / 2 ≤ c - 1 / 2 + 1 := by linarith
  have hind0 : ∀ (S : Set ℝ) (x : ℝ), 0 ≤ S.indicator (fun _ => (1 : ℝ)) x :=
    fun S x => Set.indicator_nonneg (fun _ _ => zero_le_one) x
  calc ∫ α in (c - 1 / 2)..(c - 1 / 2 + 1), (arcSet ρ c).indicator (fun _ => (1 : ℝ)) α
      ≤ ∫ α in (c - 1 / 2)..(c - 1 / 2 + 1),
          (Set.Icc (c - ρ) (c + ρ)).indicator (fun _ => (1 : ℝ)) α := by
        rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle]
        refine integral_mono_of_nonneg (Eventually.of_forall fun α => hind0 _ α)
          ((continuous_const.integrableOn_Ioc).indicator measurableSet_Icc)
          ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun α hα => ?_))
        by_cases h : α ∈ arcSet ρ c
        · have hα' : |α - c| ≤ 1 / 2 := by
            rw [abs_le]; constructor <;> linarith [hα.1, hα.2]
          have hd : |α - c| ≤ ρ := (abs_le_distZ hα').trans h
          have hI : α ∈ Set.Icc (c - ρ) (c + ρ) := by
            rw [abs_le] at hd; constructor <;> linarith [hd.1, hd.2]
          rw [Set.indicator_of_mem h, Set.indicator_of_mem hI]
        · rw [Set.indicator_of_notMem h]; exact hind0 _ α
    _ ≤ (c + ρ) - (c - ρ) := integral_indicator_Icc_le _ _ _ _ hle (by linarith)
    _ = 2 * ρ := by ring

/-! ### R13.6b-iii: `ArcApprox → ArcL2` -/

/-- The interval on which `f` lives: `X' < n ≤ 2^{d+1} X'`. -/
noncomputable def Iv (d w : ℕ) (X : ℝ) : Finset ℤ :=
  Finset.Ioc (⌊D.R15.Xp w X⌋₊ : ℤ) (⌊2 ^ (d + 1) * D.R15.Xp w X⌋₊ : ℤ)

theorem card_Iv_le (d w : ℕ) (X : ℝ) (hX : 0 ≤ D.R15.Xp w X) :
    ((Iv d w X).card : ℝ) ≤ 2 ^ (d + 1) * D.R15.Xp w X := by
  have hsub : Iv d w X ⊆ Finset.Icc (1 : ℤ) (⌊2 ^ (d + 1) * D.R15.Xp w X⌋₊ : ℤ) := by
    intro n hn
    simp only [Iv, Finset.mem_Ioc] at hn
    simp only [Finset.mem_Icc]
    constructor
    · have : (0 : ℤ) ≤ (⌊D.R15.Xp w X⌋₊ : ℤ) := Nat.cast_nonneg _
      omega
    · exact hn.2
  have h1 := card_le_card hsub
  rw [Int.card_Icc] at h1
  have h2 : ((⌊2 ^ (d + 1) * D.R15.Xp w X⌋₊ : ℤ) + 1 - 1).toNat =
      ⌊2 ^ (d + 1) * D.R15.Xp w X⌋₊ := by simp
  rw [h2] at h1
  calc ((Iv d w X).card : ℝ) ≤ (⌊2 ^ (d + 1) * D.R15.Xp w X⌋₊ : ℝ) := by exact_mod_cast h1
    _ ≤ 2 ^ (d + 1) * D.R15.Xp w X := Nat.floor_le (mul_nonneg (by positivity) hX)

/-- **Open child R13.6b-ii (the arc approximation, l.288).** On the arc of radius `L^D/X'`
around `a/q₀` (`q₀ ≤ L^b`): `|f̂(α)| ≤ γ(q₀)|1̂_I(α - a/q₀)| + X'/L^{B'}`, `γ = gB W`,
`I = (X', 2^{d+1}X']`. -/
def ArcApprox (d k : ℕ) (w : ℝ → ℕ) : Prop :=
  ∀ ba Da B' : ℝ, 0 < ba → 0 < Da → ∀ᶠ X : ℝ in atTop, ∀ b r : ℕ,
    (r, b) ∈ C3.R5BU.admPairsBU d (w X) → ∀ p ∈ arcs ⌊Real.log X ^ ba⌋₊, ∀ α : ℝ,
      distZ (α - ctr p) ≤ Real.log X ^ Da / D.R15.Xp (w X) X →
        ‖fhat (D.R13.Sf d (w X) X) (fun n => ((D.R15.fZ d k (w X) b r X n : ℝ) : ℂ)) α‖ ≤
          gB (primorial (w X)) p.1 *
              ‖fhat (Iv d (w X) X) (fun _ => ((1 : ℝ) : ℂ)) (α - ctr p)‖ +
            D.R15.Xp (w X) X / Real.log X ^ B'

/-- **Open child (the analytic number theory of l.288):** Siegel–Walfisz gives the arc
approximation wherever `MajorArcBound` is used. Plan in the module docstring. -/
def SWtoArcApprox : Prop :=
  H4P.HL.D.Inputs.SiegelWalfisz → ∀ d k : ℕ, 1 ≤ k → k ≤ d → ∀ w : ℝ → ℕ,
    Tendsto w atTop atTop → (∀ᶠ X : ℝ in atTop, (primorial (w X) : ℝ) ≤ Real.log X) →
      ArcApprox d k w

/-- **R13.6b-iii**: `ArcApprox → ArcL2`. -/
theorem arcL2_of_arcApprox (d k : ℕ) (w : ℝ → ℕ) (hA : ArcApprox d k w) : ArcL2 d k w := by
  intro ba Da Bx hba hDa
  filter_upwards [hA ba Da ((Bx + Da + 2) / 2) hba hDa,
    Real.tendsto_log_atTop.eventually_ge_atTop 2, eventually_gt_atTop (0 : ℝ)]
    with X hAX hL2 hX0
  intro b r hadm p hp
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = Real.log X := ⟨_, rfl⟩
  obtain ⟨Xp, hXp⟩ : ∃ Xp : ℝ, Xp = D.R15.Xp (w X) X := ⟨_, rfl⟩
  obtain ⟨γ, hγ⟩ : ∃ γ : ℝ, γ = gB (primorial (w X)) p.1 := ⟨_, rfl⟩
  have hLpos : 0 < L := by rw [hL]; linarith
  have hL2' : 2 ≤ L := by rw [hL]; exact hL2
  have hWpos : (0 : ℝ) < primorial (w X) := by exact_mod_cast HL2a.primorial_pos (w X)
  have hXp0 : 0 < Xp := by rw [hXp]; exact div_pos hX0 hWpos
  have hγ0 : 0 ≤ γ := by rw [hγ]; exact gB_nonneg _ _
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = L ^ Da / Xp := ⟨_, rfl⟩
  have hρ0 : 0 ≤ ρ := by rw [hρ]; exact div_nonneg (Real.rpow_nonneg hLpos.le _) hXp0.le
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = Xp / L ^ ((Bx + Da + 2) / 2) := ⟨_, rfl⟩
  have hE0 : 0 ≤ E := by
    rw [hE]; exact div_nonneg hXp0.le (Real.rpow_nonneg hLpos.le _)
  set F := Fsq (D.R13.Sf d (w X) X) (D.R15.fZ d k (w X) b r X) with hF
  set G : ℝ → ℝ := fun α => Fsq (Iv d (w X) X) (fun _ => (1 : ℝ)) (α - ctr p) with hG
  set Hn : ℝ → ℝ := (arcSet ρ (ctr p)).indicator (fun _ => (1 : ℝ)) with hH
  -- pointwise: `1_arc F ≤ 2γ² G + 2E² 1_arc`
  have hpt : ∀ α, (arcSet ρ (ctr p)).indicator F α ≤ 2 * γ ^ 2 * G α + 2 * E ^ 2 * Hn α := by
    intro α
    have hG0 : 0 ≤ G α := Fsq_nonneg _ _ _
    by_cases h : α ∈ arcSet ρ (ctr p)
    · rw [Set.indicator_of_mem h]
      have hH1 : Hn α = 1 := by rw [hH, Set.indicator_of_mem h]
      rw [hH1, mul_one]
      have happ := hAX b r hadm p hp α (by rw [← hL, ← hXp, ← hρ]; exact h)
      rw [← hL, ← hXp, ← hγ, ← hE] at happ
      have hn0 : 0 ≤ ‖fhat (D.R13.Sf d (w X) X)
          (fun n => ((D.R15.fZ d k (w X) b r X n : ℝ) : ℂ)) α‖ := norm_nonneg _
      have hFα : F α = ‖fhat (D.R13.Sf d (w X) X)
          (fun n => ((D.R15.fZ d k (w X) b r X n : ℝ) : ℂ)) α‖ ^ 2 := rfl
      have hGα : G α = ‖fhat (Iv d (w X) X) (fun _ => ((1 : ℝ) : ℂ)) (α - ctr p)‖ ^ 2 := rfl
      rw [hFα, hGα]
      have hy0 : 0 ≤ ‖fhat (Iv d (w X) X) (fun _ => ((1 : ℝ) : ℂ)) (α - ctr p)‖ := norm_nonneg _
      have hsq := pow_le_pow_left₀ hn0 happ 2
      nlinarith [sq_nonneg (γ * ‖fhat (Iv d (w X) X) (fun _ => ((1 : ℝ) : ℂ)) (α - ctr p)‖ - E)]
    · rw [Set.indicator_of_notMem h]
      have hH0 : 0 ≤ Hn α := Set.indicator_nonneg (fun _ _ => zero_le_one) α
      have := mul_nonneg (mul_nonneg zero_le_two (sq_nonneg γ)) hG0
      have := mul_nonneg (mul_nonneg zero_le_two (sq_nonneg E)) hH0
      linarith
  -- integrate
  have hGint : IntegrableOn G (Set.Ioc (0 : ℝ) 1) :=
    ((continuous_Fsq _ _).comp (continuous_id.sub continuous_const)).integrableOn_Ioc
  have hHint : IntegrableOn Hn (Set.Ioc (0 : ℝ) 1) :=
    (continuous_const.integrableOn_Ioc).indicator (measurableSet_arcSet _ _)
  have hint : ∫ α in (0 : ℝ)..1, (arcSet ρ (ctr p)).indicator F α ≤
      2 * γ ^ 2 * (∫ α in (0 : ℝ)..1, G α) + 2 * E ^ 2 * (∫ α in (0 : ℝ)..1, Hn α) := by
    simp only [intervalIntegral.integral_of_le (zero_le_one' ℝ)]
    calc (∫ α in Set.Ioc (0 : ℝ) 1, (arcSet ρ (ctr p)).indicator F α)
        ≤ ∫ α in Set.Ioc (0 : ℝ) 1, (2 * γ ^ 2 * G α + 2 * E ^ 2 * Hn α) :=
          integral_mono_of_nonneg
            (Eventually.of_forall fun α => Set.indicator_nonneg (fun y _ => Fsq_nonneg _ _ y) α)
            ((hGint.const_mul _).add (hHint.const_mul _)) (Eventually.of_forall hpt)
      _ = 2 * γ ^ 2 * (∫ α in Set.Ioc (0 : ℝ) 1, G α) +
            2 * E ^ 2 * (∫ α in Set.Ioc (0 : ℝ) 1, Hn α) := by
          rw [integral_add (hGint.const_mul _) (hHint.const_mul _), integral_const_mul,
            integral_const_mul]
  have hGval : ∫ α in (0 : ℝ)..1, G α = ((Iv d (w X) X).card : ℝ) := by
    simp only [hG]
    rw [integral_Fsq_shift]
    simp
  have hHval : ∫ α in (0 : ℝ)..1, Hn α ≤ 2 * ρ := by
    rw [hH]; exact integral_arcSet_le ρ (ctr p) hρ0
  have hcard := card_Iv_le d (w X) X (by rw [← hXp]; exact hXp0.le)
  rw [← hXp] at hcard
  -- the error term: `4E²ρ = 4 X'/(L^{Bx} L²) ≤ X'/L^{Bx}`
  have hLB : 0 < L ^ Bx := Real.rpow_pos_of_pos hLpos _
  have hLD : 0 < L ^ Da := Real.rpow_pos_of_pos hLpos _
  have hpow : (L ^ ((Bx + Da + 2) / 2)) ^ 2 = L ^ Bx * L ^ Da * L ^ 2 := by
    have h1 : (L ^ ((Bx + Da + 2) / 2)) ^ 2 =
        L ^ ((Bx + Da + 2) / 2) * L ^ ((Bx + Da + 2) / 2) := sq _
    have h2 : L ^ ((Bx + Da + 2) / 2) * L ^ ((Bx + Da + 2) / 2) =
        L ^ ((Bx + Da + 2) / 2 + (Bx + Da + 2) / 2) := (Real.rpow_add hLpos _ _).symm
    have h3 : (Bx + Da + 2) / 2 + (Bx + Da + 2) / 2 = Bx + Da + 2 := by ring
    have h4 : L ^ (Bx + Da + 2) = L ^ Bx * L ^ Da * L ^ (2 : ℝ) := by
      rw [Real.rpow_add hLpos, Real.rpow_add hLpos]
    rw [h1, h2, h3, h4, Real.rpow_two]
  have hE2 : E ^ 2 = Xp ^ 2 / (L ^ Bx * L ^ Da * L ^ 2) := by
    rw [hE, div_pow, hpow]
  have herr : 2 * E ^ 2 * (2 * ρ) ≤ Xp / L ^ Bx := by
    rw [hE2, hρ]
    have hL4 : 4 ≤ L ^ 2 := by nlinarith
    have hXne : Xp ≠ 0 := hXp0.ne'
    have hLBne : L ^ Bx ≠ 0 := hLB.ne'
    have hLDne : L ^ Da ≠ 0 := hLD.ne'
    have hLne : L ≠ 0 := hLpos.ne'
    have e1 : 2 * (Xp ^ 2 / (L ^ Bx * L ^ Da * L ^ 2)) * (2 * (L ^ Da / Xp)) =
        (Xp / L ^ Bx) * (4 / L ^ 2) := by
      field_simp <;> ring
    rw [e1]
    have h4 : 4 / L ^ 2 ≤ 1 := by rw [div_le_one (pow_pos hLpos 2)]; exact hL4
    have h0 : 0 ≤ Xp / L ^ Bx := div_nonneg hXp0.le hLB.le
    calc Xp / L ^ Bx * (4 / L ^ 2) ≤ Xp / L ^ Bx * 1 := mul_le_mul_of_nonneg_left h4 h0
      _ = Xp / L ^ Bx := mul_one _
  -- conclude
  have hmain : ∫ α in (0 : ℝ)..1, (arcSet ρ (ctr p)).indicator F α ≤
      2 * γ ^ 2 * (2 ^ (d + 1) * Xp) + Xp / L ^ Bx := by
    have h1 : 2 * γ ^ 2 * (∫ α in (0 : ℝ)..1, G α) ≤ 2 * γ ^ 2 * (2 ^ (d + 1) * Xp) := by
      rw [hGval]; exact mul_le_mul_of_nonneg_left hcard (by positivity)
    have h2 : 2 * E ^ 2 * (∫ α in (0 : ℝ)..1, Hn α) ≤ 2 * E ^ 2 * (2 * ρ) :=
      mul_le_mul_of_nonneg_left hHval (by positivity)
    linarith
  rw [hρ, hL, hXp, hγ] at hmain
  exact hmain

/-- **R13.6** (the node): `SiegelWalfisz` (accepted Input) and the open child `SWtoArcApprox`
give `MajorArcBound` for `1 ≤ k ≤ d`, `η > 0`, `w → ∞`, `W ≤ log X` — exactly where
`R15ChildrenArcs` uses it. -/
theorem majorArcBound_of_SW (hSW : H4P.HL.D.Inputs.SiegelWalfisz) (hstep : SWtoArcApprox)
    (K : C3.KappaData) (κ : ℝ) (d k : ℕ) (η : ℝ) (w : ℝ → ℕ) (hk1 : 1 ≤ k) (hkd : k ≤ d)
    (hη : 0 < η) (hw : Tendsto w atTop atTop)
    (hW : ∀ᶠ X : ℝ in atTop, (primorial (w X) : ℝ) ≤ Real.log X) :
    MajorArcBound K κ d k η w :=
  majorArcBound_of_arcL2 K κ d k η w hk1 hη hw hW
    (arcL2_of_arcApprox d k w (hstep hSW d k hk1 hkd w hw hW))

end H4P.HL.E.R13Major
