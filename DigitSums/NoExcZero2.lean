import Mathlib
import DigitSums.PublishedInputs

/-!
# No exceptional zero for the moduli `2^k` (W6f)

Paper: D5 (`prime_plus_integer_every_n.tex`), §`sec:fr-inputs`, item PNT (line 1257): "For
`q = 2^k` there is none [no exceptional zero]. Every real character modulo `2^k` is induced by the
principal character or by one of the primitive characters of conductor 4 or 8 ...".

What is Lean-checked here, with no hypothesis:
* `factorsThrough_eight`: every real character (`χ^2 = 1`) modulo `2^k`, `k ≥ 3`, factors through
  modulus `8` (via: every `a ≡ 1 (mod 8)` is a square modulo `2^k`, `exists_sq_mod_two_pow`);
* `LFunction_changeLevel_eight`: lifting from modulus `8` to `2^k` does not change the `L`-function;
* `noRealZero_realChar_pow2`: there is `c₀ > 0` such that, for `c ≤ c₀`, no real character modulo
  `2^k` (`k ≥ 1`) has a real zero in `(1 - c/log 2^k, 1)` (continuity at `1` of the finitely many
  `L`-functions modulo `2, 4, 8`, Mathlib's `L(1, χ) ≠ 0` and the pole of `ζ`).

The paper proves more (no real zero in `(0, 1)` at all, by positivity of alternating series); only
the part near `1` is formalized, which is all that the exceptional-zero condition needs; the
constant `c₀` is therefore not explicit.

Consequences:
* `PNT2_of_DavenportReal`, `PNT2_of_DavenportRealSmall`: Davenport Ch. 20 with the exceptional zero
  in the classical sense (real characters only: the paper's own reading) implies `DigitSums.PNT2`
  with no further hypothesis;
* `PNT2_of_Davenport`: the project's `PublishedInputs.PNTAPDavenportC c` (which asks for no
  exceptional zero for *every* character) implies `DigitSums.PNT2`, given Davenport Ch. 14's
  zero-free region for complex characters (`ZeroFreeComplexDavenport`), taken as a hypothesis.
-/

namespace DigitSums
namespace NoExcZero2

open Filter Topology DirichletCharacter

/-- Near `s = 1`, no `L`-function of a fixed modulus `N` vanishes on the real segment `(1-δ, 1)`. -/
theorem exists_delta_LFunction_ne_zero (N : ℕ) [NeZero N] :
    ∃ δ : ℝ, 0 < δ ∧ ∀ χ : DirichletCharacter ℂ N, ∀ β : ℝ, 1 - δ < β → β < 1 →
      LFunction χ (β : ℂ) ≠ 0 := by
  classical
  let g : DirichletCharacter ℂ N → ℂ → ℂ := fun χ =>
    if χ = 1 then LFunctionTrivChar₁ N else LFunction χ
  have hg : ∀ χ, ∀ᶠ s in 𝓝 (1 : ℂ), g χ s ≠ 0 := by
    intro χ
    by_cases hχ : χ = 1
    · have hc : ContinuousAt (LFunctionTrivChar₁ N) 1 :=
        (differentiable_LFunctionTrivChar₁ N).continuous.continuousAt
      have := hc.eventually_ne (LFunctionTrivChar₁_apply_one_ne_zero N)
      simpa [g, hχ] using this
    · have hc : ContinuousAt (LFunction χ) 1 :=
        (differentiableAt_LFunction χ 1 (Or.inr hχ)).continuousAt
      have := hc.eventually_ne (LFunction_apply_one_ne_zero hχ)
      simpa [g, hχ] using this
  have hall : ∀ᶠ s in 𝓝 (1 : ℂ), ∀ χ, g χ s ≠ 0 := Filter.eventually_all.2 hg
  have hR : ∀ᶠ β : ℝ in 𝓝 (1 : ℝ), ∀ χ, g χ (↑β : ℂ) ≠ 0 := by
    have hcont : Tendsto (fun β : ℝ => (β : ℂ)) (𝓝 1) (𝓝 (1 : ℂ)) := by
      simpa using (Complex.continuous_ofReal.tendsto (1 : ℝ))
    exact hcont.eventually hall
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hR
  refine ⟨ε, hε, fun χ β h1 h2 => ?_⟩
  have hd : dist β 1 < ε := by
    rw [Real.dist_eq, abs_of_neg (by linarith)]; linarith
  have := hball hd χ
  by_cases hχ : χ = 1
  · subst hχ
    have hne : (β : ℂ) ≠ 1 := by
      intro h; exact absurd (Complex.ofReal_injective (h.trans Complex.ofReal_one.symm)) (by linarith [h2] : β ≠ 1)
    simp only [g, ite_true] at this
    rw [LFunctionTrivChar₁, Function.update_of_ne hne] at this
    intro h0; apply this; rw [LFunctionTrivChar] at *; rw [h0, mul_zero]
  · simpa [g, hχ] using this

/-- Every `a ≡ 1 (mod 8)` is a square modulo `2^(j+3)` (Hensel's lemma at `2`). -/
theorem exists_sq_mod_two_pow (a : ℤ) (ha : a % 8 = 1) :
    ∀ j : ℕ, ∃ x : ℤ, x % 2 = 1 ∧ (2 : ℤ) ^ (j + 3) ∣ x ^ 2 - a := by
  intro j
  induction j with
  | zero =>
    refine ⟨1, by norm_num, ?_⟩
    have : (8 : ℤ) ∣ a - 1 := Int.ModEq.dvd (by simpa [Int.ModEq] using ha.symm)
    obtain ⟨m, hm⟩ := this
    exact ⟨-m, by norm_num; linarith⟩
  | succ j ih =>
    obtain ⟨x, hx, m, hm⟩ := ih
    obtain ⟨y, rfl⟩ : ∃ y, x = 2 * y + 1 := ⟨x / 2, by omega⟩
    rcases Int.emod_two_eq_zero_or_one m with hm2 | hm2
    · obtain ⟨n, rfl⟩ : ∃ n, m = 2 * n := ⟨m / 2, by omega⟩
      refine ⟨2 * y + 1, hx, n, ?_⟩
      rw [hm]; ring
    · obtain ⟨n, rfl⟩ : ∃ n, m = 2 * n + 1 := ⟨m / 2, by omega⟩
      refine ⟨2 * y + 1 + 2 ^ (j + 2), by
        rw [show (2 : ℤ) ^ (j + 2) = 2 * (2 * 2 ^ j) by ring]; generalize (2 : ℤ) ^ j = t; omega, n + y + 1 + 2 ^ j, ?_⟩
      have : (2 * y + 1 + 2 ^ (j + 2)) ^ 2 - a
          = ((2 * y + 1) ^ 2 - a) + 2 ^ (j + 3) * (2 * y + 1) + 2 ^ (2 * j + 4) := by ring
      rw [this, hm]; ring

/-- `8 ∣ 2^k` for `k ≥ 3`. -/
theorem eight_dvd_two_pow {k : ℕ} (hk : 3 ≤ k) : 8 ∣ 2 ^ k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
  exact ⟨2 ^ j, by ring⟩

/-- A real (quadratic) Dirichlet character modulo `2^k`, `k ≥ 3`, factors through modulus `8`.
Paper: D5 §`sec:fr-inputs`, item PNT ("every real character modulo `2^k` is induced by" a character
of conductor `1`, `4` or `8`); fully covered. -/
theorem factorsThrough_eight {k : ℕ} (hk : 3 ≤ k) (χ : DirichletCharacter ℂ (2 ^ k))
    (hχ : χ ^ 2 = 1) : χ.FactorsThrough 8 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
  rw [factorsThrough_iff_ker_unitsMap (eight_dvd_two_pow hk)]
  intro u hu
  rw [MonoidHom.mem_ker] at hu ⊢
  set v : ZMod (2 ^ (j + 3)) := (u : ZMod (2 ^ (j + 3))) with hv
  have h8 : ((v.val : ℕ) : ZMod 8) = 1 := by
    have := congrArg (fun w : (ZMod 8)ˣ => (w : ZMod 8)) hu
    simp only [ZMod.unitsMap_val, Units.val_one] at this
    rwa [ZMod.cast_eq_val] at this
  have ha : ((v.val : ℕ) : ℤ) % 8 = 1 := by
    have : ((v.val : ℕ) : ZMod 8) = ((1 : ℕ) : ZMod 8) := by simpa using h8
    rw [ZMod.natCast_eq_natCast_iff'] at this
    omega
  obtain ⟨x, -, hx⟩ := exists_sq_mod_two_pow _ ha j
  have hxv : ((x : ZMod (2 ^ (j + 3)))) ^ 2 = v := by
    have h0 : (((x ^ 2 - ((v.val : ℕ) : ℤ)) : ℤ) : ZMod (2 ^ (j + 3))) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; exact_mod_cast hx
    push_cast at h0
    rw [ZMod.natCast_zmod_val] at h0
    exact sub_eq_zero.1 h0
  have hxu : IsUnit (x : ZMod (2 ^ (j + 3))) := by
    have : IsUnit ((x : ZMod (2 ^ (j + 3))) ^ 2) := by rw [hxv, hv]; exact u.isUnit
    exact (isUnit_pow_iff (by norm_num)).1 this
  apply Units.ext
  rw [MulChar.coe_toUnitHom, Units.val_one, ← hv, ← hxv, map_pow]
  have := congrArg (fun ψ : DirichletCharacter ℂ (2 ^ (j + 3)) => ψ (x : ZMod (2 ^ (j + 3)))) hχ
  simp only [MulChar.one_apply hxu] at this
  rw [← this, MulChar.pow_apply' χ (by norm_num)]

/-- Lifting a character modulo `8` to modulus `2^k` does not change its `L`-function (the extra
Euler factor at `2` is `1 - ψ(2) 2^{-s} = 1`). -/
theorem LFunction_changeLevel_eight {k : ℕ} (hk : 3 ≤ k) (ψ : DirichletCharacter ℂ 8) {s : ℂ}
    (hs : s ≠ 1) : LFunction (changeLevel (eight_dvd_two_pow hk) ψ) s = LFunction ψ s := by
  rw [LFunction_changeLevel _ ψ (Or.inr hs), Nat.primeFactors_prime_pow (by omega) Nat.prime_two,
    Finset.prod_singleton]
  have h2 : ψ ((2 : ℕ) : ZMod 8) = 0 := by
    apply MulChar.map_nonunit
    rw [ZMod.isUnit_iff_coprime]; decide
  rw [h2]; simp

/-- **No real zero near `1` for real characters modulo `2^k`, uniformly in `k`.**
Paper: D5 §`sec:fr-inputs`, item PNT ("For `q = 2^k` there is none"); covers the part of the
paper's claim used (zeros near `1`), not the stronger "no real zero in `(0,1)`". There is
`c₀ > 0` such that for every `c ≤ c₀`, every `k ≥ 1`, every real character `χ` modulo `2^k`
(`χ^2 = 1`) and every real `β` with `1 - c / log 2^k < β < 1`, `L(β, χ) ≠ 0`. (The constant `c₀` is
not explicit: it comes from the continuity at `s = 1` of the `L`-functions of the characters
modulo `2`, `4`, `8`.) -/
theorem noRealZero_realChar_pow2 :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c : ℝ, c ≤ c₀ → ∀ k : ℕ, 1 ≤ k → ∀ χ : DirichletCharacter ℂ (2 ^ k),
      χ ^ 2 = 1 → ∀ β : ℝ, 1 - c / Real.log ((2 ^ k : ℕ) : ℝ) < β → β < 1 →
        LFunction χ (β : ℂ) ≠ 0 := by
  obtain ⟨δ2, hδ2, h2⟩ := exists_delta_LFunction_ne_zero 2
  obtain ⟨δ4, hδ4, h4⟩ := exists_delta_LFunction_ne_zero 4
  obtain ⟨δ8, hδ8, h8⟩ := exists_delta_LFunction_ne_zero 8
  set δ := min δ2 (min δ4 δ8) with hδ
  have hδpos : 0 < δ := lt_min hδ2 (lt_min hδ4 hδ8)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨δ * Real.log 2, mul_pos hδpos hlog2, fun c hc k hk χ hχ β hβ1 hβ2 => ?_⟩
  -- `1 - δ < β`
  have hL : Real.log ((2 ^ k : ℕ) : ℝ) = k * Real.log 2 := by
    push_cast; rw [Real.log_pow]
  have hLge : Real.log 2 ≤ Real.log ((2 ^ k : ℕ) : ℝ) := by
    rw [hL]; nlinarith [(by exact_mod_cast hk : (1 : ℝ) ≤ k)]
  have hLpos : 0 < Real.log ((2 ^ k : ℕ) : ℝ) := lt_of_lt_of_le hlog2 hLge
  have hcδ : c / Real.log ((2 ^ k : ℕ) : ℝ) ≤ δ := by
    calc c / Real.log ((2 ^ k : ℕ) : ℝ) ≤ δ * Real.log 2 / Real.log ((2 ^ k : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right hc hLpos.le
      _ ≤ δ * Real.log 2 / Real.log 2 :=
          div_le_div_of_nonneg_left (mul_pos hδpos hlog2).le hlog2 hLge
      _ = δ := by field_simp
  have hβ : 1 - δ < β := by linarith
  have hβne : (β : ℂ) ≠ 1 := by
    intro h; have := Complex.ofReal_injective (h.trans Complex.ofReal_one.symm); linarith
  rcases (show k = 1 ∨ k = 2 ∨ 3 ≤ k by omega) with rfl | rfl | hk3
  · exact h2 χ β (by linarith [min_le_left δ2 (min δ4 δ8)]) hβ2
  · exact h4 χ β (by linarith [min_le_left δ4 δ8, min_le_right δ2 (min δ4 δ8)]) hβ2
  · obtain ⟨hd, ψ, hψ⟩ := factorsThrough_eight hk3 χ hχ
    have hψ' : χ = changeLevel (eight_dvd_two_pow hk3) ψ := hψ
    rw [hψ', LFunction_changeLevel_eight hk3 ψ hβne]
    exact h8 ψ β (by linarith [min_le_right δ4 δ8, min_le_right δ2 (min δ4 δ8)]) hβ2

/-! ## Davenport's theorem with the exceptional zero in the classical sense (real characters) -/

open PublishedInputs in
/-- "The modulus `q` has no exceptional zero for `c`", in the classical sense of Davenport Ch. 14:
no **real** Dirichlet character `χ` modulo `q` (`χ^2 = 1`) has `L(β, χ) = 0` at a real point
`1 - c / log q < β < 1`. This is weaker than `PublishedInputs.NoExcZero c q`, which asks the same of
every character. -/
def NoExcZeroReal (c : ℝ) (q : ℕ) [NeZero q] : Prop :=
  ∀ χ : DirichletCharacter ℂ q, χ ^ 2 = 1 → ∀ β : ℝ, 1 - c / Real.log q < β → β < 1 →
    LFunction χ (β : ℂ) ≠ 0

theorem NoExcZeroReal_of_NoExcZero {c : ℝ} {q : ℕ} [NeZero q]
    (h : PublishedInputs.NoExcZero c q) : NoExcZeroReal c q :=
  fun χ _ β h1 h2 => h χ β h1 h2

open PublishedInputs in
/-- **Davenport, *Multiplicative Number Theory*, Ch. 20, with the exceptional zero read as in
Ch. 14** (a real zero of the `L`-function of a real character): `PublishedInputs.PNTAPDavenportC c`
with `NoExcZero c q` replaced by the classical `NoExcZeroReal c q`. In Davenport the exceptional
zero is by definition a zero of `L(s, χ₁)` for a real `χ₁` (zeros of complex characters near `1`
are excluded by the theorem of Ch. 14 that the derivation of Ch. 20 already uses), so this is the
literal reading of the source; it is a stronger hypothesis than `PNTAPDavenportC c`
(`PNTAPDavenportC_of_real`). Display number not re-checked. -/
def PNTAPDavenportRealC (c : ℝ) : Prop :=
  ∀ C₀ : ℝ, 0 < C₀ → ∃ c' K : ℝ, 0 < c' ∧
    ∀ x : ℝ, 2 ≤ x → ∀ q : ℕ, ∀ _ : NeZero q, (q : ℝ) ≤ Real.exp (C₀ * Real.sqrt (Real.log x)) →
      NoExcZeroReal c q → ∀ a : ℕ, Nat.Coprime a q →
        |psiQA x q a - x / (Nat.totient q : ℝ)| ≤ K * x * Real.exp (-(c' * Real.sqrt (Real.log x)))

theorem PNTAPDavenportC_of_real {c : ℝ} (h : PNTAPDavenportRealC c) :
    PublishedInputs.PNTAPDavenportC c := by
  intro C₀ hC₀
  obtain ⟨c', K, hc', hb⟩ := h C₀ hC₀
  exact ⟨c', K, hc', fun x hx q hq hqx hne a ha => hb x hx q hq hqx (NoExcZeroReal_of_NoExcZero hne) a ha⟩

/-- The source statement in the form "for every sufficiently small zero-free-region constant":
`PNTAPDavenportRealC c` for all `0 < c ≤ c₁`, for some `c₁ > 0`. Davenport proves the formula of
Ch. 20 for an absolute `c_D`; for `0 < c ≤ c_D` it follows from the `c_D` formula, since a real zero
`β` with `1 - c_D/log q < β ≤ 1 - c/log q` contributes `x^β/(φ(q)β) ≤ x exp(-(c/C₀) √(log x))` when
`log q ≤ C₀ √(log x)`, which is absorbed in the error term. (That absorption step is not formalized
here; it is part of the reading of the source.) -/
def PNTAPDavenportRealSmall : Prop :=
  ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ c : ℝ, 0 < c → c ≤ c₁ → PNTAPDavenportRealC c

/-- **`NoExcZeroReal c (2^k)` for all `k ≥ 1` and all `c ≤ c₀`** (the real-character part of the
paper's claim `NoExcZeroPow2`), Lean-checked with no hypothesis. -/
theorem noExcZeroReal_pow2 :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c : ℝ, c ≤ c₀ → ∀ k : ℕ, 1 ≤ k → NoExcZeroReal c (2 ^ k) := by
  obtain ⟨c₀, hc₀, h⟩ := noRealZero_realChar_pow2
  exact ⟨c₀, hc₀, fun c hc k hk χ hχ β h1 h2 => h c hc k hk χ hχ β (by exact_mod_cast h1) h2⟩

open PublishedInputs in
/-- The derivation of `DigitSums.PNT2` (as in `PublishedInputs.PNT2_of_PNTAP`), from
`PNTAPDavenportRealC c` for a `c` at which every `2^k` has no exceptional zero (classical sense). -/
theorem PNT2_of_PNTAPReal {c : ℝ} (h : PNTAPDavenportRealC c)
    (h2 : ∀ k : ℕ, 1 ≤ k → NoExcZeroReal c (2 ^ k)) : DigitSums.PNT2 := by
  obtain ⟨c', K, hc', hb⟩ := h 1 one_pos
  refine ⟨1, c', max K 0, one_pos, hc', le_max_right _ _, ?_⟩
  intro x hx k hk hk2 a ha
  have hx' : (2 : ℝ) ≤ x := by exact_mod_cast hx
  have hq : ((2 ^ k : ℕ) : ℝ) ≤ Real.exp (1 * Real.sqrt (Real.log x)) := by
    push_cast; exact hk2
  have hco : Nat.Coprime a (2 ^ k) :=
    Nat.Coprime.pow_right k (Nat.coprime_two_right.2 (Nat.odd_iff.2 ha))
  have := hb x hx' (2 ^ k) inferInstance hq (h2 k hk) a hco
  have ht : (Nat.totient (2 ^ k) : ℝ) = (2 : ℝ) ^ (k - 1) := by
    rw [Nat.totient_prime_pow Nat.prime_two (by omega)]
    push_cast; ring
  rw [ht] at this
  have hpsi : psiQA (x : ℝ) (2 ^ k) a = psiAP x (2 ^ k) a := by
    rw [psiQA, Nat.floor_natCast]; rfl
  rw [hpsi] at this
  refine this.trans ?_
  have : 0 ≤ (x : ℝ) * Real.exp (-(c' * Real.sqrt (Real.log x))) := by positivity
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) this

/-- **Theorem R's hypothesis PNT2 from Davenport alone (classical reading).** There is `c₀ > 0`
such that for every `c ≤ c₀`, `PNTAPDavenportRealC c` implies `DigitSums.PNT2`. No other
hypothesis: the absence of exceptional zeros for the moduli `2^k` is proved
(`noExcZeroReal_pow2`). -/
theorem PNT2_of_DavenportReal :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c : ℝ, c ≤ c₀ → PNTAPDavenportRealC c → DigitSums.PNT2 := by
  obtain ⟨c₀, hc₀, h⟩ := noExcZeroReal_pow2
  exact ⟨c₀, hc₀, fun c hc hD => PNT2_of_PNTAPReal hD (h c hc)⟩

/-- **Headline: PNT2 from the source statement alone.** `PNTAPDavenportRealSmall` (Davenport
Ch. 20 for all sufficiently small zero-free-region constants, exceptional zero in the classical
sense) implies Paper III's `DigitSums.PNT2`. -/
theorem PNT2_of_DavenportRealSmall (h : PNTAPDavenportRealSmall) : DigitSums.PNT2 := by
  obtain ⟨c₁, hc₁, hD⟩ := h
  obtain ⟨c₀, hc₀, h0⟩ := noExcZeroReal_pow2
  have hm : 0 < min c₀ c₁ := lt_min hc₀ hc₁
  exact PNT2_of_PNTAPReal (hD _ hm (min_le_right _ _)) (h0 _ (min_le_left _ _))

/-! ## The project's form `PNTAPDavenportC` (every character): the complex characters -/

/-- **Zero-free region for complex characters**: H. Davenport, *Multiplicative Number Theory*,
3rd ed., Chapter 14 (the theorem for complex `χ`): there is an absolute `c₁ > 0` such that, if `χ`
is a complex character modulo `q` (`χ^2 ≠ 1`), then `L(s, χ)` has no zero in the region
`σ ≥ 1 - c₁ / log(q(|t| + 2))`. Display number and the exact form of the logarithm (`q(|t|+2)`)
not re-checked; any form `log(A q (|t| + B))` changes only the constant. Only the case `t = 0` is
used below. -/
def ZeroFreeComplexDavenport (c₁ : ℝ) : Prop :=
  ∀ q : ℕ, ∀ _ : NeZero q, ∀ χ : DirichletCharacter ℂ q, χ ^ 2 ≠ 1 → ∀ s : ℂ,
    1 - c₁ / Real.log ((q : ℝ) * (|s.im| + 2)) ≤ s.re → LFunction χ s ≠ 0

/-- **The paper's claim `NoExcZeroPow2 c`, for all small `c`, from Davenport Ch. 14 (complex
characters).** The real characters are handled by `noRealZero_realChar_pow2` (no hypothesis); the
complex characters by the zero-free region `ZeroFreeComplexDavenport c₁` at `t = 0`, with
`c ≤ c₁/2`. -/
theorem NoExcZeroPow2_of_complex {c₁ : ℝ} (hc₁ : 0 < c₁) (hC : ZeroFreeComplexDavenport c₁) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c : ℝ, 0 < c → c ≤ c₀ → PublishedInputs.NoExcZeroPow2 c := by
  obtain ⟨cr, hcr, hreal⟩ := noRealZero_realChar_pow2
  refine ⟨min cr (c₁ / 2), lt_min hcr (by linarith), fun c hc hcle k hk χ β h1 h2 => ?_⟩
  by_cases hχ : χ ^ 2 = 1
  · exact hreal c (hcle.trans (min_le_left _ _)) k hk χ hχ β h1 h2
  · apply hC (2 ^ k) inferInstance χ hχ (β : ℂ)
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hL : Real.log ((2 ^ k : ℕ) : ℝ) = k * Real.log 2 := by
      push_cast; rw [Real.log_pow]
    have hL' : Real.log (((2 ^ k : ℕ) : ℝ) * (|(β : ℂ).im| + 2)) = (k + 1) * Real.log 2 := by
      rw [Complex.ofReal_im, abs_zero, zero_add]
      push_cast
      rw [← pow_succ, Real.log_pow]; push_cast; ring
    rw [hL] at h1
    rw [hL', Complex.ofReal_re]
    have hc2 : c ≤ c₁ / 2 := hcle.trans (min_le_right _ _)
    have key : c / (k * Real.log 2) ≤ c₁ / ((k + 1) * Real.log 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : c * (k + 1) ≤ c₁ * k := by nlinarith
      nlinarith
    linarith

/-- **Theorem R's hypothesis PNT2 from the project's `PNTAPDavenportC` plus Davenport Ch. 14.**
Given the zero-free region for complex characters with constant `c₁ > 0`, there is `c₀ > 0` such
that for every `0 < c ≤ c₀`, `PublishedInputs.PNTAPDavenportC c` implies `DigitSums.PNT2`. -/
theorem PNT2_of_Davenport {c₁ : ℝ} (hc₁ : 0 < c₁) (hC : ZeroFreeComplexDavenport c₁) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c : ℝ, 0 < c → c ≤ c₀ →
      PublishedInputs.PNTAPDavenportC c → DigitSums.PNT2 := by
  obtain ⟨c₀, hc₀, h⟩ := NoExcZeroPow2_of_complex hc₁ hC
  exact ⟨c₀, hc₀, fun c hc hcle hD => PublishedInputs.PNT2_of_PNTAP hD (h c hc hcle)⟩

end NoExcZero2
end DigitSums

#print axioms DigitSums.NoExcZero2.exists_delta_LFunction_ne_zero
#print axioms DigitSums.NoExcZero2.exists_sq_mod_two_pow
#print axioms DigitSums.NoExcZero2.factorsThrough_eight
#print axioms DigitSums.NoExcZero2.LFunction_changeLevel_eight
#print axioms DigitSums.NoExcZero2.noRealZero_realChar_pow2
#print axioms DigitSums.NoExcZero2.noExcZeroReal_pow2
#print axioms DigitSums.NoExcZero2.PNTAPDavenportC_of_real
#print axioms DigitSums.NoExcZero2.PNT2_of_PNTAPReal
#print axioms DigitSums.NoExcZero2.PNT2_of_DavenportReal
#print axioms DigitSums.NoExcZero2.PNT2_of_DavenportRealSmall
#print axioms DigitSums.NoExcZero2.NoExcZeroPow2_of_complex
#print axioms DigitSums.NoExcZero2.PNT2_of_Davenport
