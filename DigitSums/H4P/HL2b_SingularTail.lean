import DigitSums.H4P.HL2b_SingularMoments

/-!
# HL2b_SingularTail — blueprint node T2 (`𝔖_{d,W} → 𝔖_d` in `L²(h ≤ H)` as `w → ∞`)

Paper: `notes/duet/inputs-h4-paper/H4-reframed-v3-r10362.tex` (v3), Section 3, lines 265–275:
the truncated singular series
`𝔖_{d,W}(h) = (∏_{p≤w} (1-ν_p(h)/p)/(1-1/p)^{d+1}) (∏_{p>w} (1-ν_{1,p}(h)/p)/(1-1/p)^2)`,
`ν_{1,p}(h) = |{0,h} mod p|`, and the claim (line 275)
"`‖𝔖_{d,W} - 𝔖_d‖_{L²(h≤H)} → 0` as `w → ∞`".

Lean form (READING CHOICES).
* `𝔖_d` is `H4P.SpecHL.Sd` (unconditional `tprod` over the primes, reading R0).
* `𝔖_{d,W}` is `SdW d w h`, the single unconditional `tprod` over the primes of the factor
  `facW` (the `d`-pattern factor for `p ≤ w`, the pair factor for `p > w`). It equals the
  paper's product of two products whenever both converge, which is the case for `h ≥ 2`
  (`multipliable_facW`).
* "→ 0 as `w → ∞`" is read **uniformly in `H`**: for every `ε > 0` there is `w₀` such that for
  all `w ≥ w₀` and **all** `H ≥ 1`, `H⁻¹ ∑_{1≤h≤H} |𝔖_{d,W}(h) - 𝔖_d(h)|² ≤ ε`. This is the form
  the telescoping argument (line 275, `lim_w limsup_X` with `H = H(X)`) uses, and it implies it.
* `d ≥ 1` (the paper has `d ≥ 2`).

PROVED (complete proofs, no axioms beyond the standard three):
* `fac_sub_one_le` : local factors are `1 + O(1/p)`, and `1 + O(1/p²)` when `ν = k + 1`.
* `multipliable_fac`, `multipliable_facW` : both products converge (`h ≥ 2`).
* `SdW_sub_Sd_le` : pointwise, `|𝔖_{d,W}(h) - 𝔖_d(h)| ≤ M(h) · 2δ e^δ` with
  `M(h) = ∏_{p ∣ D_d(h)} (1-1/p)^{-d}` and `δ = 3(d+1) ∑_{p∣D_d(h), p>w} 1/p + 4(d+1)²/(w+1)`.
* `SdW_one`, `Sd_one` : both vanish at `h = 1` (the factor at `p = 2`).
* `singular_tail_L2` : **the paper's claim** in the uniform reading above.
* `avg_bound` : the explicit rate, `≤ c_d((2(d²+1)+C₂)·∑_{k>w} k^{-3/2} + (d²+2)C₁/(w+1))`, with
  `C₁, C₂` the moment constants of `Mprod_moment_bound` (`HL2b_SingularMoments.lean`).
* `SdW_eq_split` : `SdW` equals the paper's two-product form `SdWsplit` (verbatim the definition
  `H4P.HL.SdW` of `HL_Telescope.lean`) for `h ≥ 1`, `w ≥ 2`.
* `singular_tail_hsing` : the claim in exactly the hypothesis form `hsing` of
  `H4P.HL.telescope_reduction` (with `SdWsplit` for `H4P.HL.SdW`; this file does not import
  `HL_Telescope.lean`, so the two constants are syntactically identical but distinct).

Method: local factors are `1 + O(1/p)` at `p ∣ D_d(h)` and `1 + O(1/p²)` otherwise, so
`|𝔖_{d,W} - 𝔖_d| ≤ M(h)·2δe^δ` by telescoping; `e^{∑_{p∣n,p>w} 1/p} ≤ ∏_{p∣n}(1-1/p)^{-1}`
absorbs the exponential into the majorant; primes `> max(w,H)` dividing `D_d(h)` number at most
`d²+1`; primes `w < p ≤ H` are handled by `M ≤ √p + M²/√p` and the root count
`#{h ≤ H : p ∣ D_d(h)} ≤ (d²+1)(H/p+1)`, leaving `∑_{p>w} p^{-3/2} → 0`.
-/

open Finset Filter Real

namespace H4P.HL2b

open H4P.SpecHL

/-! ### Local factor estimates -/

theorem one_sub_pow_le (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (n : ℕ) :
    (1 - u) ^ n ≤ 1 - n * u + (n : ℝ) ^ 2 * u ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    have h1 : 0 ≤ 1 - u := by linarith
    calc (1 - u) ^ n * (1 - u) ≤ (1 - n * u + (n : ℝ) ^ 2 * u ^ 2) * (1 - u) :=
          mul_le_mul_of_nonneg_right ih h1
      _ ≤ 1 - ((n + 1 : ℕ) : ℝ) * u + ((n + 1 : ℕ) : ℝ) ^ 2 * u ^ 2 := by
          push_cast
          have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
          nlinarith [mul_nonneg (mul_nonneg hn hn) (pow_nonneg hu0 3), sq_nonneg u,
            mul_nonneg hn (sq_nonneg u)]

/-- Generic local factor `(1 - ν/p)/(1 - 1/p)^{k+1}` with `1 ≤ ν ≤ k+1`, `p ≥ 2(k+1)`:
`|f - 1| ≤ 3(k+1)/p`, and `|f - 1| ≤ 2(k+1)²/p²` when `ν = k + 1`. -/
theorem fac_sub_one_le (k p : ℕ) (ν : ℝ) (hν1 : 1 ≤ ν) (hν2 : ν ≤ k + 1)
    (hp : 2 * (k + 1) ≤ p) :
    |(1 - ν / p) / (1 - 1 / (p : ℝ)) ^ (k + 1) - 1| ≤ 3 * (k + 1) / p ∧
    (ν = k + 1 → |(1 - ν / p) / (1 - 1 / (p : ℝ)) ^ (k + 1) - 1| ≤ 2 * (k + 1) ^ 2 / (p : ℝ) ^ 2) := by
  have hpr : (2 * (k + 1) : ℝ) ≤ p := by exact_mod_cast hp
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hp0 : (0 : ℝ) < p := by linarith
  set u : ℝ := 1 / p with hu
  have hu0 : 0 ≤ u := by positivity
  have hku : (k + 1 : ℝ) * u ≤ 1 / 2 := by
    rw [hu, mul_one_div, div_le_iff₀ hp0]; linarith
  have hu1 : u ≤ 1 := by nlinarith
  set den := (1 - u) ^ (k + 1) with hden
  have hden_lo : 1 - (k + 1 : ℝ) * u ≤ den := by
    have h1 := one_add_mul_le_pow (a := -u) (by linarith) (k + 1)
    have h2 : (1 + -u) = 1 - u := by ring
    rw [h2] at h1; push_cast at h1; rw [hden]; nlinarith
  have hden_hi : den ≤ 1 - (k + 1 : ℝ) * u + (k + 1 : ℝ) ^ 2 * u ^ 2 := by
    have := one_sub_pow_le u hu0 hu1 (k + 1); push_cast at this; exact this
  have hden_pos : (1 / 2 : ℝ) ≤ den := by linarith
  have hdp : 0 < den := by linarith
  have hνu : ν / p = ν * u := by rw [hu]; ring
  rw [hνu]
  have hrw : (1 - ν * u) / den - 1 = ((1 - ν * u) - den) / den := by field_simp
  rw [hrw, abs_div, abs_of_pos hdp]
  have hnum_hi : (1 - ν * u) - den ≤ (k + 1 - ν) * u := by linarith
  have hnum_lo : -((k + 1 : ℝ) ^ 2 * u ^ 2) ≤ (1 - ν * u) - den := by
    nlinarith
  have hkν : 0 ≤ (k + 1 - ν) * u := mul_nonneg (by linarith) hu0
  have habs : |(1 - ν * u) - den| ≤ (k + 1 - ν) * u + (k + 1 : ℝ) ^ 2 * u ^ 2 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg ((k + 1 : ℝ) * u)]
  have hdiv : |(1 - ν * u) - den| / den ≤ 2 * ((k + 1 - ν) * u + (k + 1 : ℝ) ^ 2 * u ^ 2) := by
    rw [div_le_iff₀ hdp]
    have : 0 ≤ (k + 1 - ν) * u + (k + 1 : ℝ) ^ 2 * u ^ 2 := by positivity
    nlinarith
  constructor
  · calc _ ≤ 2 * ((k + 1 - ν) * u + (k + 1 : ℝ) ^ 2 * u ^ 2) := hdiv
      _ ≤ 3 * (k + 1) * u := by
          have : (k + 1 : ℝ) ^ 2 * u ^ 2 ≤ (k + 1) * u * (1 / 2) := by
            have : (k + 1 : ℝ) ^ 2 * u ^ 2 = ((k + 1) * u) * ((k + 1) * u) := by ring
            rw [this]
            exact mul_le_mul_of_nonneg_left hku (by positivity)
          nlinarith
      _ = 3 * (k + 1) / p := by rw [hu]; ring
  · intro hν
    calc _ ≤ 2 * ((k + 1 - ν) * u + (k + 1 : ℝ) ^ 2 * u ^ 2) := hdiv
      _ = 2 * (k + 1) ^ 2 / (p : ℝ) ^ 2 := by rw [hν, hu]; field_simp; ring

/-! ### The truncated singular series -/

/-- The factor of `𝔖_{d,W}(h)` at `p`: the `d`-pattern factor for `p ≤ w`, the pair factor
(`ν_{1,p}(h) = ν_p` for `d = 1`) for `p > w`. -/
noncomputable def facW (d w h p : ℕ) : ℝ := if p ≤ w then fac d h p else fac 1 h p

/-- `𝔖_{d,W}(h)`, `W = ∏_{p≤w} p` (v3 line 267). -/
noncomputable def SdW (d w h : ℕ) : ℝ := ∏' p : Nat.Primes, facW d w h p

/-- `∑_{p ∣ n, p > w} 1/p`. -/
noncomputable def Swt (w n : ℕ) : ℝ := ∑ p ∈ n.primeFactors.filter (fun p => w < p), (1 : ℝ) / p

/-- The local error weight at `p > w`. -/
noncomputable def eta (d h p : ℕ) : ℝ :=
  if (p : ℤ) ∣ Dpoly d h then 3 * (d + 1) / p else 2 * (d + 1) ^ 2 / (p : ℝ) ^ 2

theorem Dpoly_one (h : ℕ) : Dpoly 1 h = h := by simp [Dpoly]

theorem dvd_Dpoly_of_dvd (d h p : ℕ) (hd : (p : ℤ) ∣ h) : (p : ℤ) ∣ Dpoly d h :=
  Dvd.dvd.mul_right hd _

theorem fac_bounds (d h p : ℕ) (hd : 1 ≤ d) (hp : p.Prime) (hpd : 2 * (d + 1) ≤ p) :
    |fac d h p - 1| ≤ eta d h p ∧ |fac 1 h p - 1| ≤ eta d h p := by
  have hν1 : (1 : ℝ) ≤ nu d h p := by exact_mod_cast one_le_nu d h p
  have hν2 : (nu d h p : ℝ) ≤ d + 1 := by exact_mod_cast nu_le_succ d h p
  have hν1' : (1 : ℝ) ≤ nu 1 h p := by exact_mod_cast one_le_nu 1 h p
  have hν2' : (nu 1 h p : ℝ) ≤ 1 + 1 := by exact_mod_cast nu_le_succ 1 h p
  have hA := fac_sub_one_le d p (nu d h p) hν1 hν2 hpd
  have hB := fac_sub_one_le 1 p (nu 1 h p) hν1' (by exact_mod_cast hν2') (by omega)
  have hpr : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hdr : (1 : ℝ) ≤ d := by exact_mod_cast hd
  unfold eta fac
  push_cast at hB
  split_ifs with hD
  · refine ⟨hA.1, hB.1.trans ?_⟩
    apply div_le_div_of_nonneg_right _ hpr.le; linarith
  · have hnu : nu d h p = d + 1 := nu_eq_of_not_dvd d h p hp hD
    have hnu1 : nu 1 h p = 1 + 1 := by
      apply nu_eq_of_not_dvd 1 h p hp
      rw [Dpoly_one]; exact fun h' => hD (dvd_Dpoly_of_dvd d h p h')
    refine ⟨hA.2 (by exact_mod_cast hnu), (hB.2 (by exact_mod_cast hnu1)).trans ?_⟩
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith

theorem eta_nonneg (d h p : ℕ) : 0 ≤ eta d h p := by
  unfold eta; split_ifs <;> positivity

/-! ### Telescoping a difference of products -/

theorem prod_sub_prod_le {ι : Type*} (S : Finset ι) (x y η : ι → ℝ) (hη : ∀ i ∈ S, 0 ≤ η i)
    (hx : ∀ i ∈ S, |x i| ≤ 1 + η i) (hy : ∀ i ∈ S, |y i| ≤ 1 + η i)
    (hxy : ∀ i ∈ S, |x i - y i| ≤ 2 * η i) :
    |∏ i ∈ S, x i - ∏ i ∈ S, y i| ≤ 2 * (∑ i ∈ S, η i) * ∏ i ∈ S, (1 + η i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    have hη' : ∀ i ∈ S, 0 ≤ η i := fun i hi => hη i (mem_insert_of_mem hi)
    have ih' := ih hη' (fun i hi => hx i (mem_insert_of_mem hi))
      (fun i hi => hy i (mem_insert_of_mem hi)) (fun i hi => hxy i (mem_insert_of_mem hi))
    rw [prod_insert ha, prod_insert ha, sum_insert ha, prod_insert ha]
    have hηa := hη a (mem_insert_self a S)
    have hxa := hx a (mem_insert_self a S)
    have hxya := hxy a (mem_insert_self a S)
    have hP : 0 ≤ ∏ i ∈ S, (1 + η i) := prod_nonneg fun i hi => by linarith [hη' i hi]
    have hP1 : 1 ≤ ∏ i ∈ S, (1 + η i) := one_le_prod₀ fun i hi => by linarith [hη' i hi]
    have hyS : |∏ i ∈ S, y i| ≤ ∏ i ∈ S, (1 + η i) := by
      rw [abs_prod]
      exact prod_le_prod₀ (fun i _ => abs_nonneg _) fun i hi => hy i (mem_insert_of_mem hi)
    have hsS : 0 ≤ ∑ i ∈ S, η i := sum_nonneg hη'
    calc |x a * ∏ i ∈ S, x i - y a * ∏ i ∈ S, y i|
        = |x a * (∏ i ∈ S, x i - ∏ i ∈ S, y i) + (x a - y a) * ∏ i ∈ S, y i| := by ring_nf
      _ ≤ |x a| * |∏ i ∈ S, x i - ∏ i ∈ S, y i| + |x a - y a| * |∏ i ∈ S, y i| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ (1 + η a) * (2 * (∑ i ∈ S, η i) * ∏ i ∈ S, (1 + η i)) +
            (2 * η a) * ∏ i ∈ S, (1 + η i) := by
          gcongr
      _ ≤ 2 * (η a + ∑ i ∈ S, η i) * ((1 + η a) * ∏ i ∈ S, (1 + η i)) := by
          nlinarith [mul_nonneg hηa hP, mul_nonneg (mul_nonneg hηa hηa) hP]

/-! ### Convergence of the products -/

/-- A product over the primes of factors that are `1 + O(p⁻²)` outside a finite set converges. -/
theorem summable_of_sq (F : ℕ → ℝ) (E : Finset ℕ) (C : ℝ)
    (hF : ∀ p : ℕ, p.Prime → p ∉ E → |F p - 1| ≤ C / (p : ℝ) ^ 2) :
    Summable (fun p : Nat.Primes => F p - 1) := by
  have hs : Summable (fun p : Nat.Primes => C * (p : ℝ) ^ (-2 : ℝ)) :=
    (Nat.Primes.summable_rpow.mpr (by norm_num)).mul_left C
  refine hs.of_norm_bounded_eventually ?_
  rw [Filter.eventually_cofinite]
  refine ((E : Set ℕ).toFinite.preimage Nat.Primes.coe_nat_injective.injOn).subset ?_
  intro p hp
  have hp' : ¬ ‖F p - 1‖ ≤ C * (p : ℝ) ^ (-2 : ℝ) := hp
  show (p : ℕ) ∈ (E : Set ℕ)
  by_contra hpE
  apply hp'
  rw [Real.norm_eq_abs]
  have : (p : ℝ) ^ (-2 : ℝ) = 1 / (p : ℝ) ^ 2 := by
    rw [Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_two, one_div]
  rw [this, mul_one_div]
  exact hF p p.2 hpE

/-- A product over the primes of factors that are `1 + O(p⁻²)` outside a finite set converges. -/
theorem multipliable_of_sq (F : ℕ → ℝ) (E : Finset ℕ) (C : ℝ)
    (hF : ∀ p : ℕ, p.Prime → p ∉ E → |F p - 1| ≤ C / (p : ℝ) ^ 2) :
    Multipliable (fun p : Nat.Primes => F p) := by
  have := Real.multipliable_one_add_of_summable (summable_of_sq F E C hF)
  simpa using this

/-- The same over any subset of the primes. -/
theorem multipliable_subtype_of_summable (F : ℕ → ℝ)
    (hs : Summable (fun p : Nat.Primes => F p - 1)) (s : Set Nat.Primes) :
    Multipliable (fun p : s => F (p : Nat.Primes)) := by
  have := Real.multipliable_one_add_of_summable (hs.subtype (· ∈ s))
  simpa using this

theorem multipliable_fac (d h : ℕ) (hd : 1 ≤ d) (hh : 2 ≤ h) :
    Multipliable (fun p : Nat.Primes => fac d h p) := by
  refine multipliable_of_sq _ ((Dpoly d h).natAbs.primeFactors ∪ range (2 * (d + 1)))
    (2 * (d + 1) ^ 2) fun p hp hpE => ?_
  simp only [mem_union, mem_range, not_or, not_lt] at hpE
  have hb := (fac_bounds d h p hd hp hpE.2).1
  have hnd : ¬ (p : ℤ) ∣ Dpoly d h := by
    intro hdv; apply hpE.1
    rw [Nat.mem_primeFactors]
    exact ⟨hp, Int.natCast_dvd.mp hdv, Int.natAbs_ne_zero.mpr (Dpoly_ne_zero d h hh)⟩
  simpa [eta, hnd] using hb

theorem summable_facW (d w h : ℕ) (hd : 1 ≤ d) (hh : 2 ≤ h) :
    Summable (fun p : Nat.Primes => facW d w h p - 1) := by
  refine summable_of_sq _ ((Dpoly d h).natAbs.primeFactors ∪ range (2 * (d + 1) + w))
    (2 * (d + 1) ^ 2) fun p hp hpE => ?_
  simp only [mem_union, mem_range, not_or, not_lt] at hpE
  have hb := (fac_bounds d h p hd hp (by omega)).2
  have hnd : ¬ (p : ℤ) ∣ Dpoly d h := by
    intro hdv; apply hpE.1
    rw [Nat.mem_primeFactors]
    exact ⟨hp, Int.natCast_dvd.mp hdv, Int.natAbs_ne_zero.mpr (Dpoly_ne_zero d h hh)⟩
  have hw : ¬ p ≤ w := by omega
  simpa [facW, hw, eta, hnd] using hb

theorem multipliable_facW (d w h : ℕ) (hd : 1 ≤ d) (hh : 2 ≤ h) :
    Multipliable (fun p : Nat.Primes => facW d w h p) := by
  have := Real.multipliable_one_add_of_summable (summable_facW d w h hd hh)
  simpa using this

/-! ### `h = 1` -/

theorem nu_one_two (d : ℕ) (hd : 1 ≤ d) : nu d 1 2 = 2 := by
  apply le_antisymm (nu_le_p d 1 2 Nat.prime_two)
  unfold nu
  rw [Nat.succ_le_iff, Finset.one_lt_card]
  refine ⟨((shift 1 0 : ℕ) : ZMod 2), mem_image_of_mem _ (mem_range.mpr (by omega)),
    ((shift 1 1 : ℕ) : ZMod 2), mem_image_of_mem _ (mem_range.mpr (by omega)), ?_⟩
  simp [shift]

theorem fac_one_two (d : ℕ) (hd : 1 ≤ d) : fac d 1 2 = 0 := by
  simp [fac, nu_one_two d hd]

theorem Sd_one (d : ℕ) (hd : 1 ≤ d) : Sd d 1 = 0 := by
  rw [Sd_eq]
  exact tprod_of_exists_eq_zero ⟨⟨2, Nat.prime_two⟩, fac_one_two d hd⟩

theorem SdW_one (d w : ℕ) (hd : 1 ≤ d) (hw : 2 ≤ w) : SdW d w 1 = 0 := by
  unfold SdW
  exact tprod_of_exists_eq_zero ⟨⟨2, Nat.prime_two⟩, by
    show facW d w 1 2 = 0
    simp [facW, hw, fac_one_two d hd]⟩

/-! ### The pointwise bound -/

theorem fac_le_ite (d h p : ℕ) (hh : 2 ≤ h) (hp : p.Prime) :
    fac d h p ≤ if p ∈ (Dpoly d h).natAbs.primeFactors then cfac p ^ d else 1 := by
  split_ifs with hQ
  · exact fac_le_cfac d h p hp
  · apply fac_le_one d h p hp
    apply nu_eq_of_not_dvd d h p hp
    intro hdvd; apply hQ
    rw [Nat.mem_primeFactors]
    exact ⟨hp, Int.natCast_dvd.mp hdvd, Int.natAbs_ne_zero.mpr (Dpoly_ne_zero d h hh)⟩

theorem prod_fac_le_Mprod (d h : ℕ) (hh : 2 ≤ h) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    ∏ p ∈ S, fac d h p ≤ Mprod d d h := by
  classical
  calc ∏ p ∈ S, fac d h p
      ≤ ∏ p ∈ S, (if p ∈ (Dpoly d h).natAbs.primeFactors then cfac p ^ d else 1) :=
        prod_le_prod₀ (fun p hp => fac_nonneg d h p (hS p hp))
          fun p hp => fac_le_ite d h p hh (hS p hp)
    _ = ∏ p ∈ S ∩ (Dpoly d h).natAbs.primeFactors, cfac p ^ d := prod_ite_mem _ _ _
    _ ≤ Mprod d d h := by
        apply prod_le_prod_of_subset_of_one_le₀ inter_subset_right
        · intro p hp
          exact pow_nonneg (le_trans zero_le_one (one_le_cfac
            (Nat.prime_of_mem_primeFactors (mem_inter.mp hp).2).two_le)) _
        · intro p hp _
          exact one_le_pow₀ (one_le_cfac (Nat.prime_of_mem_primeFactors hp).two_le)

/-- The `δ` of the pointwise bound. -/
noncomputable def delta (d w h : ℕ) : ℝ :=
  3 * (d + 1) * Swt w (Dpoly d h).natAbs + 4 * (d + 1) ^ 2 / (w + 1)

theorem Swt_nonneg (w n : ℕ) : 0 ≤ Swt w n := sum_nonneg fun p _ => by positivity

theorem delta_nonneg (d w h : ℕ) : 0 ≤ delta d w h := by
  unfold delta; have := Swt_nonneg w (Dpoly d h).natAbs; positivity

theorem sum_eta_le (d w h : ℕ) (hh : 2 ≤ h) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (hSw : ∀ p ∈ S, w < p) : ∑ p ∈ S, eta d h p ≤ delta d w h := by
  classical
  set n := (Dpoly d h).natAbs
  have hn0 : n ≠ 0 := Int.natAbs_ne_zero.mpr (Dpoly_ne_zero d h hh)
  have h1 : ∀ p ∈ S, eta d h p ≤ (if (p : ℤ) ∣ Dpoly d h then 3 * (d + 1) / (p : ℝ) else 0)
      + 2 * (d + 1) ^ 2 / (p : ℝ) ^ 2 := by
    intro p _
    unfold eta; split_ifs
    · have : (0 : ℝ) ≤ 2 * (d + 1) ^ 2 / (p : ℝ) ^ 2 := by positivity
      linarith
    · linarith
  have hA : ∑ p ∈ S, (if (p : ℤ) ∣ Dpoly d h then 3 * (d + 1) / (p : ℝ) else 0)
      ≤ 3 * (d + 1) * Swt w n := by
    rw [← sum_filter, Swt, mul_sum]
    simp_rw [mul_one_div]
    apply sum_le_sum_of_subset_of_nonneg
    · intro p hp
      rw [mem_filter] at hp ⊢
      refine ⟨?_, hSw p hp.1⟩
      rw [Nat.mem_primeFactors]
      exact ⟨hS p hp.1, Int.natCast_dvd.mp hp.2, hn0⟩
    · intro p _ _; positivity
  have hB : ∑ p ∈ S, 2 * (d + 1) ^ 2 / (p : ℝ) ^ 2 ≤ 4 * ((d : ℝ) + 1) ^ 2 / ((w : ℝ) + 1) := by
    set N := S.sup id + 1
    calc ∑ p ∈ S, 2 * (d + 1) ^ 2 / (p : ℝ) ^ 2
        = 2 * (d + 1) ^ 2 * ∑ p ∈ S, ((p : ℝ) ^ 2)⁻¹ := by
          rw [mul_sum]; apply sum_congr rfl; intro p _; ring
      _ ≤ 2 * (d + 1) ^ 2 * ∑ i ∈ Ioo w N, ((i : ℝ) ^ 2)⁻¹ := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply sum_le_sum_of_subset_of_nonneg
          · intro p hp
            rw [mem_Ioo]
            exact ⟨hSw p hp, Nat.lt_succ_of_le (Finset.le_sup (f := id) hp)⟩
          · intro i _ _; positivity
      _ ≤ 2 * (d + 1) ^ 2 * (2 / (w + 1)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact sum_Ioo_inv_sq_le (α := ℝ) w N
      _ = 4 * (d + 1) ^ 2 / (w + 1) := by ring
  calc ∑ p ∈ S, eta d h p ≤ ∑ p ∈ S, ((if (p : ℤ) ∣ Dpoly d h then 3 * (d + 1) / (p : ℝ) else 0)
      + 2 * (d + 1) ^ 2 / (p : ℝ) ^ 2) := sum_le_sum h1
    _ ≤ delta d w h := by rw [sum_add_distrib, delta]; linarith

/-- Finite-product form of the pointwise bound. -/
theorem prod_facW_sub_le (d w h : ℕ) (hd : 1 ≤ d) (hh : 2 ≤ h) (hw : 2 * (d + 1) ≤ w)
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    |∏ p ∈ S, facW d w h p - ∏ p ∈ S, fac d h p|
      ≤ Mprod d d h * (2 * delta d w h * Real.exp (delta d w h)) := by
  classical
  set S1 := S.filter (fun p => p ≤ w)
  set S2 := S.filter (fun p => ¬ p ≤ w)
  have hS1 : ∀ p ∈ S1, p.Prime := fun p hp => hS p (mem_filter.mp hp).1
  have hS2 : ∀ p ∈ S2, p.Prime := fun p hp => hS p (mem_filter.mp hp).1
  have hS2w : ∀ p ∈ S2, w < p := fun p hp => by have := (mem_filter.mp hp).2; omega
  have hgS1 : ∏ p ∈ S1, facW d w h p = ∏ p ∈ S1, fac d h p :=
    prod_congr rfl fun p hp => by simp [facW, (mem_filter.mp hp).2]
  have hgS2 : ∏ p ∈ S2, facW d w h p = ∏ p ∈ S2, fac 1 h p :=
    prod_congr rfl fun p hp => by simp [facW, (mem_filter.mp hp).2]
  have hP0 : 0 ≤ ∏ p ∈ S1, fac d h p := prod_nonneg fun p hp => fac_nonneg d h p (hS1 p hp)
  have hP1 : ∏ p ∈ S1, fac d h p ≤ Mprod d d h := prod_fac_le_Mprod d h hh S1 hS1
  have hbd : ∀ p ∈ S2, |fac d h p - 1| ≤ eta d h p ∧ |fac 1 h p - 1| ≤ eta d h p :=
    fun p hp => fac_bounds d h p hd (hS2 p hp) (by have := hS2w p hp; omega)
  have hη0 : ∀ p ∈ S2, 0 ≤ eta d h p := fun p _ => eta_nonneg d h p
  have htel := prod_sub_prod_le S2 (fun p => fac 1 h p) (fun p => fac d h p) (eta d h) hη0
    (fun p hp => by
      have := (hbd p hp).2
      calc |fac 1 h p| = |(fac 1 h p - 1) + 1| := by ring_nf
        _ ≤ |fac 1 h p - 1| + |(1 : ℝ)| := abs_add_le _ _
        _ ≤ 1 + eta d h p := by rw [abs_one]; linarith)
    (fun p hp => by
      have := (hbd p hp).1
      calc |fac d h p| = |(fac d h p - 1) + 1| := by ring_nf
        _ ≤ |fac d h p - 1| + |(1 : ℝ)| := abs_add_le _ _
        _ ≤ 1 + eta d h p := by rw [abs_one]; linarith)
    (fun p hp => by
      have h1 := (hbd p hp).1
      have h2 := (hbd p hp).2
      calc |fac 1 h p - fac d h p| = |(fac 1 h p - 1) - (fac d h p - 1)| := by ring_nf
        _ ≤ |fac 1 h p - 1| + |fac d h p - 1| := abs_sub _ _
        _ ≤ 2 * eta d h p := by linarith)
  set σ := ∑ p ∈ S2, eta d h p
  have hσ0 : 0 ≤ σ := sum_nonneg hη0
  have hσ : σ ≤ delta d w h := sum_eta_le d w h hh S2 hS2 hS2w
  have hexp : ∏ p ∈ S2, (1 + eta d h p) ≤ Real.exp σ := by
    rw [Real.exp_sum]
    apply prod_le_prod₀ (fun p hp => by linarith [hη0 p hp])
    intro p _; have := Real.add_one_le_exp (eta d h p); linarith
  rw [← prod_filter_mul_prod_filter_not S (fun p => p ≤ w),
    ← prod_filter_mul_prod_filter_not S (fun p => p ≤ w)]
  change |(∏ p ∈ S1, facW d w h p) * (∏ p ∈ S2, facW d w h p)
      - (∏ p ∈ S1, fac d h p) * (∏ p ∈ S2, fac d h p)| ≤ _
  rw [hgS1, hgS2, ← mul_sub, abs_mul, abs_of_nonneg hP0]
  have hM0 : 0 ≤ Mprod d d h := le_trans zero_le_one (one_le_Mprod d d h)
  apply mul_le_mul hP1 _ (abs_nonneg _) hM0
  calc _ ≤ 2 * σ * ∏ p ∈ S2, (1 + eta d h p) := htel
    _ ≤ 2 * σ * Real.exp σ := mul_le_mul_of_nonneg_left hexp (by positivity)
    _ ≤ 2 * delta d w h * Real.exp (delta d w h) := by
        apply mul_le_mul (by linarith) (Real.exp_le_exp.mpr hσ) (by positivity)
          (by have := delta_nonneg d w h; positivity)

/-- **Pointwise bound.** For `h ≥ 2`, `w ≥ 2(d+1)`:
`|𝔖_{d,W}(h) - 𝔖_d(h)| ≤ M_d(h) · 2δ e^δ`. -/
theorem SdW_sub_Sd_le (d w h : ℕ) (hd : 1 ≤ d) (hh : 2 ≤ h) (hw : 2 * (d + 1) ≤ w) :
    |SdW d w h - Sd d h| ≤ Mprod d d h * (2 * delta d w h * Real.exp (delta d w h)) := by
  have hg : Tendsto (fun T : Finset Nat.Primes => ∏ p ∈ T, facW d w h p) atTop
      (nhds (SdW d w h)) := (multipliable_facW d w h hd hh).hasProd
  have hf : Tendsto (fun T : Finset Nat.Primes => ∏ p ∈ T, fac d h p) atTop
      (nhds (Sd d h)) := (multipliable_fac d h hd hh).hasProd
  have ht := (hg.sub hf).abs
  refine le_of_tendsto' ht fun T => ?_
  have himg : ∀ F : ℕ → ℝ, ∏ p ∈ T, F p = ∏ q ∈ T.image ((↑) : Nat.Primes → ℕ), F q :=
    fun F => (Finset.prod_image (f := F) (s := T) (g := ((↑) : Nat.Primes → ℕ))
      (fun x _ y _ hxy => Nat.Primes.coe_nat_injective hxy)).symm
  show |∏ p ∈ T, facW d w h p - ∏ p ∈ T, fac d h p| ≤ _
  rw [himg (facW d w h), himg (fac d h)]
  apply prod_facW_sub_le d w h hd hh hw
  intro q hq
  obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hq
  exact p.2

/-! ### Squared pointwise bound -/

theorem Mprod_add (d a b h : ℕ) : Mprod d a h * Mprod d b h = Mprod d (a + b) h := by
  unfold Mprod; rw [← prod_mul_distrib]; simp_rw [pow_add]

theorem Mprod_nonneg (d a h : ℕ) : 0 ≤ Mprod d a h := le_trans zero_le_one (one_le_Mprod d a h)

theorem exp_inv_le_cfac {p : ℕ} (hp : 2 ≤ p) : Real.exp (1 / (p : ℝ)) ≤ cfac p := by
  have hpos := one_sub_inv_pos hp
  have h1 : 1 - 1 / (p : ℝ) ≤ Real.exp (-(1 / (p : ℝ))) := by
    have := Real.add_one_le_exp (-(1 / (p : ℝ))); linarith
  unfold cfac
  calc Real.exp (1 / (p : ℝ)) = (Real.exp (-(1 / (p : ℝ))))⁻¹ := by rw [Real.exp_neg, inv_inv]
    _ ≤ (1 - 1 / (p : ℝ))⁻¹ := inv_anti₀ hpos h1

theorem exp_Swt_le (d w h c : ℕ) :
    Real.exp (c * Swt w (Dpoly d h).natAbs) ≤ Mprod d c h := by
  unfold Swt Mprod
  rw [mul_sum, Real.exp_sum]
  calc ∏ p ∈ (Dpoly d h).natAbs.primeFactors.filter (fun p => w < p), Real.exp (c * (1 / (p : ℝ)))
      ≤ ∏ p ∈ (Dpoly d h).natAbs.primeFactors.filter (fun p => w < p), cfac p ^ c := by
        apply prod_le_prod₀ (fun p _ => (Real.exp_pos _).le)
        intro p hp
        have hp2 := (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).two_le
        rw [Real.exp_natCast_mul]
        exact pow_le_pow_left₀ (Real.exp_pos _).le (exp_inv_le_cfac hp2) c
    _ ≤ ∏ p ∈ (Dpoly d h).natAbs.primeFactors, cfac p ^ c := by
        apply prod_le_prod_of_subset_of_one_le₀ (filter_subset _ _)
        · intro p hp
          exact pow_nonneg (le_trans zero_le_one (one_le_cfac
            (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).two_le)) _
        · intro p hp _
          exact one_le_pow₀ (one_le_cfac (Nat.prime_of_mem_primeFactors hp).two_le)

/-- The weight exponent and the constant of the squared bound. -/
def Kw (d : ℕ) : ℕ := 2 * d + 6 * (d + 1) + 1

noncomputable def cw (d : ℕ) : ℝ :=
  8 * Real.exp (8 * ((d : ℝ) + 1) ^ 2) * (9 * ((d : ℝ) + 1) ^ 2 + 16 * ((d : ℝ) + 1) ^ 4)

theorem cw_nonneg (d : ℕ) : 0 ≤ cw d := by unfold cw; positivity

/-- **Squared pointwise bound.** For `h ≥ 2`, `w ≥ 2(d+1)`:
`|𝔖_{d,W}(h) - 𝔖_d(h)|² ≤ c_d · M_{K}(h) · (∑_{p∣D_d(h), p>w} 1/p + 1/(w+1))`. -/
theorem sq_bound (d w h : ℕ) (hd : 1 ≤ d) (hh : 2 ≤ h) (hw : 2 * (d + 1) ≤ w) :
    (SdW d w h - Sd d h) ^ 2
      ≤ cw d * Mprod d (Kw d) h * (Swt w (Dpoly d h).natAbs + 1 / ((w : ℝ) + 1)) := by
  set S := Swt w (Dpoly d h).natAbs with hS
  set M := Mprod d d h
  set Q := Mprod d 1 h
  set P := Mprod d (6 * (d + 1)) h
  set δ := delta d w h with hδ
  set a : ℝ := 3 * ((d : ℝ) + 1)
  set b : ℝ := 4 * ((d : ℝ) + 1) ^ 2 / ((w : ℝ) + 1)
  have hS0 : 0 ≤ S := Swt_nonneg _ _
  have hM0 : 0 ≤ M := Mprod_nonneg _ _ _
  have hQ1 : 1 ≤ Q := one_le_Mprod _ _ _
  have hP0 : 0 ≤ P := Mprod_nonneg _ _ _
  have hw1 : (1 : ℝ) ≤ (w : ℝ) + 1 := by have := (Nat.cast_nonneg w : (0 : ℝ) ≤ w); linarith
  have hb0 : 0 ≤ b := by positivity
  have hbb : b ≤ 4 * ((d : ℝ) + 1) ^ 2 := by
    apply div_le_self (by positivity) hw1
  have hδab : δ = a * S + b := by rw [hδ, delta]
  have hδ0 : 0 ≤ δ := delta_nonneg d w h
  -- `S ≤ Q`
  have hSQ : S ≤ Q := by
    have h1 := exp_Swt_le d w h 1
    have h2 := Real.add_one_le_exp S
    simp only [Nat.cast_one, one_mul] at h1
    linarith
  -- the pointwise bound, squared
  have hX := SdW_sub_Sd_le d w h hd hh hw
  have hsq : (SdW d w h - Sd d h) ^ 2 ≤ (M * (2 * δ * Real.exp δ)) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hX 2
  have hexp2 : Real.exp δ ^ 2 = Real.exp (a * S) ^ 2 * Real.exp b ^ 2 := by
    rw [hδab, Real.exp_add, mul_pow]
  have hEa : Real.exp (a * S) ^ 2 ≤ P := by
    rw [← Real.exp_natCast_mul]
    have := exp_Swt_le d w h (6 * (d + 1))
    calc Real.exp ((2 : ℕ) * (a * S)) = Real.exp (((6 * (d + 1) : ℕ) : ℝ) * S) := by
          congr 1; push_cast; ring
      _ ≤ P := this
  have hEb : Real.exp b ^ 2 ≤ Real.exp (8 * ((d : ℝ) + 1) ^ 2) := by
    rw [← Real.exp_natCast_mul]; apply Real.exp_le_exp.mpr; push_cast; linarith
  have hδ2 : δ ^ 2 ≤ 2 * Q * (9 * ((d : ℝ) + 1) ^ 2 + 16 * ((d : ℝ) + 1) ^ 4) *
      (S + 1 / ((w : ℝ) + 1)) := by
    have hb2 : b ^ 2 ≤ 16 * ((d : ℝ) + 1) ^ 4 / ((w : ℝ) + 1) := by
      have : b ^ 2 = 16 * ((d : ℝ) + 1) ^ 4 / ((w : ℝ) + 1) * (1 / ((w : ℝ) + 1)) := by
        simp only [b]; field_simp; ring
      rw [this]
      apply mul_le_of_le_one_right (by positivity)
      rw [div_le_one (by linarith)]; exact hw1
    have hS2 : S ^ 2 ≤ S * Q := by rw [sq]; exact mul_le_mul_of_nonneg_left hSQ hS0
    have ha2 : a ^ 2 = 9 * ((d : ℝ) + 1) ^ 2 := by simp only [a]; ring
    have hc0 : 0 ≤ 9 * ((d : ℝ) + 1) ^ 2 := by positivity
    have hc1 : 0 ≤ 16 * ((d : ℝ) + 1) ^ 4 := by positivity
    have hiw : 0 ≤ 1 / ((w : ℝ) + 1) := by positivity
    have hT : 16 * ((d : ℝ) + 1) ^ 4 / ((w : ℝ) + 1) = 16 * ((d : ℝ) + 1) ^ 4 * (1 / ((w : ℝ) + 1)) := by
      ring
    rw [hT] at hb2
    calc δ ^ 2 = (a * S + b) ^ 2 := by rw [hδab]
      _ ≤ 2 * (a ^ 2 * S ^ 2) + 2 * b ^ 2 := by nlinarith [sq_nonneg (a * S - b)]
      _ ≤ 2 * (9 * ((d : ℝ) + 1) ^ 2 * (S * Q)) + 2 * (16 * ((d : ℝ) + 1) ^ 4 * (1 / ((w : ℝ) + 1))) := by
          rw [ha2]; gcongr
      _ ≤ 2 * Q * (9 * ((d : ℝ) + 1) ^ 2 + 16 * ((d : ℝ) + 1) ^ 4) * (S + 1 / ((w : ℝ) + 1)) := by
          nlinarith [mul_nonneg hc0 hS0, mul_nonneg hc1 hiw, mul_nonneg hc0 hiw, mul_nonneg hc1 hS0,
            mul_nonneg (mul_nonneg hc1 hiw) (by linarith : (0 : ℝ) ≤ Q - 1),
            mul_nonneg (mul_nonneg hc0 hiw) (by linarith : (0 : ℝ) ≤ Q),
            mul_nonneg (mul_nonneg hc1 hS0) (by linarith : (0 : ℝ) ≤ Q)]
  have hMPQ : M ^ 2 * P * Q = Mprod d (Kw d) h := by
    rw [sq, Mprod_add, Mprod_add, Mprod_add, Kw]; congr 1; ring
  have hc' : 0 ≤ 9 * ((d : ℝ) + 1) ^ 2 + 16 * ((d : ℝ) + 1) ^ 4 := by positivity
  have hSw : 0 ≤ S + 1 / ((w : ℝ) + 1) := by positivity
  calc (SdW d w h - Sd d h) ^ 2 ≤ (M * (2 * δ * Real.exp δ)) ^ 2 := hsq
    _ = 4 * M ^ 2 * δ ^ 2 * (Real.exp (a * S) ^ 2 * Real.exp b ^ 2) := by rw [← hexp2]; ring
    _ ≤ 4 * M ^ 2 * (2 * Q * (9 * ((d : ℝ) + 1) ^ 2 + 16 * ((d : ℝ) + 1) ^ 4) *
          (S + 1 / ((w : ℝ) + 1))) * (P * Real.exp (8 * ((d : ℝ) + 1) ^ 2)) := by
        gcongr
    _ = cw d * (M ^ 2 * P * Q) * (S + 1 / ((w : ℝ) + 1)) := by unfold cw; ring
    _ = cw d * Mprod d (Kw d) h * (S + 1 / ((w : ℝ) + 1)) := by rw [hMPQ]

/-! ### The tail of `∑ k^{-3/2}` -/

/-- `g(k) = k^{-3/2}` (with `g 0 = 0`). -/
noncomputable def g32 (k : ℕ) : ℝ := 1 / ((k : ℝ) * Real.sqrt k)

theorem g32_nonneg (k : ℕ) : 0 ≤ g32 k := by unfold g32; positivity

theorem summable_g32 : Summable g32 := by
  have := Real.summable_one_div_nat_rpow.mpr (by norm_num : (1 : ℝ) < 3 / 2)
  refine this.congr fun k => ?_
  unfold g32
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add' (Nat.cast_nonneg _) (by norm_num),
    Real.rpow_one, Real.sqrt_eq_rpow]

/-- `tail(w) = ∑_{k > w} k^{-3/2}`. -/
noncomputable def tail32 (w : ℕ) : ℝ := ∑' k, g32 k - ∑ k ∈ range (w + 1), g32 k

theorem sum_Ioc_le_tail (w H : ℕ) : ∑ k ∈ Ioc w H, g32 k ≤ tail32 w := by
  have hdisj : Disjoint (range (w + 1)) (Ioc w H) := by
    rw [Finset.disjoint_left]; intro k hk hk'
    simp only [mem_range, mem_Ioc] at hk hk'; omega
  have := summable_g32.sum_le_tsum (range (w + 1) ∪ Ioc w H) (fun k _ => g32_nonneg k)
  rw [sum_union hdisj] at this
  unfold tail32; linarith

theorem tendsto_tail32 : Tendsto tail32 atTop (nhds 0) := by
  have h1 := summable_g32.hasSum.tendsto_sum_nat
  have h2 := h1.comp (tendsto_add_atTop_nat 1)
  have h3 := (tendsto_const_nhds (x := ∑' k, g32 k)).sub h2
  rw [sub_self] at h3
  exact h3

/-! ### Averaging over `h` -/

/-- Prime factors `> max(w, H)` of `D_d(h)`, `2 ≤ h ≤ H`, contribute at most `(d²+1)/(w+1)`. -/
theorem Shigh_le (d w h H : ℕ) (hh : 2 ≤ h) (hhH : h ≤ H) :
    ∑ p ∈ ((Dpoly d h).natAbs.primeFactors.filter (fun p => w < p)).filter (fun p => ¬ p ≤ H),
      (1 : ℝ) / p ≤ (d * d + 1 : ℕ) / ((w : ℝ) + 1) := by
  set n := (Dpoly d h).natAbs
  set L := (n.primeFactors.filter (fun p => w < p)).filter (fun p => ¬ p ≤ H)
  set E := d * d + 1
  set m := max w H
  have hn0 : n ≠ 0 := Int.natAbs_ne_zero.mpr (Dpoly_ne_zero d h hh)
  have hL : ∀ p ∈ L, m + 1 ≤ p := by
    intro p hp
    simp only [L, mem_filter] at hp
    have := hp.1.2; have := hp.2; omega
  have hsub : L ⊆ n.primeFactors := fun p hp => (mem_filter.mp (mem_filter.mp hp).1).1
  have hdvd : ∏ p ∈ L, p ∣ n :=
    dvd_trans (prod_dvd_prod_of_subset L n.primeFactors id hsub) (Nat.prod_primeFactors_dvd n)
  have hle : ∏ p ∈ L, p ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hdvd
  have hpow : (m + 1) ^ L.card ≤ ∏ p ∈ L, p := Finset.pow_card_le_prod L id (m + 1) hL
  have hnE : n < (m + 1) ^ E := by
    calc n ≤ h ^ E := Dpoly_natAbs_le d h (by omega)
      _ ≤ m ^ E := Nat.pow_le_pow_left (le_trans hhH (le_max_right _ _)) _
      _ < (m + 1) ^ E := Nat.pow_lt_pow_left (Nat.lt_succ_self m) (by omega)
  have hcard : L.card ≤ E := by
    by_contra hc
    push Not at hc
    have : (m + 1) ^ E ≤ (m + 1) ^ L.card := Nat.pow_le_pow_right (by omega) hc.le
    omega
  have hw1 : (0 : ℝ) < (w : ℝ) + 1 := by positivity
  calc ∑ p ∈ L, (1 : ℝ) / p ≤ ∑ _p ∈ L, 1 / ((w : ℝ) + 1) := by
        apply sum_le_sum
        intro p hp
        have h1 : w + 1 ≤ p := le_trans (by omega) (hL p hp)
        have h1r : (w : ℝ) + 1 ≤ p := by exact_mod_cast h1
        exact one_div_le_one_div_of_le hw1 h1r
    _ = L.card / ((w : ℝ) + 1) := by rw [sum_const, nsmul_eq_mul]; ring
    _ ≤ E / ((w : ℝ) + 1) := by
        apply div_le_div_of_nonneg_right _ hw1.le; exact_mod_cast hcard

theorem Slow_eq (d w h H : ℕ) (hh : 2 ≤ h) :
    ∑ p ∈ ((Dpoly d h).natAbs.primeFactors.filter (fun p => w < p)).filter (fun p => p ≤ H),
      (1 : ℝ) / p
      = ∑ p ∈ (Ioc w H).filter Nat.Prime, if (p : ℤ) ∣ Dpoly d h then (1 : ℝ) / p else 0 := by
  have hn0 : (Dpoly d h).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (Dpoly_ne_zero d h hh)
  rw [← sum_filter]
  apply sum_congr _ (fun _ _ => rfl)
  ext p
  simp only [mem_filter, Nat.mem_primeFactors, mem_Ioc, Int.natCast_dvd]
  constructor
  · rintro ⟨⟨⟨hp, hd, _⟩, hw⟩, hH⟩; exact ⟨⟨⟨hw, hH⟩, hp⟩, hd⟩
  · rintro ⟨⟨⟨hw, hH⟩, hp⟩, hd⟩; exact ⟨⟨⟨hp, hd, hn0⟩, hw⟩, hH⟩

theorem card_dvd_le (d H p : ℕ) (hp : p.Prime) (hpH : p ≤ H) :
    (((Icc 2 H).filter (fun h => (p : ℤ) ∣ Dpoly d h)).card : ℝ)
      ≤ (d * d + 1 : ℕ) * (2 * (H : ℝ) / p) := by
  have hc := card_h_le d H {p} (fun q hq => by rw [mem_singleton.mp hq]; exact hp)
  have hsub : (Icc 2 H).filter (fun h => (p : ℤ) ∣ Dpoly d h)
      ⊆ (Icc 1 H).filter (fun h => ∀ q ∈ ({p} : Finset ℕ), (q : ℤ) ∣ Dpoly d h) := by
    intro h hh
    simp only [mem_filter, mem_Icc, mem_singleton, forall_eq] at hh ⊢
    exact ⟨⟨by omega, hh.1.2⟩, hh.2⟩
  have hc' := le_trans (card_le_card hsub) hc
  rw [card_singleton, prod_singleton, pow_one] at hc'
  have hpr : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have h1 : (((H / p : ℕ) : ℝ)) ≤ (H : ℝ) / p := Nat.cast_div_le
  have h2 : (1 : ℝ) ≤ (H : ℝ) / p := by
    rw [le_div_iff₀ hpr, one_mul]; exact_mod_cast hpH
  calc _ ≤ (((d * d + 1) * (H / p + 1) : ℕ) : ℝ) := by exact_mod_cast hc'
    _ = ((d * d + 1 : ℕ) : ℝ) * (((H / p : ℕ) : ℝ) + 1) := by push_cast; ring
    _ ≤ (d * d + 1 : ℕ) * (2 * (H : ℝ) / p) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have : 2 * (H : ℝ) / p = H / p + H / p := by ring
        linarith

/-- The weighted count at one prime `p ≤ H`, via `M ≤ √p + M²/√p`. -/
theorem weighted_le (d K H p : ℕ) (C2 : ℝ) (hp : p.Prime) (hpH : p ≤ H)
    (hC2 : ∑ h ∈ Icc 2 H, Mprod d (2 * K) h ≤ C2 * H) :
    ∑ h ∈ Icc 2 H, (if (p : ℤ) ∣ Dpoly d h then Mprod d K h * (1 / (p : ℝ)) else 0)
      ≤ (2 * (d * d + 1 : ℕ) + C2) * H * g32 p := by
  set E : ℝ := ((d * d + 1 : ℕ) : ℝ)
  set s := Real.sqrt p
  have hpr : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hs : 0 < s := Real.sqrt_pos.mpr hpr
  have hss : s * s = p := Real.mul_self_sqrt hpr.le
  have hAM : ∀ h, Mprod d K h ≤ s + Mprod d (2 * K) h / s := by
    intro h
    have hM := Mprod_nonneg d K h
    have h2 : Mprod d (2 * K) h = Mprod d K h ^ 2 := by
      rw [sq, Mprod_add]; congr 1; ring
    rw [h2, show s + Mprod d K h ^ 2 / s = (s * s + Mprod d K h ^ 2) / s by field_simp,
      le_div_iff₀ hs]
    nlinarith [sq_nonneg (s - Mprod d K h)]
  have hcard := card_dvd_le d H p hp hpH
  set F := (Icc 2 H).filter (fun h => (p : ℤ) ∣ Dpoly d h)
  have hsum2 : ∑ h ∈ F, Mprod d (2 * K) h ≤ C2 * H :=
    le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      fun h _ _ => Mprod_nonneg _ _ _) hC2
  rw [← sum_filter, ← sum_mul]
  calc (∑ h ∈ F, Mprod d K h) * (1 / (p : ℝ))
      ≤ (∑ h ∈ F, (s + Mprod d (2 * K) h / s)) * (1 / (p : ℝ)) := by
        apply mul_le_mul_of_nonneg_right (sum_le_sum fun h _ => hAM h) (by positivity)
    _ = (F.card * s + (∑ h ∈ F, Mprod d (2 * K) h) / s) * (1 / (p : ℝ)) := by
        rw [sum_add_distrib, sum_const, nsmul_eq_mul, sum_div]
    _ ≤ (E * (2 * (H : ℝ) / p) * s + C2 * H / s) * (1 / (p : ℝ)) := by
        gcongr
    _ = (2 * E + C2) * H * g32 p := by
        have hg : g32 p = 1 / ((p : ℝ) * s) := rfl
        have hp' : (p : ℝ) = s * s := hss.symm
        rw [hg, hp']
        field_simp

/-- **The averaged bound, explicit in `w`, uniform in `H`.** -/
theorem avg_bound (d w H : ℕ) (hd : 1 ≤ d) (hw : 2 * (d + 1) ≤ w) (hH : 1 ≤ H) (C1 C2 : ℝ)
    (hC1 : ∑ h ∈ Icc 2 H, Mprod d (Kw d) h ≤ C1 * H)
    (hC2 : ∑ h ∈ Icc 2 H, Mprod d (2 * Kw d) h ≤ C2 * H) :
    avgPow H 2 (fun h => SdW d w h - Sd d h)
      ≤ cw d * ((2 * (d * d + 1 : ℕ) + C2) * tail32 w + ((d * d + 1 : ℕ) + 1) * C1 / ((w : ℝ) + 1)) := by
  set K := Kw d
  set E : ℝ := ((d * d + 1 : ℕ) : ℝ)
  have hHr : (0 : ℝ) < H := by exact_mod_cast hH
  have hw1 : (0 : ℝ) < (w : ℝ) + 1 := by positivity
  have hE0 : (0 : ℝ) ≤ E := by positivity
  have hC10 : 0 ≤ C1 := by
    have : 0 ≤ ∑ h ∈ Icc 2 H, Mprod d K h := sum_nonneg fun h _ => Mprod_nonneg _ _ _
    nlinarith
  have hC20 : 0 ≤ C2 := by
    have : 0 ≤ ∑ h ∈ Icc 2 H, Mprod d (2 * K) h := sum_nonneg fun h _ => Mprod_nonneg _ _ _
    nlinarith
  -- reduce to `∑_{2 ≤ h ≤ H}` of squares
  have hav : avgPow H 2 (fun h => SdW d w h - Sd d h)
      = (1 / (H : ℝ)) * ∑ h ∈ Icc 2 H, (SdW d w h - Sd d h) ^ 2 := by
    unfold avgPow
    have hI : Icc 1 H = insert 1 (Icc 2 H) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    have h1 : (1 : ℕ) ∉ Icc 2 H := by simp
    rw [hI, sum_insert h1]
    simp only [SdW_one d w hd (by omega), Sd_one d hd, sub_self, abs_zero]
    rw [Real.zero_rpow (by norm_num), zero_add]
    congr 1
    apply sum_congr rfl
    intro h _
    rw [Real.rpow_two, sq_abs]
  rw [hav]
  -- pointwise
  set S : ℕ → ℝ := fun h => Swt w (Dpoly d h).natAbs
  set Slo : ℕ → ℝ := fun h => ∑ p ∈ ((Dpoly d h).natAbs.primeFactors.filter (fun p => w < p)).filter
      (fun p => p ≤ H), (1 : ℝ) / p
  set Shi : ℕ → ℝ := fun h => ∑ p ∈ ((Dpoly d h).natAbs.primeFactors.filter (fun p => w < p)).filter
      (fun p => ¬ p ≤ H), (1 : ℝ) / p
  have hSsplit : ∀ h, S h = Slo h + Shi h := fun h => (sum_filter_add_sum_filter_not _ _ _).symm
  have hpt : ∀ h ∈ Icc 2 H, (SdW d w h - Sd d h) ^ 2
      ≤ cw d * (Mprod d K h * Slo h + Mprod d K h * (E / ((w : ℝ) + 1))
          + Mprod d K h * (1 / ((w : ℝ) + 1))) := by
    intro h hh
    rw [mem_Icc] at hh
    have h1 := sq_bound d w h hd hh.1 hw
    have h2 := Shigh_le d w h H hh.1 hh.2
    have hM := Mprod_nonneg d K h
    calc (SdW d w h - Sd d h) ^ 2 ≤ cw d * Mprod d K h * (S h + 1 / ((w : ℝ) + 1)) := h1
      _ = cw d * (Mprod d K h * Slo h + Mprod d K h * Shi h + Mprod d K h * (1 / ((w : ℝ) + 1))) := by
          rw [hSsplit]; ring
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (cw_nonneg d)
          have := mul_le_mul_of_nonneg_left h2 hM
          linarith
  -- the low primes
  have hlow : ∑ h ∈ Icc 2 H, Mprod d K h * Slo h ≤ (2 * E + C2) * H * tail32 w := by
    have hrw : ∀ h ∈ Icc 2 H, Mprod d K h * Slo h = ∑ p ∈ (Ioc w H).filter Nat.Prime,
        (if (p : ℤ) ∣ Dpoly d h then Mprod d K h * (1 / (p : ℝ)) else 0) := by
      intro h hh
      rw [mem_Icc] at hh
      simp only [Slo]
      rw [Slow_eq d w h H hh.1, mul_sum]
      apply sum_congr rfl; intro p _; split_ifs <;> simp
    rw [sum_congr rfl hrw, sum_comm]
    calc ∑ p ∈ (Ioc w H).filter Nat.Prime, ∑ h ∈ Icc 2 H,
          (if (p : ℤ) ∣ Dpoly d h then Mprod d K h * (1 / (p : ℝ)) else 0)
        ≤ ∑ p ∈ (Ioc w H).filter Nat.Prime, (2 * E + C2) * H * g32 p := by
          apply sum_le_sum
          intro p hp
          simp only [mem_filter, mem_Ioc] at hp
          exact weighted_le d K H p C2 hp.2 hp.1.2 hC2
      _ = (2 * E + C2) * H * ∑ p ∈ (Ioc w H).filter Nat.Prime, g32 p := by rw [mul_sum]
      _ ≤ (2 * E + C2) * H * tail32 w := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
            fun k _ _ => g32_nonneg k) (sum_Ioc_le_tail w H)
  -- assembly
  calc (1 / (H : ℝ)) * ∑ h ∈ Icc 2 H, (SdW d w h - Sd d h) ^ 2
      ≤ (1 / (H : ℝ)) * ∑ h ∈ Icc 2 H, cw d * (Mprod d K h * Slo h
          + Mprod d K h * (E / ((w : ℝ) + 1)) + Mprod d K h * (1 / ((w : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_left (sum_le_sum hpt) (by positivity)
    _ = (1 / (H : ℝ)) * cw d * (∑ h ∈ Icc 2 H, Mprod d K h * Slo h
          + (E + 1) / ((w : ℝ) + 1) * ∑ h ∈ Icc 2 H, Mprod d K h) := by
        rw [← mul_sum, sum_add_distrib, sum_add_distrib, ← sum_mul, ← sum_mul]; ring
    _ ≤ (1 / (H : ℝ)) * cw d * ((2 * E + C2) * H * tail32 w + (E + 1) / ((w : ℝ) + 1) * (C1 * H)) := by
        apply mul_le_mul_of_nonneg_left _ (by have := cw_nonneg d; positivity)
        apply add_le_add hlow
        exact mul_le_mul_of_nonneg_left hC1 (by positivity)
    _ = cw d * ((2 * E + C2) * tail32 w + (E + 1) * C1 / ((w : ℝ) + 1)) := by
        field_simp

/-- **T2 (`H4-reframed-v3`, line 275), uniform form.** For `d ≥ 1` and every `ε > 0` there is
`w₀` such that for all `w ≥ w₀` and all `H ≥ 1`,
`H⁻¹ ∑_{1≤h≤H} |𝔖_{d,W}(h) - 𝔖_d(h)|² ≤ ε`. -/
theorem singular_tail_L2 (d : ℕ) (hd : 1 ≤ d) :
    ∀ ε : ℝ, 0 < ε → ∃ w₀ : ℕ, ∀ w, w₀ ≤ w → ∀ H : ℕ, 1 ≤ H →
      avgPow H 2 (fun h => SdW d w h - Sd d h) ≤ ε := by
  intro ε hε
  obtain ⟨C1, hC1⟩ := Mprod_moment_bound d (Kw d)
  obtain ⟨C2, hC2⟩ := Mprod_moment_bound d (2 * Kw d)
  set E : ℝ := ((d * d + 1 : ℕ) : ℝ)
  set B : ℕ → ℝ := fun w => cw d * ((2 * E + C2) * tail32 w + (E + 1) * C1 / ((w : ℝ) + 1))
  have hB : Tendsto B atTop (nhds 0) := by
    have h1 : Tendsto (fun w : ℕ => (E + 1) * C1 / ((w : ℝ) + 1)) atTop (nhds 0) := by
      have := (tendsto_const_div_atTop_nhds_zero_nat ((E + 1) * C1)).comp (tendsto_add_atTop_nat 1)
      refine this.congr fun w => ?_
      simp only [Function.comp_apply]; push_cast; ring
    have h2 := ((tendsto_tail32.const_mul (2 * E + C2)).add h1).const_mul (cw d)
    simp only [mul_zero, add_zero] at h2
    exact h2
  have hev : ∀ᶠ w in atTop, B w < ε ∧ 2 * (d + 1) ≤ w :=
    (hB.eventually (gt_mem_nhds hε)).and (eventually_ge_atTop _)
  obtain ⟨w₀, hw₀⟩ := eventually_atTop.mp hev
  refine ⟨w₀, fun w hw H hH => ?_⟩
  obtain ⟨hBw, hdw⟩ := hw₀ w hw
  have hHr : (0 : ℝ) < H := by exact_mod_cast hH
  have hC1' : ∑ h ∈ Icc 2 H, Mprod d (Kw d) h ≤ C1 * H := by
    have := hC1 H hH
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hHr] at this; exact this
  have hC2' : ∑ h ∈ Icc 2 H, Mprod d (2 * Kw d) h ≤ C2 * H := by
    have := hC2 H hH
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hHr] at this; exact this
  exact (avg_bound d w H hd hdw hH C1 C2 hC1' hC2').trans hBw.le

/-! ### The paper's two-product form of `𝔖_{d,W}` -/

/-- `𝔖_{d,W}(h)` written as in v3 lines 265–269 (a finite product over `p ≤ w` times an infinite
product over `p > w`); this is verbatim the definition `H4P.HL.SdW` of `HL_Telescope.lean`. -/
noncomputable def SdWsplit (d w h : ℕ) : ℝ :=
  (∏ p ∈ (range (w + 1)).filter Nat.Prime,
      (1 - (nu d h p : ℝ) / (p : ℝ)) / (1 - 1 / (p : ℝ)) ^ (d + 1)) *
    ∏' p : {p : Nat.Primes // w < (p : ℕ)},
      (1 - (nu 1 h p : ℝ) / (p : ℝ)) / (1 - 1 / (p : ℝ)) ^ 2

/-- The single-product and two-product forms agree for `h ≥ 1`, `w ≥ 2`, `d ≥ 1`. -/
theorem SdW_eq_split (d w h : ℕ) (hd : 1 ≤ d) (hw : 2 ≤ w) (hh : 1 ≤ h) :
    SdW d w h = SdWsplit d w h := by
  classical
  rcases Nat.lt_or_ge h 2 with h1 | h2
  · obtain rfl : h = 1 := by omega
    rw [SdW_one d w hd hw, SdWsplit]
    have h2mem : 2 ∈ (range (w + 1)).filter Nat.Prime :=
      mem_filter.mpr ⟨mem_range.mpr (by omega), Nat.prime_two⟩
    rw [prod_eq_zero h2mem (by have := fac_one_two d hd; simpa [fac] using this), zero_mul]
  · set F : Finset Nat.Primes := ((range (w + 1)).filter Nat.Prime).subtype Nat.Prime
    have hsum := summable_facW d w h hd h2
    have hs := multipliable_subtype_of_summable (facW d w h) hsum (F : Set Nat.Primes)
    have hsc := multipliable_subtype_of_summable (facW d w h) hsum (F : Set Nat.Primes)ᶜ
    unfold SdW SdWsplit
    rw [← Multipliable.tprod_mul_tprod_compl (f := fun p : Nat.Primes => facW d w h p) hs hsc]
    have hmem : ∀ x : Nat.Primes, x ∈ F ↔ (x : ℕ) ∈ (range (w + 1)).filter Nat.Prime :=
      fun x => Finset.mem_subtype
    congr 1
    · rw [show (∏' x : (F : Set Nat.Primes), facW d w h (x : Nat.Primes))
          = ∏ x ∈ F, facW d w h (x : ℕ) from Finset.tprod_subtype F (fun x => facW d w h x)]
      have himg : F.image ((↑) : Nat.Primes → ℕ) = (range (w + 1)).filter Nat.Prime := by
        ext q
        rw [mem_image]
        constructor
        · rintro ⟨x, hx, rfl⟩; exact (hmem x).mp hx
        · intro hq
          exact ⟨⟨q, (mem_filter.mp hq).2⟩, (hmem _).mpr hq, rfl⟩
      have hprod : ∏ x ∈ F, facW d w h (x : ℕ)
          = ∏ q ∈ (range (w + 1)).filter Nat.Prime, facW d w h q := by
        rw [← himg]
        exact (Finset.prod_image (f := facW d w h) (s := F) (g := ((↑) : Nat.Primes → ℕ))
          (fun x _ y _ hxy => Nat.Primes.coe_nat_injective hxy)).symm
      rw [hprod]
      apply prod_congr rfl
      intro p hp
      have : p ≤ w := by have := (mem_filter.mp hp).1; rw [mem_range] at this; omega
      simp [facW, this, fac]
    · have hiff : ∀ x : Nat.Primes, w < (x : ℕ) ↔ x ∈ (F : Set Nat.Primes)ᶜ := by
        intro x
        rw [Set.mem_compl_iff, mem_coe, hmem, mem_filter, mem_range]
        have := x.2
        constructor
        · intro hx hx'; omega
        · intro hx; by_contra hx'; exact hx ⟨by omega, x.2⟩
      rw [← (Equiv.subtypeEquivRight hiff).tprod_eq]
      apply tprod_congr
      intro p
      have hp : ¬ ((p : Nat.Primes) : ℕ) ≤ w := by have := p.2; omega
      show facW d w h ((p : Nat.Primes) : ℕ) = _
      simp only [facW, hp, ↓reduceIte, fac]

/-- **T2 in the hypothesis form of `HL_Telescope.telescope_reduction` (`hsing`).** For any scale
`H = H(X)` and `d ≥ 1`: `∀ ε > 0, ∀ᶠ w, ∀ᶠ X, ‖𝔖_{d,W} - 𝔖_d‖²_{L²(h ≤ H(X))} ≤ ε`, with
`𝔖_{d,W}` in the paper's two-product form (`SdWsplit` = `H4P.HL.SdW`). In fact the bound holds
for every `X` (the `X`-filter is not needed). -/
theorem singular_tail_hsing (d : ℕ) (hd : 1 ≤ d) (H : ℝ → ℕ) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ w in atTop, ∀ᶠ X in atTop,
      avgPow (H X) 2 (fun h => SdWsplit d w h - Sd d h) ≤ ε := by
  intro ε hε
  obtain ⟨w₀, hw₀⟩ := singular_tail_L2 d hd ε hε
  filter_upwards [eventually_ge_atTop (max w₀ 2)] with w hw
  refine Eventually.of_forall fun X => ?_
  rcases Nat.eq_zero_or_pos (H X) with h0 | hpos
  · rw [h0]; simp [avgPow]; exact hε.le
  · have heq : avgPow (H X) 2 (fun h => SdWsplit d w h - Sd d h)
        = avgPow (H X) 2 (fun h => SdW d w h - Sd d h) := by
      unfold avgPow
      congr 1
      apply sum_congr rfl
      intro h hh
      show |SdWsplit d w h - Sd d h| ^ (2 : ℝ) = |SdW d w h - Sd d h| ^ (2 : ℝ)
      rw [SdW_eq_split d w h hd (le_of_max_le_right hw) (mem_Icc.mp hh).1]
    rw [heq]
    exact hw₀ w (le_of_max_le_left hw) (H X) hpos

end H4P.HL2b

#print axioms H4P.HL2b.fac_sub_one_le
#print axioms H4P.HL2b.multipliable_facW
#print axioms H4P.HL2b.SdW_sub_Sd_le
#print axioms H4P.HL2b.sq_bound
#print axioms H4P.HL2b.avg_bound
#print axioms H4P.HL2b.singular_tail_L2
#print axioms H4P.HL2b.SdW_eq_split
#print axioms H4P.HL2b.singular_tail_hsing
