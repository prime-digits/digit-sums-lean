import DigitSums.H4P.HL2b_SingularTail

/-!
# R0 — the singular series `𝔖_d(h)` is a convergent Euler product

Paper: `notes/duet/out/lean-h4c/final-papers/v7.1/H4-final-v7.1.tex`, Notation, l.49–67, in
particular l.56–58:
`ν_p(h) = |{0, h, …, h^d} mod p|`, `𝔖_d(h) = ∏_p (1 - ν_p(h)/p)/(1 - 1/p)^{d+1}`,
"The singular series `𝔖_d(h)` is a convergent product, and it is `0` when `ν_p(h) = p` for some `p`."
The truncation `𝔖_{d,w}(h) = ∏_{p ≤ w} (1 - ν_p(h)/p)/(1 - 1/p)^{d+1}` is defined at l.309 and
l.512, where `𝔖_{d,w(X)} → 𝔖_d` is used.

`𝔖_d` is `H4P.SpecHL.Sd` (Mathlib's unconditional `tprod` over `Nat.Primes`).

Main results.
* `Sd_multipliable` : for `d = 0` or `h ≥ 1` the Euler product of `Sd d h` is `Multipliable`
  (the exact function under the `tprod` of `Sd`).
* `Sd_multipliable_of_one_le` : the case the paper uses (`h ≥ 1`, every `d`).
* `not_multipliable_h_zero` : for `h = 0` and `d ≥ 1` it is **not** multipliable (every factor is
  `(1 - 1/p)^{-d} ≥ 1 + 1/p`), so `Sd_multipliable_iff` is sharp.
* `Sd_tendsto_partial` : `𝔖_{d,w}(h) → 𝔖_d(h)` as `w → ∞` (`h ≥ 1` or `d = 0`), and
  `Sd_tendsto_partial_comp` for any `w = w(X) → ∞`.
-/

open Finset Filter Topology

namespace H4P.HL.C3

open H4P.SpecHL H4P.HL2b

/-- The truncated singular series `𝔖_{d,w}(h) = ∏_{p ≤ w} (1 - ν_p(h)/p)/(1 - 1/p)^{d+1}`
(v7.1 l.309, l.512). -/
noncomputable def Sdw (d w h : ℕ) : ℝ :=
  ∏ p ∈ (range (w + 1)).filter Nat.Prime,
    (1 - (nu d h p : ℝ) / (p : ℝ)) / (1 - 1 / (p : ℝ)) ^ (d + 1)

theorem Sdw_eq (d w h : ℕ) : Sdw d w h = ∏ p ∈ (range (w + 1)).filter Nat.Prime, fac d h p := rfl

/-! ### `d = 0` and `h = 0` -/

theorem nu_zero_left (h p : ℕ) : nu 0 h p = 1 := by
  simp [nu]

theorem nu_h_zero (d p : ℕ) : nu d 0 p = 1 := by
  unfold nu
  have : (range (d + 1)).image (fun j => ((shift 0 j : ℕ) : ZMod p)) = {0} := by
    apply Finset.eq_singleton_iff_unique_mem.mpr
    refine ⟨mem_image.mpr ⟨0, mem_range.mpr (Nat.succ_pos _), by simp [shift]⟩, ?_⟩
    intro x hx
    obtain ⟨j, -, rfl⟩ := mem_image.mp hx
    by_cases hj : j = 0
    · simp [shift, hj]
    · simp [shift, hj]
  rw [this, card_singleton]

theorem fac_d_zero (h p : ℕ) (hp : p.Prime) : fac 0 h p = 1 := by
  have hpos := one_sub_inv_pos hp.two_le
  simp only [fac, nu_zero_left, Nat.cast_one, zero_add, pow_one]
  exact div_self hpos.ne'

/-- At `h = 0`, `d ≥ 1`, every factor is `≥ 1 + 1/p`. -/
theorem fac_h_zero_ge (d p : ℕ) (hd : 1 ≤ d) (hp : p.Prime) :
    1 + 1 / (p : ℝ) ≤ fac d 0 p := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hpos := one_sub_inv_pos hp.two_le
  set u : ℝ := 1 - 1 / (p : ℝ) with hu
  have hu1 : u ≤ 1 := by rw [hu]; have : 0 ≤ 1 / (p : ℝ) := by positivity
                         linarith
  have hfac : fac d 0 p = u / u ^ (d + 1) := by simp [fac, nu_h_zero, hu]
  have hud : u ^ (d + 1) ≤ u ^ 2 := pow_le_pow_of_le_one hpos.le hu1 (by omega)
  have hud' : 0 < u ^ (d + 1) := pow_pos hpos _
  rw [hfac, le_div_iff₀ hud']
  calc (1 + 1 / (p : ℝ)) * u ^ (d + 1) ≤ (1 + 1 / (p : ℝ)) * u ^ 2 := by
        apply mul_le_mul_of_nonneg_left hud; positivity
    _ ≤ u := by
        rw [hu]
        have hp0 : (0 : ℝ) < p := by linarith
        field_simp
        nlinarith

theorem one_add_sum_le_prod {ι : Type*} (s : Finset ι) (x a : ι → ℝ) (ha : ∀ i ∈ s, 0 ≤ a i)
    (hx : ∀ i ∈ s, 1 + a i ≤ x i) : 1 + ∑ i ∈ s, a i ≤ ∏ i ∈ s, x i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hb ih =>
    rw [sum_insert hb, prod_insert hb]
    have ih' := ih (fun i hi => ha i (mem_insert_of_mem hi)) (fun i hi => hx i (mem_insert_of_mem hi))
    have hab := ha b (mem_insert_self b s)
    have hxb := hx b (mem_insert_self b s)
    have hs : 0 ≤ ∑ i ∈ s, a i := sum_nonneg fun i hi => ha i (mem_insert_of_mem hi)
    nlinarith [mul_nonneg hab hs]

/-- For `h = 0` and `d ≥ 1` the Euler product diverges (`ν_p(0) = 1`, factors `(1-1/p)^{-d}`). -/
theorem not_multipliable_h_zero (d : ℕ) (hd : 1 ≤ d) :
    ¬ Multipliable (fun p : Nat.Primes =>
      (1 - (nu d 0 p : ℝ) / (p : ℝ)) / (1 - 1 / (p : ℝ)) ^ (d + 1)) := by
  rintro ⟨a, ha⟩
  apply Nat.Primes.not_summable_one_div
  have hev : ∀ᶠ s : Finset Nat.Primes in atTop,
      ∏ p ∈ s, fac d 0 (p : ℕ) < a + 1 := by
    have := ha.eventually (gt_mem_nhds (show a < a + 1 by linarith))
    simp only [SummationFilter.unconditional_filter] at this
    exact this
  refine summable_of_sum_le (c := a) (fun p => by positivity) fun u => ?_
  obtain ⟨s, hsu, hs⟩ := ((eventually_ge_atTop u).and hev).exists
  have h1 : ∑ p ∈ u, (1 / (p : ℝ)) ≤ ∑ p ∈ s, (1 / (p : ℝ)) :=
    sum_le_sum_of_subset_of_nonneg hsu fun p _ _ => by positivity
  have h2 := one_add_sum_le_prod s (fun p : Nat.Primes => fac d 0 p) (fun p : Nat.Primes => 1 / (p : ℝ))
    (fun p _ => by positivity) (fun p _ => fac_h_zero_ge d p hd p.2)
  linarith

/-! ### Multipliability -/

/-- **R0 (v7.1 l.56–58).** The Euler product defining `𝔖_d(h)` converges (in Mathlib's
unconditional sense) whenever `h ≥ 1` or `d = 0`. Widest true version: see `Sd_multipliable_iff`. -/
theorem Sd_multipliable (d h : ℕ) (hdh : d = 0 ∨ 1 ≤ h) :
    Multipliable (fun p : Nat.Primes =>
      (1 - (nu d h p : ℝ) / (p : ℝ)) / (1 - 1 / (p : ℝ)) ^ (d + 1)) := by
  show Multipliable (fun p : Nat.Primes => fac d h p)
  rcases hdh with hd | hh
  · subst hd
    have : (fun p : Nat.Primes => fac 0 h p) = fun _ => 1 := funext fun p => fac_d_zero h p p.2
    rw [this]; exact multipliable_one
  · rcases Nat.eq_zero_or_pos d with hd | hd
    · subst hd
      have : (fun p : Nat.Primes => fac 0 h p) = fun _ => 1 :=
        funext fun p => fac_d_zero h p p.2
      rw [this]; exact multipliable_one
    rcases (show h = 1 ∨ 2 ≤ h by omega) with h1 | h2
    · subst h1
      exact multipliable_of_exists_eq_zero ⟨⟨2, Nat.prime_two⟩, fac_one_two d hd⟩
    · exact multipliable_fac d h hd h2

/-- The case used in the paper: `h ≥ 1` (every `d`). -/
theorem Sd_multipliable_of_one_le (d h : ℕ) (hh : 1 ≤ h) :
    Multipliable (fun p : Nat.Primes =>
      (1 - (nu d h p : ℝ) / (p : ℝ)) / (1 - 1 / (p : ℝ)) ^ (d + 1)) :=
  Sd_multipliable d h (Or.inr hh)

/-- Sharp form: the Euler product of `𝔖_d(h)` is multipliable iff `d = 0` or `h ≥ 1`. -/
theorem Sd_multipliable_iff (d h : ℕ) :
    Multipliable (fun p : Nat.Primes =>
      (1 - (nu d h p : ℝ) / (p : ℝ)) / (1 - 1 / (p : ℝ)) ^ (d + 1)) ↔ (d = 0 ∨ 1 ≤ h) := by
  refine ⟨fun hm => ?_, Sd_multipliable d h⟩
  by_contra hc
  push_neg at hc
  obtain ⟨hd, hh⟩ := hc
  have h0 : h = 0 := by omega
  subst h0
  exact not_multipliable_h_zero d (by omega) hm

theorem Sd_hasProd (d h : ℕ) (hdh : d = 0 ∨ 1 ≤ h) :
    HasProd (fun p : Nat.Primes => fac d h p) (Sd d h) :=
  (Sd_multipliable d h hdh).hasProd

/-! ### Partial products -/

/-- The primes `≤ w`, as a `Finset Nat.Primes`. -/
def primesLe (w : ℕ) : Finset Nat.Primes := (range (w + 1)).subtype Nat.Prime

theorem prod_primesLe (f : ℕ → ℝ) (w : ℕ) :
    ∏ p ∈ primesLe w, f p = ∏ p ∈ (range (w + 1)).filter Nat.Prime, f p :=
  prod_subtype_eq_prod_filter f

theorem tendsto_primesLe : Tendsto primesLe atTop atTop := by
  apply tendsto_atTop_finset_of_monotone
  · intro a b hab p hp
    have hp' := (Finset.mem_subtype (p := Nat.Prime)).1 hp
    apply (Finset.mem_subtype (p := Nat.Prime)).2
    rw [mem_range] at hp' ⊢
    omega
  · intro p
    refine ⟨(p : ℕ), ?_⟩
    apply (Finset.mem_subtype (p := Nat.Prime)).2
    rw [mem_range]
    omega

/-- **R0, partial products (v7.1 l.309, l.512).** `𝔖_{d,w}(h) → 𝔖_d(h)` as `w → ∞`, for `h ≥ 1`
(or `d = 0`). -/
theorem Sd_tendsto_partial (d h : ℕ) (hdh : d = 0 ∨ 1 ≤ h) :
    Tendsto (fun w : ℕ => Sdw d w h) atTop (𝓝 (Sd d h)) := by
  have hp := Sd_hasProd d h hdh
  unfold HasProd at hp
  rw [SummationFilter.unconditional_filter] at hp
  have := hp.comp tendsto_primesLe
  refine this.congr fun w => ?_
  simp only [Function.comp_apply]
  rw [Sdw_eq]
  exact prod_primesLe (fun p => fac d h p) w

/-- The same along any `w = w(X) → ∞` (the form used with `w = w(X)` at l.512). -/
theorem Sd_tendsto_partial_comp {α : Type*} {l : Filter α} (d h : ℕ) (hdh : d = 0 ∨ 1 ≤ h)
    (w : α → ℕ) (hw : Tendsto w l atTop) :
    Tendsto (fun x => Sdw d (w x) h) l (𝓝 (Sd d h)) :=
  (Sd_tendsto_partial d h hdh).comp hw

end H4P.HL.C3
