import Mathlib

/-!
# Q13206: Claim 2.1 of `thm:collective-level` (Paper 1 v7.5), coset `ℓ¹` norm

For `q, s ≥ 1`, `M = q²s`, `A = {r ∈ (ℤ/M)ˣ : r ≡ a (q)}`, `f̂(ξ) = ∑_{r∈A} e(rh/M) ξ̄(r)`:
(i) `f̂(ξ) = 0` unless `ξ̄(1+qsm) = e(-ahm/q)` (all `m`; in particular `m = 1`);
(ii) `L₁ := φ(M)⁻¹ ∑_ξ |f̂(ξ)| ≤ (|A|/q)^{1/2} ≤ s^{1/2}`.
Proved from first principles (character orthogonality `DirichletCharacter.sum_char_inv_mul_char_eq`).
-/

open Finset
open scoped BigOperators

set_option linter.unusedSectionVars false

noncomputable section

namespace DigitSums.H1.Q13206.Claim21

variable (q s : ℕ) [NeZero q] [NeZero s]

/-- Reduction `ℤ/q²s → ℤ/q`. -/
def red : ZMod (q ^ 2 * s) →+* ZMod q := ZMod.castHom ⟨q * s, by ring⟩ (ZMod q)

/-- The unit `1 + q s m` of `ℤ/q²s` (inverse `1 - q s m`, since `(qsm)² = (q²s)(s m²) = 0`). -/
def uu (m : ℕ) : (ZMod (q ^ 2 * s))ˣ :=
  ⟨1 + (q : ZMod (q ^ 2 * s)) * s * m, 1 - (q : ZMod (q ^ 2 * s)) * s * m,
    by
      have hM : ((q ^ 2 * s : ℕ) : ZMod (q ^ 2 * s)) = 0 := ZMod.natCast_self _
      push_cast at hM
      linear_combination (-((s : ZMod (q ^ 2 * s)) * (m : ZMod (q ^ 2 * s)) ^ 2)) * hM,
    by
      have hM : ((q ^ 2 * s : ℕ) : ZMod (q ^ 2 * s)) = 0 := ZMod.natCast_self _
      push_cast at hM
      linear_combination (-((s : ZMod (q ^ 2 * s)) * (m : ZMod (q ^ 2 * s)) ^ 2)) * hM⟩

theorem uu_val (m : ℕ) :
    ((uu q s m : (ZMod (q ^ 2 * s))ˣ) : ZMod (q ^ 2 * s)) = 1 + (q : ZMod (q ^ 2 * s)) * s * m := rfl

theorem uu_mul (m m' : ℕ) : uu q s m * uu q s m' = uu q s (m + m') := by
  apply Units.ext
  have hM : ((q ^ 2 * s : ℕ) : ZMod (q ^ 2 * s)) = 0 := ZMod.natCast_self _
  push_cast at hM
  simp only [Units.val_mul, uu_val]
  push_cast
  linear_combination ((s : ZMod (q ^ 2 * s)) * (m : ZMod (q ^ 2 * s)) * (m' : ZMod (q ^ 2 * s))) * hM

theorem uu_zero : uu q s 0 = 1 := by
  apply Units.ext
  simp [uu_val]

theorem uu_pow (m : ℕ) : (uu q s 1) ^ m = uu q s m := by
  induction m with
  | zero => simp [uu_zero]
  | succ n ih => rw [pow_succ (uu q s 1) n, ih, uu_mul]

theorem uu_q : uu q s q = 1 := by
  apply Units.ext
  have hM : ((q ^ 2 * s : ℕ) : ZMod (q ^ 2 * s)) = 0 := ZMod.natCast_self _
  push_cast at hM
  simp only [uu_val, Units.val_one]
  linear_combination hM

theorem red_uu (m : ℕ) : red q s ((uu q s m : (ZMod (q ^ 2 * s))ˣ) : ZMod (q ^ 2 * s)) = 1 := by
  rw [uu_val, map_add, map_mul, map_mul, map_one, map_natCast, map_natCast, map_natCast,
    ZMod.natCast_self]
  simp


/-- `A = {r ∈ (ℤ/M)ˣ : r ≡ a (q)}`. -/
def Aset (a : ℕ) : Finset (ZMod (q ^ 2 * s))ˣ :=
  univ.filter (fun r => red q s (r : ZMod (q ^ 2 * s)) = (a : ZMod q))

/-- `f̂(ξ) = ∑_{r∈A} e(rh/M) ξ̄(r)`. -/
def fhat (h : ℤ) (a : ℕ) (ξ : DirichletCharacter ℂ (q ^ 2 * s)) : ℂ :=
  ∑ r ∈ Aset q s a, ZMod.stdAddChar ((h : ZMod (q ^ 2 * s)) * (r : ZMod (q ^ 2 * s))) *
    (starRingEnd ℂ) (ξ (r : ZMod (q ^ 2 * s)))

/-- `κ_m = e(a h m / q)`. -/
def kap (h : ℤ) (a m : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((a : ℂ) * h * m) / q)

/-- The additive-character value at `h r q s m` equals `e(a h m/q)` when `r ≡ a (q)`. -/
theorem stdAddChar_shift (h : ℤ) (a m : ℕ) (r : ZMod (q ^ 2 * s))
    (hr : red q s r = (a : ZMod q)) :
    ZMod.stdAddChar ((h : ZMod (q ^ 2 * s)) * (r * ((q : ZMod (q ^ 2 * s)) * (s : ZMod (q ^ 2 * s)) * (m : ZMod (q ^ 2 * s))))) = kap q h a m := by
  have hq : (q : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have hs : (s : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne s
  -- r = (c : ZMod M) with c = r.val
  set c : ℕ := r.val with hc
  have hrc : r = (c : ZMod (q ^ 2 * s)) := (ZMod.natCast_zmod_val r).symm
  have hcq : ((c : ℕ) : ZMod q) = (a : ZMod q) := by
    have := hr
    rw [hrc, map_natCast] at this
    exact this
  have hdvd : (q : ℤ) ∣ (c : ℤ) - (a : ℤ) := by
    have h2 : (((a : ℤ)) : ZMod q) = (((c : ℤ)) : ZMod q) := by
      push_cast; exact hcq.symm
    exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h2
  obtain ⟨k, hk⟩ := hdvd
  have hexp : (h : ZMod (q ^ 2 * s)) * (r * ((q : ZMod (q ^ 2 * s)) * s * m)) =
      (((h * c * q * s * m : ℤ)) : ZMod (q ^ 2 * s)) := by
    rw [hrc]; push_cast; ring
  rw [hexp, ZMod.stdAddChar_coe]
  unfold kap
  have hcz : (c : ℂ) = a + q * k := by
    have : (c : ℤ) = a + q * k := by linarith
    exact_mod_cast this
  have : (2 * (Real.pi : ℂ) * Complex.I * ((h * c * q * s * m : ℤ) : ℂ) / ((q ^ 2 * s : ℕ) : ℂ)) =
      2 * Real.pi * Complex.I * ((a : ℂ) * h * m) / q + ((h * k * m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    rw [hcz]
    field_simp
  rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Part (i), one-step form: `f̂(ξ) = ξ̄(1+qsm) e(ahm/q) f̂(ξ)`. -/
theorem fhat_invariant (h : ℤ) (a : ℕ) (m : ℕ) (ξ : DirichletCharacter ℂ (q ^ 2 * s)) :
    fhat q s h a ξ =
      (starRingEnd ℂ) (ξ ((uu q s m : (ZMod (q ^ 2 * s))ˣ) : ZMod (q ^ 2 * s))) * kap q h a m *
        fhat q s h a ξ := by
  classical
  have hA : ∀ F : (ZMod (q ^ 2 * s))ˣ → ℂ,
      ∑ r ∈ Aset q s a, F r = ∑ r : (ZMod (q ^ 2 * s))ˣ,
        if red q s (r : ZMod (q ^ 2 * s)) = (a : ZMod q) then F r else 0 := by
    intro F
    unfold Aset
    rw [Finset.sum_filter]
  let F : (ZMod (q ^ 2 * s))ˣ → ℂ := fun r =>
    ZMod.stdAddChar ((h : ZMod (q ^ 2 * s)) * (r : ZMod (q ^ 2 * s))) *
      (starRingEnd ℂ) (ξ (r : ZMod (q ^ 2 * s)))
  have hF : fhat q s h a ξ = ∑ r ∈ Aset q s a, F r := rfl
  have hshift : ∑ r : (ZMod (q ^ 2 * s))ˣ,
        (if red q s (((r * uu q s m : (ZMod (q ^ 2 * s))ˣ)) : ZMod (q ^ 2 * s)) = (a : ZMod q)
          then F (r * uu q s m) else 0) =
      ∑ r : (ZMod (q ^ 2 * s))ˣ, (if red q s (r : ZMod (q ^ 2 * s)) = (a : ZMod q) then F r else 0) :=
    Equiv.sum_comp (Equiv.mulRight (uu q s m))
      (fun r => if red q s (r : ZMod (q ^ 2 * s)) = (a : ZMod q) then F r else 0)
  have hred : ∀ r : (ZMod (q ^ 2 * s))ˣ,
      red q s (((r * uu q s m : (ZMod (q ^ 2 * s))ˣ)) : ZMod (q ^ 2 * s)) =
        red q s (r : ZMod (q ^ 2 * s)) := by
    intro r
    rw [Units.val_mul, map_mul, red_uu, mul_one]
  have key : ∀ r ∈ Aset q s a, F (r * uu q s m) =
      (starRingEnd ℂ) (ξ ((uu q s m : (ZMod (q ^ 2 * s))ˣ) : ZMod (q ^ 2 * s))) * kap q h a m * F r := by
    intro r hr
    have hr' : red q s (r : ZMod (q ^ 2 * s)) = (a : ZMod q) := by
      simpa [Aset] using hr
    have e1 : ((h : ZMod (q ^ 2 * s)) * (((r * uu q s m : (ZMod (q ^ 2 * s))ˣ)) : ZMod (q ^ 2 * s))) =
        (h : ZMod (q ^ 2 * s)) * (r : ZMod (q ^ 2 * s)) +
          (h : ZMod (q ^ 2 * s)) * ((r : ZMod (q ^ 2 * s)) *
            ((q : ZMod (q ^ 2 * s)) * (s : ZMod (q ^ 2 * s)) * (m : ZMod (q ^ 2 * s)))) := by
      rw [Units.val_mul, uu_val]; ring
    have e2 : ξ (((r * uu q s m : (ZMod (q ^ 2 * s))ˣ)) : ZMod (q ^ 2 * s)) =
        ξ (r : ZMod (q ^ 2 * s)) * ξ ((uu q s m : (ZMod (q ^ 2 * s))ˣ) : ZMod (q ^ 2 * s)) := by
      rw [Units.val_mul]; exact map_mul ξ _ _
    simp only [F]
    rw [e1, e2, AddChar.map_add_eq_mul, stdAddChar_shift q s h a m _ hr', map_mul (starRingEnd ℂ)]
    ring
  have h1 : fhat q s h a ξ = ∑ r ∈ Aset q s a, F (r * uu q s m) := by
    rw [hF, hA, hA, ← hshift]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    rw [hred]
  calc fhat q s h a ξ = ∑ r ∈ Aset q s a, F (r * uu q s m) := h1
    _ = ∑ r ∈ Aset q s a, ((starRingEnd ℂ) (ξ ((uu q s m : (ZMod (q ^ 2 * s))ˣ) : ZMod (q ^ 2 * s))) *
          kap q h a m * F r) := Finset.sum_congr rfl key
    _ = _ := by rw [← Finset.mul_sum]; rfl

/-- Part (i): if `f̂(ξ) ≠ 0` then `ξ̄(1+qsm) · e(ahm/q) = 1`, i.e. `ξ̄(1+qsm) = e(-ahm/q)`. -/
theorem fhat_support (h : ℤ) (a m : ℕ) (ξ : DirichletCharacter ℂ (q ^ 2 * s))
    (hne : fhat q s h a ξ ≠ 0) :
    (starRingEnd ℂ) (ξ ((uu q s m : (ZMod (q ^ 2 * s))ˣ) : ZMod (q ^ 2 * s))) * kap q h a m = 1 := by
  have h1 := fhat_invariant q s h a m ξ
  have : ((starRingEnd ℂ) (ξ ((uu q s m : (ZMod (q ^ 2 * s))ˣ) : ZMod (q ^ 2 * s))) * kap q h a m) *
      fhat q s h a ξ = 1 * fhat q s h a ξ := by rw [one_mul]; exact h1.symm
  exact mul_right_cancel₀ hne this


/-! ### Character counting -/

theorem uu_eq_one_iff (m : ℕ) (hm : m < q) :
    (1 : ZMod (q ^ 2 * s)) = ((uu q s m : (ZMod (q ^ 2 * s))ˣ) : ZMod (q ^ 2 * s)) ↔ m = 0 := by
  rw [uu_val]
  constructor
  · intro h1
    have h2 : ((q * s * m : ℕ) : ZMod (q ^ 2 * s)) = 0 := by
      push_cast
      linear_combination -h1
    rw [ZMod.natCast_eq_zero_iff] at h2
    have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
    have hs : 0 < s := Nat.pos_of_ne_zero (NeZero.ne s)
    have h3 : q * s * q ∣ q * s * m := by
      have : q ^ 2 * s = q * s * q := by ring
      rwa [this] at h2
    have h4 : q ∣ m := (Nat.mul_dvd_mul_iff_left (Nat.mul_pos hq hs)).1 h3
    exact Nat.eq_zero_of_dvd_of_lt h4 hm
  · rintro rfl
    simp

theorem sum_char_uu (m : ℕ) (hm : m < q) :
    ∑ ξ : DirichletCharacter ℂ (q ^ 2 * s),
        ξ ((uu q s m : (ZMod (q ^ 2 * s))ˣ) : ZMod (q ^ 2 * s)) =
      if m = 0 then (Nat.totient (q ^ 2 * s) : ℂ) else 0 := by
  have := DirichletCharacter.sum_char_inv_mul_char_eq ℂ (n := q ^ 2 * s) (a := 1) isUnit_one
    ((uu q s m : (ZMod (q ^ 2 * s))ˣ) : ZMod (q ^ 2 * s))
  have hinv : (1 : ZMod (q ^ 2 * s))⁻¹ = 1 := ZMod.inv_one _
  rw [hinv] at this
  simp only [map_one, one_mul] at this
  rw [this]
  by_cases hm0 : m = 0
  · simp [hm0, uu_zero]
  · have : ¬ ((1 : ZMod (q ^ 2 * s)) = ((uu q s m : (ZMod (q ^ 2 * s))ˣ) : ZMod (q ^ 2 * s))) :=
      fun h => hm0 ((uu_eq_one_iff q s m hm).1 h)
    simp [hm0, this]

/-- The characters with `ξ(1+qs) = w`. -/
def Sset (w : ℂ) : Finset (DirichletCharacter ℂ (q ^ 2 * s)) := by
  classical
  exact univ.filter (fun ξ => ξ ((uu q s 1 : (ZMod (q ^ 2 * s))ˣ) : ZMod (q ^ 2 * s)) = w)

theorem char_uu_pow_q (ξ : DirichletCharacter ℂ (q ^ 2 * s)) :
    (ξ ((uu q s 1 : (ZMod (q ^ 2 * s))ˣ) : ZMod (q ^ 2 * s))) ^ q = 1 := by
  rw [← map_pow]
  have : (((uu q s 1 : (ZMod (q ^ 2 * s))ˣ) : ZMod (q ^ 2 * s))) ^ q = 1 := by
    have h1 := congrArg (fun u : (ZMod (q ^ 2 * s))ˣ => (u : ZMod (q ^ 2 * s))) (uu_pow q s q)
    simp only [Units.val_pow_eq_pow_val, uu_q, Units.val_one] at h1
    rw [h1]
  rw [this]; exact map_one ξ

theorem card_Sset (w : ℂ) (hw : w ^ q = 1) :
    ((Sset q s w).card : ℂ) * q = (Nat.totient (q ^ 2 * s) : ℂ) := by
  classical
  have hq0 : q ≠ 0 := NeZero.ne q
  have hw0 : w ≠ 0 := by
    rintro rfl
    rw [zero_pow hq0] at hw
    exact zero_ne_one hw
  have hind : ∀ ξ : DirichletCharacter ℂ (q ^ 2 * s),
      ∑ m ∈ range q, (ξ ((uu q s 1 : (ZMod (q ^ 2 * s))ˣ) : ZMod (q ^ 2 * s)) * w⁻¹) ^ m =
        if ξ ((uu q s 1 : (ZMod (q ^ 2 * s))ˣ) : ZMod (q ^ 2 * s)) = w then (q : ℂ) else 0 := by
    intro ξ
    set z := ξ ((uu q s 1 : (ZMod (q ^ 2 * s))ˣ) : ZMod (q ^ 2 * s)) with hz
    have hx : (z * w⁻¹) ^ q = 1 := by
      rw [mul_pow, char_uu_pow_q, inv_pow, hw]; simp
    by_cases hzw : z = w
    · have : z * w⁻¹ = 1 := by rw [hzw]; exact mul_inv_cancel₀ hw0
      have hq' : (if z = w then (q : ℂ) else 0) = q := by simp [hzw]
      rw [hq', this]; simp
    · have hne : z * w⁻¹ ≠ 1 := by
        intro h1
        apply hzw
        field_simp at h1
        exact h1
      rw [geom_sum_eq hne, hx]; simp [hzw]
  have h1 : ∑ ξ : DirichletCharacter ℂ (q ^ 2 * s),
      (if ξ ((uu q s 1 : (ZMod (q ^ 2 * s))ˣ) : ZMod (q ^ 2 * s)) = w then (q : ℂ) else 0) =
      ((Sset q s w).card : ℂ) * q := by
    rw [← Finset.sum_filter]
    simp [Sset]
  rw [← h1]
  simp_rw [← hind]
  rw [Finset.sum_comm]
  have h2 : ∀ m ∈ range q, ∑ ξ : DirichletCharacter ℂ (q ^ 2 * s),
      (ξ ((uu q s 1 : (ZMod (q ^ 2 * s))ˣ) : ZMod (q ^ 2 * s)) * w⁻¹) ^ m =
        (w⁻¹) ^ m * (if m = 0 then (Nat.totient (q ^ 2 * s) : ℂ) else 0) := by
    intro m hm
    rw [← sum_char_uu q s m (Finset.mem_range.1 hm), Finset.mul_sum]
    refine Finset.sum_congr rfl (fun ξ _ => ?_)
    have e1 : (ξ ((uu q s 1 : (ZMod (q ^ 2 * s))ˣ) : ZMod (q ^ 2 * s))) ^ m =
        ξ ((uu q s m : (ZMod (q ^ 2 * s))ˣ) : ZMod (q ^ 2 * s)) := by
      rw [← map_pow, ← Units.val_pow_eq_pow_val, uu_pow]
    rw [mul_pow, mul_comm, e1]
  rw [Finset.sum_congr rfl h2, Finset.sum_eq_single 0]
  · simp
  · intro m _ hm0; simp [hm0]
  · intro h0; exact absurd (Finset.mem_range.2 (Nat.pos_of_ne_zero hq0)) h0


/-! ### Parseval over characters -/

theorem sum_conj_char (r r' : (ZMod (q ^ 2 * s))ˣ) :
    ∑ ξ : DirichletCharacter ℂ (q ^ 2 * s),
        (starRingEnd ℂ) (ξ (r : ZMod (q ^ 2 * s))) * ξ (r' : ZMod (q ^ 2 * s)) =
      if r = r' then (Nat.totient (q ^ 2 * s) : ℂ) else 0 := by
  have := DirichletCharacter.sum_char_inv_mul_char_eq ℂ (n := q ^ 2 * s) (a := (r : ZMod (q ^ 2 * s)))
    r.isUnit (r' : ZMod (q ^ 2 * s))
  have hconj : ∀ ξ : DirichletCharacter ℂ (q ^ 2 * s),
      (starRingEnd ℂ) (ξ (r : ZMod (q ^ 2 * s))) = ξ ((r : ZMod (q ^ 2 * s))⁻¹) := by
    intro ξ
    have h1 : (starRingEnd ℂ) (ξ (r : ZMod (q ^ 2 * s))) = (star (ξ (r : ZMod (q ^ 2 * s)))) := rfl
    rw [h1, MulChar.star_apply', MulChar.inv_apply, Ring.inverse_unit, ZMod.inv_coe_unit]
  simp_rw [hconj]
  rw [this]
  simp [Units.val_inj]

theorem norm_one_char (N : ℕ) [NeZero N] (j : ZMod N) :
    ZMod.stdAddChar j * (starRingEnd ℂ) (ZMod.stdAddChar j) = 1 := by
  rw [ZMod.stdAddChar_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp

theorem parseval (h : ℤ) (a : ℕ) :
    ∑ ξ : DirichletCharacter ℂ (q ^ 2 * s), fhat q s h a ξ * (starRingEnd ℂ) (fhat q s h a ξ) =
      (Nat.totient (q ^ 2 * s) : ℂ) * (Aset q s a).card := by
  classical
  set c : (ZMod (q ^ 2 * s))ˣ → ℂ := fun r =>
    ZMod.stdAddChar ((h : ZMod (q ^ 2 * s)) * (r : ZMod (q ^ 2 * s))) with hc
  have hexp : ∀ ξ : DirichletCharacter ℂ (q ^ 2 * s),
      fhat q s h a ξ * (starRingEnd ℂ) (fhat q s h a ξ) =
        ∑ r ∈ Aset q s a, ∑ r' ∈ Aset q s a,
          c r * (starRingEnd ℂ) (c r') *
            ((starRingEnd ℂ) (ξ (r : ZMod (q ^ 2 * s))) * ξ (r' : ZMod (q ^ 2 * s))) := by
    intro ξ
    unfold fhat
    rw [map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun r' _ => ?_))
    simp only [map_mul, Complex.conj_conj, hc]
    ring
  simp_rw [hexp]
  rw [Finset.sum_comm]
  have h2 : ∀ r ∈ Aset q s a, ∑ ξ : DirichletCharacter ℂ (q ^ 2 * s),
      ∑ r' ∈ Aset q s a, c r * (starRingEnd ℂ) (c r') *
        ((starRingEnd ℂ) (ξ (r : ZMod (q ^ 2 * s))) * ξ (r' : ZMod (q ^ 2 * s))) =
      (Nat.totient (q ^ 2 * s) : ℂ) := by
    intro r hr
    rw [Finset.sum_comm]
    have h3 : ∀ r' ∈ Aset q s a, ∑ ξ : DirichletCharacter ℂ (q ^ 2 * s),
        c r * (starRingEnd ℂ) (c r') *
          ((starRingEnd ℂ) (ξ (r : ZMod (q ^ 2 * s))) * ξ (r' : ZMod (q ^ 2 * s))) =
        if r = r' then (Nat.totient (q ^ 2 * s) : ℂ) else 0 := by
      intro r' _
      rw [← Finset.mul_sum, sum_conj_char]
      by_cases hrr : r = r'
      · subst hrr
        simp only [ite_true]
        have := norm_one_char (q ^ 2 * s) ((h : ZMod (q ^ 2 * s)) * (r : ZMod (q ^ 2 * s)))
        rw [show c r * (starRingEnd ℂ) (c r) = 1 from this, one_mul]
      · simp [hrr]
    rw [Finset.sum_congr rfl h3, Finset.sum_ite_eq]
    simp [hr]
  rw [Finset.sum_congr rfl h2]
  simp [mul_comm]

/-! ### The fibre count `|A| ≤ q s` -/

theorem card_Aset_le (a : ℕ) : (Aset q s a).card ≤ q * s := by
  classical
  have hq0 : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hdvd : q ∣ q ^ 2 * s := ⟨q * s, by ring⟩
  -- fibres of the surjection `red`
  have hsurj : Function.Surjective (red q s) := ZMod.castHom_surjective hdvd
  let fib : ZMod q → ℕ := fun c => (univ.filter (fun x : ZMod (q ^ 2 * s) => red q s x = c)).card
  have hfib : ∀ c, fib c = fib (a : ZMod q) := by
    intro c
    exact AddMonoidHom.card_fiber_eq_of_mem_range (red q s : ZMod (q ^ 2 * s) →+ ZMod q)
      (hsurj c) (hsurj (a : ZMod q))
  have htot : (univ : Finset (ZMod (q ^ 2 * s))).card =
      ∑ c : ZMod q, fib c :=
    Finset.card_eq_sum_card_fiberwise (f := red q s) (t := (univ : Finset (ZMod q)))
      (fun x _ => Finset.mem_coe.2 (Finset.mem_univ _))
  have hcard : (univ : Finset (ZMod (q ^ 2 * s))).card = q ^ 2 * s := by
    rw [Finset.card_univ, ZMod.card]
  have hq : Fintype.card (ZMod q) = q := ZMod.card q
  have hsum : ∑ c : ZMod q, fib c = q * fib (a : ZMod q) := by
    rw [Finset.sum_congr rfl (fun c _ => hfib c), Finset.sum_const, Finset.card_univ, hq, smul_eq_mul]
  have hfa : fib (a : ZMod q) = q * s := by
    have : q * fib (a : ZMod q) = q * (q * s) := by
      rw [← hsum, ← htot, hcard]; ring
    exact Nat.eq_of_mul_eq_mul_left hq0 this
  -- injection of `A` into the fibre
  calc (Aset q s a).card
      ≤ fib (a : ZMod q) := by
        show (Aset q s a).card ≤
          (univ.filter (fun x : ZMod (q ^ 2 * s) => red q s x = (a : ZMod q))).card
        apply Finset.card_le_card_of_injOn (fun r : (ZMod (q ^ 2 * s))ˣ => (r : ZMod (q ^ 2 * s)))
        · intro r hr
          simpa [Aset] using hr
        · intro r _ r' _ hrr
          exact Units.ext hrr
    _ = q * s := hfa


/-! ### Part (ii): the `ℓ¹` bound -/

theorem kap_pow (h : ℤ) (a m : ℕ) : (kap q h a m) ^ q = 1 := by
  have hq : (q : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q
  unfold kap
  rw [← Complex.exp_natCast_mul]
  have : (q : ℂ) * (2 * Real.pi * Complex.I * ((a : ℂ) * h * m) / q) =
      ((a * h * m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; field_simp
  rw [this, Complex.exp_int_mul_two_pi_mul_I]

/-- **Claim 2.1 (ii), squared form**: `(∑_ξ |f̂(ξ)|)² · q ≤ φ(M)² |A|`. -/
theorem claim21_sq (h : ℤ) (a : ℕ) :
    (∑ ξ : DirichletCharacter ℂ (q ^ 2 * s), ‖fhat q s h a ξ‖) ^ 2 * q ≤
      (Nat.totient (q ^ 2 * s) : ℝ) ^ 2 * (Aset q s a).card := by
  classical
  set Φ : ℝ := (Nat.totient (q ^ 2 * s) : ℝ) with hΦ
  have hq0 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  set κ := kap q h a 1 with hκ
  set w : ℂ := ((starRingEnd ℂ) κ)⁻¹ with hw
  have hκq : κ ^ q = 1 := kap_pow q h a 1
  have hwq : w ^ q = 1 := by
    rw [hw, inv_pow, ← map_pow, hκq, map_one, inv_one]
  set S := Sset q s w with hS
  have hcard : (S.card : ℝ) * q = Φ := by
    have := card_Sset q s w hwq
    rw [hΦ]; exact_mod_cast this
  -- support
  have hsupp : ∀ ξ : DirichletCharacter ℂ (q ^ 2 * s), fhat q s h a ξ ≠ 0 → ξ ∈ S := by
    intro ξ hne
    have h1 := fhat_support q s h a 1 ξ hne
    have h2 := congrArg (starRingEnd ℂ) h1
    simp only [map_mul, Complex.conj_conj, map_one] at h2
    have h3 : ξ ((uu q s 1 : (ZMod (q ^ 2 * s))ˣ) : ZMod (q ^ 2 * s)) = w := by
      rw [hw]
      exact eq_inv_of_mul_eq_one_left h2
    simp [hS, Sset, h3]
  have hzero : ∀ ξ : DirichletCharacter ℂ (q ^ 2 * s), ξ ∉ S → ‖fhat q s h a ξ‖ = 0 := by
    intro ξ hξ
    by_contra hne
    exact hξ (hsupp ξ (fun h0 => hne (by rw [h0, norm_zero])))
  have hsum : ∑ ξ : DirichletCharacter ℂ (q ^ 2 * s), ‖fhat q s h a ξ‖ =
      ∑ ξ ∈ S, ‖fhat q s h a ξ‖ := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro ξ _ hξ
    exact hzero ξ hξ
  -- Parseval, real form
  have hpars : ∑ ξ : DirichletCharacter ℂ (q ^ 2 * s), ‖fhat q s h a ξ‖ ^ 2 = Φ * (Aset q s a).card := by
    have := parseval q s h a
    have h2 : ∀ ξ : DirichletCharacter ℂ (q ^ 2 * s),
        fhat q s h a ξ * (starRingEnd ℂ) (fhat q s h a ξ) = ((‖fhat q s h a ξ‖ ^ 2 : ℝ) : ℂ) := by
      intro ξ
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp_rw [h2] at this
    rw [hΦ]; exact_mod_cast this
  have hCS : (∑ ξ ∈ S, ‖fhat q s h a ξ‖) ^ 2 ≤ (S.card : ℝ) * ∑ ξ ∈ S, ‖fhat q s h a ξ‖ ^ 2 := by
    have := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) (fun ξ => ‖fhat q s h a ξ‖)
    simpa using this
  have hle : ∑ ξ ∈ S, ‖fhat q s h a ξ‖ ^ 2 ≤ Φ * (Aset q s a).card := by
    rw [← hpars]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => by positivity)
  rw [hsum]
  have hS0 : (0 : ℝ) ≤ S.card := by positivity
  calc (∑ ξ ∈ S, ‖fhat q s h a ξ‖) ^ 2 * q
      ≤ ((S.card : ℝ) * ∑ ξ ∈ S, ‖fhat q s h a ξ‖ ^ 2) * q := by
        apply mul_le_mul_of_nonneg_right hCS hq0.le
    _ ≤ ((S.card : ℝ) * (Φ * (Aset q s a).card)) * q := by
        apply mul_le_mul_of_nonneg_right _ hq0.le
        exact mul_le_mul_of_nonneg_left hle hS0
    _ = Φ * (Φ * (Aset q s a).card) := by rw [← hcard]; ring
    _ = Φ ^ 2 * (Aset q s a).card := by ring

/-- **Claim 2.1 (ii)**: `L₁ = φ(M)⁻¹ ∑_ξ |f̂(ξ)| ≤ s^{1/2}`; stated squared and cleared of `φ(M)`:
`(∑_ξ |f̂(ξ)|)² ≤ φ(M)² · s`. -/
theorem claim21_ii (h : ℤ) (a : ℕ) :
    (∑ ξ : DirichletCharacter ℂ (q ^ 2 * s), ‖fhat q s h a ξ‖) ^ 2 ≤
      (Nat.totient (q ^ 2 * s) : ℝ) ^ 2 * s := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have h1 := claim21_sq q s h a
  have h2 : ((Aset q s a).card : ℝ) ≤ q * s := by exact_mod_cast card_Aset_le q s a
  have h3 : (∑ ξ : DirichletCharacter ℂ (q ^ 2 * s), ‖fhat q s h a ξ‖) ^ 2 * q ≤
      ((Nat.totient (q ^ 2 * s) : ℝ) ^ 2 * s) * q := by
    calc _ ≤ (Nat.totient (q ^ 2 * s) : ℝ) ^ 2 * (Aset q s a).card := h1
      _ ≤ (Nat.totient (q ^ 2 * s) : ℝ) ^ 2 * (q * s) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by ring
  exact le_of_mul_le_mul_right h3 hq0


/-- **Claim 2.1 (i), one-way vanishing at the principal character** (the repaired statement):
if `(a,q) = 1` and `q ∤ h` then `f̂(ξ₀) = 0`. -/
theorem fhat_principal_vanish (h : ℤ) (a : ℕ) (ha : Nat.Coprime a q) (hqh : ¬ (q : ℤ) ∣ h) :
    fhat q s h a (1 : DirichletCharacter ℂ (q ^ 2 * s)) = 0 := by
  by_contra hne
  have h1 := fhat_support q s h a 1 1 hne
  have hu : IsUnit ((uu q s 1 : (ZMod (q ^ 2 * s))ˣ) : ZMod (q ^ 2 * s)) := Units.isUnit _
  rw [MulChar.one_apply hu, map_one, one_mul] at h1
  have hq : (q : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q
  unfold kap at h1
  rw [Complex.exp_eq_one_iff] at h1
  obtain ⟨n, hn⟩ := h1
  have h2 : ((a : ℤ) * h : ℤ) = n * q := by
    have : ((a : ℂ) * h) = n * q := by
      field_simp at hn
      push_cast at hn
      linear_combination hn
    exact_mod_cast this
  have h3 : (q : ℤ) ∣ (a : ℤ) * h := ⟨n, by linarith⟩
  have hcop : IsCoprime (q : ℤ) (a : ℤ) := by
    have := Nat.isCoprime_iff_coprime.2 ha.symm
    exact this
  exact hqh (hcop.dvd_of_dvd_mul_left h3)


/-- **Character inversion** (the link between `f̂` and the arithmetic sum): for a unit `n`,
`∑_ξ f̂(ξ) ξ(n) = φ(M) · e(nh/M) · 1_{n ∈ A}`; i.e. `1_{n≡a(q)} e(nh/M) = φ(M)⁻¹ ∑_ξ f̂(ξ) ξ(n)`. -/
theorem fhat_inversion (h : ℤ) (a : ℕ) (n : (ZMod (q ^ 2 * s))ˣ) :
    ∑ ξ : DirichletCharacter ℂ (q ^ 2 * s), fhat q s h a ξ * ξ (n : ZMod (q ^ 2 * s)) =
      if n ∈ Aset q s a then
        (Nat.totient (q ^ 2 * s) : ℂ) *
          ZMod.stdAddChar ((h : ZMod (q ^ 2 * s)) * (n : ZMod (q ^ 2 * s)))
      else 0 := by
  classical
  unfold fhat
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  have h1 : ∀ r ∈ Aset q s a, ∑ ξ : DirichletCharacter ℂ (q ^ 2 * s),
      ZMod.stdAddChar ((h : ZMod (q ^ 2 * s)) * (r : ZMod (q ^ 2 * s))) *
        (starRingEnd ℂ) (ξ (r : ZMod (q ^ 2 * s))) * ξ (n : ZMod (q ^ 2 * s)) =
      if r = n then (Nat.totient (q ^ 2 * s) : ℂ) *
        ZMod.stdAddChar ((h : ZMod (q ^ 2 * s)) * (r : ZMod (q ^ 2 * s))) else 0 := by
    intro r _
    have := sum_conj_char q s r n
    calc _ = ZMod.stdAddChar ((h : ZMod (q ^ 2 * s)) * (r : ZMod (q ^ 2 * s))) *
          ∑ ξ : DirichletCharacter ℂ (q ^ 2 * s),
            (starRingEnd ℂ) (ξ (r : ZMod (q ^ 2 * s))) * ξ (n : ZMod (q ^ 2 * s)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun ξ _ => by ring)
      _ = _ := by
          rw [this]; by_cases hrn : r = n <;> simp [hrn, mul_comm]
  rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq']

end DigitSums.H1.Q13206.Claim21
