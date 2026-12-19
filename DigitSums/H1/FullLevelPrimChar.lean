import Mathlib

/-!
# Paper 1 v4.3, Section 5, `prop:term-full`, Step 1: Möbius inversion on primitive characters

The proof of `prop:term-full` (Step 1, display after "Using Möbius inversion on primitive
characters") uses the identity, for `q* ≥ 1` and `(a, q*) = 1`,
```
  ∑*_{χ* mod q*} \overline{χ*(a)} χ*(m)
    = 1_{(m,q*)=1} ∑_{d | q*} μ(q*/d) φ(d) 1_{m ≡ a mod d},
```
where `∑*` runs over primitive characters modulo `q*`.  (In the paper `a` is a reduced
residue modulo `q` and `q* ∣ q`, so `(a, q*) = 1` holds there.)

This file proves the identity with no hypotheses beyond Mathlib (`primitive_char_moebius`).
Ingredients: every character modulo `n` is induced by a unique primitive character modulo its
conductor (`changeLevel`, `conductor_changeLevel`), orthogonality of characters, and Möbius
inversion on the divisors of `q*`.
-/

open Finset
open scoped BigOperators Classical ArithmeticFunction.Moebius

noncomputable section

namespace DigitSums.H1.FullLevel

open DirichletCharacter

/-- `P_{a,m}(d) = ∑*_{ψ mod d} conj(ψ(a)) ψ(m)`, the sum over primitive characters mod `d`. -/
def primSum (a m : ℤ) (d : ℕ) : ℂ :=
  ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ d)).filter (fun ψ => ψ.IsPrimitive),
    starRingEnd ℂ (ψ (a : ZMod d)) * ψ (m : ZMod d)

/-- For a unit `u`, `conj (χ u) = χ u⁻¹`. -/
lemma conj_apply_unit {n : ℕ} [NeZero n] (χ : DirichletCharacter ℂ n) {u : ZMod n}
    (hu : IsUnit u) : starRingEnd ℂ (χ u) = χ u⁻¹ := by
  obtain ⟨v, rfl⟩ := hu
  have hn : ‖χ (v : ZMod n)‖ = 1 := χ.unit_norm_eq_one v
  rw [← Complex.inv_eq_conj hn]
  have h1 : χ (v : ZMod n) * χ ((v : ZMod n)⁻¹) = 1 := by
    rw [← map_mul, ZMod.mul_inv_of_unit _ v.isUnit, map_one]
  exact (eq_inv_of_mul_eq_one_right h1).symm

/-- Orthogonality in the form used: for `(a,n) = 1`,
`∑_{χ mod n} conj(χ(a)) χ(m) = φ(n) · 1_{n ∣ m - a}`. -/
lemma sum_all_conj_mul {n : ℕ} [NeZero n] (a m : ℤ) (ha : IsCoprime a (n : ℤ)) :
    ∑ χ : DirichletCharacter ℂ n, starRingEnd ℂ (χ (a : ZMod n)) * χ (m : ZMod n)
      = (n.totient : ℂ) * (if (n : ℤ) ∣ m - a then 1 else 0) := by
  have hu : IsUnit (a : ZMod n) := (ZMod.isUnit_intCast_iff_isCoprime a n).mpr ha.symm
  simp_rw [conj_apply_unit _ hu]
  rw [sum_char_inv_mul_char_eq ℂ hu (m : ZMod n)]
  by_cases h : (n : ℤ) ∣ m - a
  · have h' : (a : ZMod n) = (m : ZMod n) := (ZMod.intCast_eq_intCast_iff_dvd_sub a m n).mpr h
    simp [h, h']
  · have h' : (a : ZMod n) ≠ (m : ZMod n) := fun e =>
      h ((ZMod.intCast_eq_intCast_iff_dvd_sub a m n).mp e)
    simp [h, h']

/-- Characters mod `n` with conductor `d` correspond to primitive characters mod `d`. -/
lemma sum_conductor_eq_primSum {n : ℕ} [NeZero n] (a m : ℤ) (ha : IsCoprime a (n : ℤ))
    (hm : IsCoprime m (n : ℤ)) {d : ℕ} (hd : d ∣ n) :
    ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ n)).filter (fun χ => χ.conductor = d),
        starRingEnd ℂ (χ (a : ZMod n)) * χ (m : ZMod n) = primSum a m d := by
  unfold primSum
  symm
  refine Finset.sum_bij (fun ψ _ => changeLevel hd ψ) ?_ ?_ ?_ ?_
  · intro ψ hψ
    simp only [mem_filter, mem_univ, true_and] at hψ ⊢
    rw [conductor_changeLevel, hψ]
  · intro ψ₁ _ ψ₂ _ h
    exact changeLevel_injective hd h
  · intro χ hχ
    simp only [mem_filter, mem_univ, true_and] at hχ
    have hf : FactorsThrough χ d := by rw [← hχ]; exact factorsThrough_conductor χ
    refine ⟨hf.χ₀, ?_, ?_⟩
    · simp only [mem_filter, mem_univ, true_and]
      have hNd : NeZero d := ⟨by
        rintro rfl
        exact NeZero.ne n (Nat.eq_zero_of_zero_dvd hd)⟩
      have h1 := conductor_changeLevel (χ := hf.χ₀) hf.dvd
      rw [← hf.eq_changeLevel, hχ] at h1
      exact h1.symm
    · exact hf.eq_changeLevel.symm
  · intro ψ _
    rw [changeLevel_eq_cast_of_dvd' ψ hd ha, changeLevel_eq_cast_of_dvd' ψ hd hm]

/-- Summing over conductors: for `(am, n) = 1`, `∑_{d ∣ n} P_{a,m}(d) = φ(n) 1_{n ∣ m-a}`. -/
lemma sum_divisors_primSum {n : ℕ} (hn : 0 < n) (a m : ℤ) (ha : IsCoprime a (n : ℤ))
    (hm : IsCoprime m (n : ℤ)) :
    ∑ d ∈ n.divisors, primSum a m d
      = (n.totient : ℂ) * (if (n : ℤ) ∣ m - a then 1 else 0) := by
  have : NeZero n := ⟨hn.ne'⟩
  rw [← sum_all_conj_mul a m ha]
  rw [← Finset.sum_fiberwise_of_maps_to (s := (univ : Finset (DirichletCharacter ℂ n)))
    (t := n.divisors) (g := fun χ => χ.conductor)]
  · refine Finset.sum_congr rfl (fun d hd => ?_)
    exact (sum_conductor_eq_primSum a m ha hm (Nat.dvd_of_mem_divisors hd)).symm
  · intro χ _
    exact Nat.mem_divisors.mpr ⟨χ.conductor_dvd_level, hn.ne'⟩

/-- **`prop:term-full`, Step 1 (Paper 1 v4.3, Section 5): Möbius inversion on primitive
characters.**  Paper display:
"$\sum_{\chi^*\bmod q^*}^*\overline{\chi^*(a)}\chi^*(m)
 =\one_{(m,q^*)=1}\sum_{d\mid q^*}\mu(q^*/d)\varphi(d)\one_{m\equiv a\bmod d}$",
for `q* ≥ 1` and `(a, q*) = 1` (in the paper `a` is reduced modulo `q` and `q* ∣ q`). -/
theorem primitive_char_moebius (q : ℕ) (hq : 0 < q) (a m : ℤ) (ha : IsCoprime a (q : ℤ)) :
    ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.IsPrimitive),
        starRingEnd ℂ (χ (a : ZMod q)) * χ (m : ZMod q)
      = (if IsCoprime m (q : ℤ) then (1 : ℂ) else 0) *
          ∑ d ∈ q.divisors, (μ (q / d) : ℂ) * (d.totient : ℂ) *
            (if (d : ℤ) ∣ m - a then 1 else 0) := by
  have : NeZero q := ⟨hq.ne'⟩
  by_cases hm : IsCoprime m (q : ℤ)
  · simp only [hm, ite_true, one_mul]
    -- Möbius inversion on the divisor-closed set `{n | n ∣ q}`.
    have key := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq_on (R := ℂ)
      (f := primSum a m)
      (g := fun n => (n.totient : ℂ) * (if (n : ℤ) ∣ m - a then 1 else 0))
      {n | n ∣ q} (fun x y hxy hy => dvd_trans hxy hy)).mp
      (by
        intro n hn hnq
        have hnq' : (n : ℤ) ∣ (q : ℤ) := Int.natCast_dvd_natCast.mpr hnq
        exact sum_divisors_primSum hn a m (ha.of_isCoprime_of_dvd_right hnq')
          (hm.of_isCoprime_of_dvd_right hnq')) q hq (dvd_refl q)
    have : primSum a m q = _ := key.symm
    unfold primSum at this
    rw [this, Nat.sum_divisorsAntidiagonal' (fun x y => (μ x : ℂ) *
      ((y.totient : ℂ) * (if (y : ℤ) ∣ m - a then 1 else 0)))]
    refine Finset.sum_congr rfl (fun d _ => by ring)
  · simp only [hm, ite_false, zero_mul]
    refine Finset.sum_eq_zero (fun χ _ => ?_)
    have hnu : ¬ IsUnit (m : ZMod q) := by
      rwa [ZMod.isUnit_intCast_iff_isCoprime, isCoprime_comm]
    rw [MulChar.map_nonunit χ hnu, mul_zero]

/-- The only character modulo `1` is primitive and `P_{a,m}(1) = 1`. -/
lemma primSum_one (a m : ℤ) : primSum a m 1 = 1 := by
  unfold primSum
  have hall : ∀ ψ : DirichletCharacter ℂ 1, ψ = 1 := by
    intro ψ
    ext x
    have : (x : ZMod 1) = 1 := Subsingleton.elim _ _
    simp [this]
  have hprim : (1 : DirichletCharacter ℂ 1).IsPrimitive := isPrimitive_one_level_one
  have hfilt : (univ : Finset (DirichletCharacter ℂ 1)).filter (fun ψ => ψ.IsPrimitive) = {1} := by
    ext ψ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro _; exact hall ψ
    · rintro rfl; exact hprim
  rw [hfilt, Finset.sum_singleton]
  have h1 : ((a : ℤ) : ZMod 1) = 1 := Subsingleton.elim _ _
  have h2 : ((m : ℤ) : ZMod 1) = 1 := Subsingleton.elim _ _
  simp [h1, h2]

/-- **`prop:term-full`, Step 1: expansion of `Δ` in primitive characters.**  Paper:
"Expanding `Δ_f` in primitive `χ* mod q*` (`1 < q* ∣ q`) splits
`Δ_f(G) = 𝒫_{1<q*≤Q₁}(G) + 𝒫_{>Q₁}(G)` (keeping `(m,q) = 1`)."  Exact identity, for
`(a,q) = 1` and any finitely supported weight `G` on `I`:
`∑_{m∈I, m≡a (q)} G(m) - φ(q)⁻¹ ∑_{m∈I, (m,q)=1} G(m)
   = φ(q)⁻¹ ∑_{1<q*∣q} ∑*_{χ* mod q*} conj(χ*(a)) ∑_{m∈I, (m,q)=1} G(m) χ*(m)`.
Splitting the outer sum at `q* ≤ Q₁` gives the two pieces `𝒫_{1<q*≤Q₁}` and `𝒫_{>Q₁}`. -/
theorem delta_primitive_expansion (q : ℕ) (hq : 0 < q) (a : ℤ) (ha : IsCoprime a (q : ℤ))
    (I : Finset ℤ) (G : ℤ → ℂ) :
    (∑ m ∈ I.filter (fun m => (q : ℤ) ∣ m - a), G m)
        - ((q.totient : ℂ))⁻¹ * ∑ m ∈ I.filter (fun m => IsCoprime m (q : ℤ)), G m
      = ((q.totient : ℂ))⁻¹ * ∑ d ∈ q.divisors.filter (fun d => 1 < d),
          ∑ m ∈ I.filter (fun m => IsCoprime m (q : ℤ)), G m * primSum a m d := by
  have hφ : (q.totient : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr hq).ne'
  -- per-m identity: ∑_{1<d∣q} P(d) = φ(q)[q ∣ m-a] - 1
  have hper : ∀ m ∈ I.filter (fun m => IsCoprime m (q : ℤ)),
      ∑ d ∈ q.divisors.filter (fun d => 1 < d), primSum a m d
        = (q.totient : ℂ) * (if (q : ℤ) ∣ m - a then 1 else 0) - 1 := by
    intro m hm
    have hmc : IsCoprime m (q : ℤ) := (Finset.mem_filter.mp hm).2
    have hall := sum_divisors_primSum hq a m ha hmc
    rw [← Finset.sum_filter_add_sum_filter_not q.divisors (fun d => 1 < d)] at hall
    have hrest : q.divisors.filter (fun d => ¬ 1 < d) = {1} := by
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_singleton, not_lt]
      constructor
      · rintro ⟨⟨hd, _⟩, hd1⟩
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hd1 with h | h
        · subst h; exact absurd (Nat.eq_zero_of_zero_dvd hd) hq.ne'
        · exact h
      · rintro rfl; exact ⟨⟨one_dvd _, hq.ne'⟩, le_refl _⟩
    rw [hrest, Finset.sum_singleton, primSum_one] at hall
    linear_combination hall
  -- swap sums
  rw [Finset.sum_comm]
  have hswap : ∑ m ∈ I.filter (fun m => IsCoprime m (q : ℤ)),
      ∑ d ∈ q.divisors.filter (fun d => 1 < d), G m * primSum a m d
      = ∑ m ∈ I.filter (fun m => IsCoprime m (q : ℤ)),
          G m * ((q.totient : ℂ) * (if (q : ℤ) ∣ m - a then 1 else 0) - 1) := by
    refine Finset.sum_congr rfl (fun m hm => ?_)
    rw [← Finset.mul_sum, hper m hm]
  rw [hswap]
  -- the progression condition implies coprimality
  have hprog : I.filter (fun m => (q : ℤ) ∣ m - a)
      = (I.filter (fun m => IsCoprime m (q : ℤ))).filter (fun m => (q : ℤ) ∣ m - a) := by
    ext m
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hmI, hdv⟩
      refine ⟨⟨hmI, ?_⟩, hdv⟩
      obtain ⟨k, hk⟩ := hdv
      have : m = a + (q : ℤ) * k := by linarith
      rw [this]
      exact IsCoprime.add_mul_left_left ha k
    · rintro ⟨⟨hmI, _⟩, hdv⟩; exact ⟨hmI, hdv⟩
  rw [hprog, Finset.sum_filter]
  simp only [mul_sub, mul_one, Finset.sum_sub_distrib, Finset.mul_sum]
  have : ∀ m ∈ I.filter (fun m => IsCoprime m (q : ℤ)),
      (q.totient : ℂ)⁻¹ * (G m * ((q.totient : ℂ) * (if (q : ℤ) ∣ m - a then 1 else 0)))
        = if (q : ℤ) ∣ m - a then G m else 0 := by
    intro m _
    split_ifs
    · field_simp
    · simp
  rw [Finset.sum_congr rfl this]

end DigitSums.H1.FullLevel

end
