import DigitSums.H4P.HL.E.R8c_CRT
import DigitSums.H4P.HL.E.R8_Majorant
import DigitSums.H4P.HL.E.R8_Requested

/-!
# Seat r8c: generic lemmas for the sieve reduction `SieveReductionAll` (paper l.317–323)

Elementary identities used to expand the `ν`-average of `E/R8_Majorant.lean` into the
Goldston–Yıldırım sum: the enveloping-sieve expansion of `sieveSum` at integers coprime to `W`,
the expansion of a product of squares, the squarefree-divisibility identity behind the
CRT factorisation, the wrap cells `cN ≤ g ≤ cN + N - 1`, reduction of a polynomial mod `p`, and
the conversion of `x ∈ I`, `m ∈ boxM` into one box in `ℤ^{1+m}`.

No Input is used.
-/

open Finset Function

namespace H4P.HL.E.R8c

open H4P.HL.D.R8 H4P.HL.E.R8

/-! ## Wrap cells -/

theorem cell_iff {N : ℤ} (hN : 0 < N) (c g : ℤ) :
    (c * N ≤ g ∧ g ≤ c * N + (N - 1)) ↔ c = g / N := by
  constructor
  · rintro ⟨h1, h2⟩
    have := (Int.ediv_emod_unique (a := g) (q := c) (r := g - c * N) hN).mpr
      ⟨by ring, by linarith, by linarith⟩
    exact this.1.symm
  · rintro rfl
    obtain ⟨h1, h2, h3⟩ := (Int.ediv_emod_unique (a := g) (q := g / N) (r := g % N) hN).mp
      ⟨rfl, rfl⟩
    constructor <;> nlinarith

/-- The cell index of `g` is unique: summing the cell indicator over a range containing
`g / N` gives `1`. -/
theorem sum_cell {N : ℤ} (hN : 0 < N) (g : ℤ) (C : Finset ℤ) (hC : g / N ∈ C) :
    ∑ c ∈ C, (if c * N ≤ g then (1 : ℝ) else 0) * (if g ≤ c * N + (N - 1) then 1 else 0) = 1 := by
  rw [sum_eq_single (g / N)]
  · have := (cell_iff hN (g / N) g).mpr rfl
    rw [if_pos this.1, if_pos this.2]; norm_num
  · intro c _ hc
    by_cases h1 : c * N ≤ g
    · by_cases h2 : g ≤ c * N + (N - 1)
      · exact absurd ((cell_iff hN c g).mp ⟨h1, h2⟩) hc
      · rw [if_neg h2]; ring
    · rw [if_neg h1]; ring
  · intro h; exact absurd hC h

/-- On a cell, `wrapN` is the shift by `cN`. -/
theorem wrapN_eq {N : ℕ} (hN : 0 < N) (g c : ℤ) (h1 : c * N ≤ g - 1)
    (h2 : g - 1 ≤ c * N + (N - 1)) : wrapN N g = g - c * N := by
  have hN' : (0 : ℤ) < N := by exact_mod_cast hN
  have hc := (cell_iff hN' c (g - 1)).mp ⟨h1, h2⟩
  unfold wrapN
  rw [Int.emod_def, ← hc]
  ring

/-! ## The enveloping-sieve expansion -/

theorem sieveSum_expand (χ : ℝ → ℝ) (hχ : ∀ t : ℝ, 1 < |t| → χ t = 0) {R : ℝ} (hR : 1 < R)
    (W : ℕ) {n : ℤ} (hn : n ≠ 0) (hco : Nat.Coprime n.natAbs W) :
    sieveSum χ R n =
      ∑ e ∈ Icc 1 ⌊R⌋₊, gyWeight χ R W e * (if (e : ℤ) ∣ n then 1 else 0) := by
  have hn' : n.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hn
  have hlogR : 0 < Real.log R := Real.log_pos hR
  set T := (Icc 1 ⌊R⌋₊).filter (fun e => e ∣ n.natAbs) with hT
  have hrhs : ∑ e ∈ Icc 1 ⌊R⌋₊, gyWeight χ R W e * (if (e : ℤ) ∣ n then 1 else 0) =
      ∑ e ∈ T, (ArithmeticFunction.moebius e : ℝ) * χ (Real.log e / Real.log R) := by
    rw [hT, sum_filter]
    refine sum_congr rfl fun e _ => ?_
    simp only [Int.natCast_dvd]
    by_cases he : e ∣ n.natAbs
    · rw [if_pos he, if_pos he, mul_one]
      unfold gyWeight
      rw [if_pos (Nat.Coprime.coprime_dvd_left he hco)]
    · rw [if_neg he, if_neg he, mul_zero]
  rw [hrhs]
  unfold sieveSum
  symm
  refine sum_subset ?_ ?_
  · intro e he
    rw [hT, mem_filter, mem_Icc] at he
    exact Nat.mem_divisors.mpr ⟨he.2, hn'⟩
  · intro e he hne
    have hdvd := (Nat.mem_divisors.mp he).1
    have he1 : 1 ≤ e := Nat.pos_of_dvd_of_pos hdvd (Nat.pos_of_ne_zero hn')
    have hgt : ⌊R⌋₊ < e := by
      by_contra hle
      push Not at hle
      exact hne (by rw [hT, mem_filter, mem_Icc]; exact ⟨⟨he1, hle⟩, hdvd⟩)
    have hRe : R < e := by
      have := Nat.lt_floor_add_one R
      have h2 : (⌊R⌋₊ : ℝ) + 1 ≤ e := by exact_mod_cast hgt
      linarith
    have hlt : 1 < Real.log e / Real.log R := by
      rw [one_lt_div hlogR]
      exact Real.log_lt_log (by linarith) hRe
    rw [hχ _ (by rw [abs_of_pos (by linarith)]; exact hlt), mul_zero]

/-! ## Products of squares -/

theorem prod_sq_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (E : Finset ℕ) (f : ι → ℕ → ℝ) :
    ∏ a, (∑ e ∈ E, f a e) ^ 2 =
      ∑ dd ∈ Fintype.piFinset (fun _ : ι => E), ∑ dd' ∈ Fintype.piFinset (fun _ : ι => E),
        ∏ a, f a (dd a) * f a (dd' a) := by
  have h1 : ∀ a, (∑ e ∈ E, f a e) ^ 2 = ∑ e ∈ E, ∑ e' ∈ E, f a e * f a e' := by
    intro a; rw [sq, sum_mul_sum]
  simp_rw [h1]
  rw [prod_univ_sum]
  refine sum_congr rfl fun dd _ => ?_
  rw [prod_univ_sum]

/-! ## Squarefree divisibility and prime factors -/

theorem prod_dvd_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (dd dd' : ι → ℕ)
    (hsq : ∀ a, Squarefree (dd a) ∧ Squarefree (dd' a)) (n : ι → ℤ) :
    ∏ a, ((if (dd a : ℤ) ∣ n a then (1 : ℝ) else 0) * (if (dd' a : ℤ) ∣ n a then 1 else 0)) =
      ∏ p ∈ (∏ a, dd a * dd' a).primeFactors,
        ∏ a ∈ univ.filter (fun a => p ∣ dd a * dd' a), (if (p : ℤ) ∣ n a then (1 : ℝ) else 0) := by
  have hne : ∀ a, dd a ≠ 0 ∧ dd' a ≠ 0 := fun a =>
    ⟨fun h => not_squarefree_zero (h ▸ (hsq a).1), fun h => not_squarefree_zero (h ▸ (hsq a).2)⟩
  have hD : (∏ a, dd a * dd' a) ≠ 0 :=
    prod_ne_zero_iff.mpr fun a _ => mul_ne_zero (hne a).1 (hne a).2
  have hiff : (∀ a, (dd a : ℤ) ∣ n a ∧ (dd' a : ℤ) ∣ n a) ↔
      ∀ p ∈ (∏ a, dd a * dd' a).primeFactors, ∀ a ∈ univ.filter (fun a => p ∣ dd a * dd' a),
        (p : ℤ) ∣ n a := by
    constructor
    · intro h p hp a ha
      rw [mem_filter] at ha
      have hpp := Nat.prime_of_mem_primeFactors hp
      rcases (Nat.Prime.dvd_mul hpp).mp ha.2 with h1 | h1
      · exact dvd_trans (Int.natCast_dvd_natCast.mpr h1) (h a).1
      · exact dvd_trans (Int.natCast_dvd_natCast.mpr h1) (h a).2
    · intro h a
      have key : ∀ e : ℕ, Squarefree e → e ∣ dd a * dd' a → (e : ℤ) ∣ n a := by
        intro e he hediv
        rw [Int.natCast_dvd]
        rw [← Nat.prod_primeFactors_of_squarefree he]
        refine Finset.prod_primes_dvd _ (fun p hp => (Nat.prime_of_mem_primeFactors hp).prime) ?_
        intro p hp
        have hpd : p ∣ dd a * dd' a := dvd_trans (Nat.dvd_of_mem_primeFactors hp) hediv
        have hpD : p ∈ (∏ a, dd a * dd' a).primeFactors := by
          rw [Nat.mem_primeFactors]
          exact ⟨Nat.prime_of_mem_primeFactors hp,
            dvd_trans hpd (Finset.dvd_prod_of_mem _ (mem_univ a)), hD⟩
        exact Int.natCast_dvd.mp (h p hpD a (mem_filter.mpr ⟨mem_univ _, hpd⟩))
      exact ⟨key _ (hsq a).1 (dvd_mul_right _ _), key _ (hsq a).2 (dvd_mul_left _ _)⟩
  simp_rw [ite_zero_mul_ite_zero, one_mul]
  by_cases hA : ∀ a, (dd a : ℤ) ∣ n a ∧ (dd' a : ℤ) ∣ n a
  · rw [prod_eq_one fun a _ => if_pos (hA a)]
    symm
    refine prod_eq_one fun p hp => prod_eq_one fun a ha => if_pos (hiff.mp hA p hp a ha)
  · obtain ⟨a, ha⟩ := not_forall.mp hA
    rw [prod_eq_zero (mem_univ a) (if_neg ha)]
    have hB := mt hiff.mpr hA
    push Not at hB
    obtain ⟨p, hp, b, hb, hpb⟩ := hB
    symm
    exact prod_eq_zero hp (prod_eq_zero hb (if_neg hpb))

/-! ## Reduction mod `p` -/

theorem eval_cast {m : ℕ} (p : ℕ) (mv : Fin m → ℤ) (Q : MvPolynomial (Fin m) ℤ) :
    MvPolynomial.eval (fun i => (mv i : ZMod p)) (MvPolynomial.map (Int.castRingHom (ZMod p)) Q) =
      ((MvPolynomial.eval mv Q : ℤ) : ZMod p) := by
  rw [MvPolynomial.eval_map]
  have := MvPolynomial.eval₂_comp_left (Int.castRingHom (ZMod p)) (RingHom.id ℤ) mv Q
  rw [RingHom.comp_id] at this
  rw [← eq_intCast (Int.castRingHom (ZMod p)), MvPolynomial.eval, MvPolynomial.coe_eval₂Hom,
    this]
  rfl

/-- `p ∣ n ↔ n ≡ 0 (mod p)` as an indicator. -/
theorem ind_dvd_eq (p : ℕ) (n : ℤ) :
    (if (p : ℤ) ∣ n then (1 : ℝ) else 0) = if ((n : ZMod p) = 0) then 1 else 0 := by
  congr 1
  exact propext (ZMod.intCast_zmod_eq_zero_iff_dvd n p).symm

/-! ## Sums over `(ℤ/p)^{1+m}` -/

theorem sum_cons {α : Type*} [Fintype α] {m : ℕ} (F : α × (Fin m → α) → ℝ) :
    ∑ ξ : Fin (m + 1) → α, F (ξ 0, Fin.tail ξ) = ∑ xm : α × (Fin m → α), F xm := by
  refine Fintype.sum_equiv (Fin.consEquiv (fun _ => α)).symm _ _ ?_
  intro ξ
  rfl

/-! ## The box in `ℤ^{1+m}` -/

/-- Lower corner of the box `I × (t + ∏[M_a])`. -/
def loZ {m : ℕ} (a₁ : ℤ) (t : Fin m → ℤ) : Fin (m + 1) → ℤ := Fin.cons a₁ fun j => t j + 1

/-- Upper corner. -/
def hiZ {m : ℕ} (a₂ : ℤ) (t : Fin m → ℤ) (M : Fin m → ℕ) : Fin (m + 1) → ℤ :=
  Fin.cons a₂ fun j => t j + M j

theorem sum_box {m : ℕ} (a₁ a₂ : ℤ) (t : Fin m → ℤ) (M : Fin m → ℕ)
    (F : ℤ → (Fin m → ℤ) → ℝ) :
    ∑ x ∈ Icc a₁ a₂, ∑ mv ∈ boxM t M, F x mv =
      ∑ z ∈ Fintype.piFinset (fun i => Icc (loZ a₁ t i) (hiZ a₂ t M i)), F (z 0) (Fin.tail z) := by
  rw [← sum_product']
  have hs : (fun i => Icc (loZ a₁ t i) (hiZ a₂ t M i)) =
      Fin.cons (Icc a₁ a₂) (fun j => Icc (t j + 1) (t j + M j)) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [loZ, hiZ]
    · simp [loZ, hiZ]
  rw [hs]
  refine sum_nbij' (fun xm => Fin.cons xm.1 xm.2) (fun z => (z 0, Fin.tail z)) ?_ ?_ ?_ ?_ ?_
  · intro xm hxm
    rw [mem_product] at hxm
    exact Fin.cons_mem_piFinset_cons.mpr ⟨hxm.1, hxm.2⟩
  · intro z hz
    rw [Fin.mem_piFinset_iff_zero_tail] at hz
    rw [mem_product]
    refine ⟨by simpa using hz.1, ?_⟩
    have := hz.2
    simpa [boxM] using this
  · intro xm _
    simp
  · intro z _
    simp
  · intro xm _
    simp

theorem card_box {m : ℕ} (a₁ a₂ : ℤ) (t : Fin m → ℤ) (M : Fin m → ℕ) :
    (#(Fintype.piFinset (fun i => Icc (loZ a₁ t i) (hiZ a₂ t M i))) : ℝ) =
      (#(Icc a₁ a₂) : ℝ) * #(boxM t M) := by
  have := sum_box a₁ a₂ t M (fun _ _ => (1 : ℝ))
  simp only [sum_const, nsmul_eq_mul, mul_one] at this
  rw [← this]

/-- The side lengths of the box. -/
theorem side_zero {m : ℕ} (a₁ a₂ : ℤ) (t : Fin m → ℤ) (M : Fin m → ℕ) :
    (hiZ a₂ t M 0 + 1 - loZ a₁ t 0).toNat = #(Icc a₁ a₂) := by
  simp [hiZ, loZ, Int.card_Icc]

theorem side_succ {m : ℕ} (a₁ a₂ : ℤ) (t : Fin m → ℤ) (M : Fin m → ℕ) (j : Fin m) :
    (hiZ a₂ t M j.succ + 1 - loZ a₁ t j.succ).toNat = M j := by
  simp only [hiZ, loZ, Fin.cons_succ]
  have : t j + (M j : ℤ) + 1 - (t j + 1) = M j := by ring
  rw [this, Int.toNat_natCast]

end H4P.HL.E.R8c
