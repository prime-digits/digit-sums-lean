import DigitSums.H4P.HL.E.R8b_Local

/-!
# Node R8 (Duet E, seat r8): `LocalFactorsExc` (R8.5, the exceptional-prime field of the local
factors) — PROVED

Paper: `H4-final-v7.3.tex`, `lem:majorant-m4`, proof l.325 ("for `|V| ≥ 2` the defect
`ω_p(V) − p^{−|V|}` is `O_d(p^{−2})` except when `p ∣ y` or `p` divides a nonzero non-constant
coefficient …").

## The argument (written out here; at l.325 it is one sentence)

Fix a prime `p > w`. Each lifted form is `L_a(x, m) = W(α_a + x + P_{i_a}(m)) + γ_a` with `W` a
unit mod `p`, so for every `m` it has exactly one zero `x` (`omegaSys_single`). For two forms
`a ≠ a'` the difference `L_a − L_{a'}` does not involve `x`:

* if `i_a = i_{a'}` (the pair `ν(·)`, `ν(· + y)` of one form) the difference is `± W y`, so for
  `p ∤ y` there is no common zero and `ω_p({a, a'}) = 0`;
* if `i_a ≠ i_{a'}`, the difference is a polynomial in `m` of total degree `≤ d` whose
  coefficient at a fixed monomial `s ≠ 0` is `W · n_{i i'}` with `n_{i i'} ≠ 0` a fixed
  non-constant coefficient of `P_i − P_{i'}`; for `p ∤ n_{i i'}` it is a nonzero polynomial
  over `𝔽_p`, and Schwartz–Zippel (Mathlib's `schwartz_zippel_totalDegree`) gives at most
  `d p^{m−1}` zeros `m`, hence `ω_p({a, a'}) ≤ d/p²`.

For `|V| ≥ 2`, `ω_p(V) ≤ ω_p({a, a'}) ≤ d/p²` (`omegaSys_anti`) and `p^{−|V|} ≤ p^{−2}`, so
`|ω_p(V) − p^{−|V|}| ≤ (d+1)/p²` (`K = d + 1`).

The exceptional set is `E = {p > w prime : p ∣ y or p ∣ n_{i i'} for some i ≠ i'}`. For
`y ∉ E_w^cont`, `∑_{p ∣ y, p > w} 1/p ≤ w^{−1/2}`; an integer `n ≠ 0` has at most
`log|n| / log(w+1)` prime factors `> w`, each contributing `< 1/(w+1)`, and
`|n_{i i'}| ≤ 2A^C = 2W^{C/κ} ≤ 2·4^{wC/κ}` (`primorial_le_four_pow`). Hence
`∑_{p ∈ E} 1/p ≤ w^{−1/2} + L_max² (log 2 + (C/κ) log 4)/log(w+1) → 0`.

Results:
* `omegaSys_pair_le` : `ω_p({a,a'}) ≤ d/p²` for `p ∤ y`, `p ∤ n_{i_a i_{a'}}` (PROVED).
* `omegaSys_defect_le` : the defect bound for `|V| ≥ 2` with `K = d + 1` (PROVED).
* `localFactorsExc_of` : `LocalFactorsExc d η Lmax Cc κ w` for `κ > 0`, `Cc ≥ 0`, `w → ∞`
  (PROVED).
* `localFactors_of'` : the earlier seat's `LocalFactors` (PROVED, via `R8b_Local`).
-/

open Finset Filter Real
open H4P.SpecHL H4P.HL2a H4P.HL H4P.HL.C3 H4P.HL.D.R15 H4P.HL.D.R8 H4P.HL.E.R8

namespace H4P.HL.E.R8b

/-! ## The difference of two lifted forms -/

section Pair

variable {L m : ℕ} {w b r : ℕ} {y u : ℤ} {Ntz : ℕ} {P : Fin L → MvPolynomial (Fin m) ℤ}
  {jj : Fin L → ℕ} {c : Fin L → ℤ}

/-- `totalDegree (map f p) ≤ totalDegree p`. -/
theorem totalDegree_map_le' {R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    {σ : Type*} (p : MvPolynomial σ R) :
    (MvPolynomial.map f p).totalDegree ≤ p.totalDegree := by
  unfold MvPolynomial.totalDegree
  exact Finset.sup_mono (MvPolynomial.support_map_subset f p)

/-- The difference of two lifted forms mod `p`, which does not involve `x`. -/
theorem formModP_sub (p : ℕ) (a a' : Fin L × Bool) (xm : ZMod p × (Fin m → ZMod p)) :
    formModP p w b r y u Ntz P jj c a xm - formModP p w b r y u Ntz P jj c a' xm =
      ((primorial w : ℤ) : ZMod p) *
        ((((u + (if a.2 then y else 0) - c a.1 * Ntz : ℤ) : ZMod p) -
          ((u + (if a'.2 then y else 0) - c a'.1 * Ntz : ℤ) : ZMod p)) +
          (MvPolynomial.eval xm.2 (MvPolynomial.map (Int.castRingHom (ZMod p)) (P a.1)) -
            MvPolynomial.eval xm.2 (MvPolynomial.map (Int.castRingHom (ZMod p)) (P a'.1)))) +
      (((bJ b r (jj a.1) : ℤ) : ZMod p) - ((bJ b r (jj a'.1) : ℤ) : ZMod p)) := by
  unfold formModP; ring

/-- `(n : ZMod p) ≠ 0` for a prime `p` not dividing `n`. -/
theorem intCast_ne_zero_of_not_dvd {p : ℕ} {n : ℤ} (h : ¬ (p : ℤ) ∣ n) : (n : ZMod p) ≠ 0 := by
  rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]

/-- The real count bound from Schwartz–Zippel over `𝔽_p`: a nonzero polynomial in `m`
variables of total degree `≤ d` has at most `d p^m / p` zeros. -/
theorem card_zeros_le {p : ℕ} [Fact p.Prime] {d : ℕ} (Q : MvPolynomial (Fin m) (ZMod p))
    (hQ : Q ≠ 0) (hdeg : Q.totalDegree ≤ d) :
    ((#(univ.filter fun v : Fin m → ZMod p => MvPolynomial.eval v Q = 0) : ℕ) : ℝ) ≤
      (d : ℝ) * (p : ℝ) ^ m / p := by
  have hSZ := MvPolynomial.schwartz_zippel_totalDegree hQ (univ : Finset (ZMod p))
  rw [Fintype.piFinset_univ, card_univ, ZMod.card] at hSZ
  have hp0 : (0 : ℚ≥0) < (p : ℚ≥0) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hpm : (0 : ℚ≥0) < (p : ℚ≥0) ^ m := pow_pos hp0 m
  rw [div_le_iff₀ hpm] at hSZ
  have h2 : ((#(univ.filter fun v : Fin m → ZMod p => MvPolynomial.eval v Q = 0) : ℕ) : ℚ≥0) ≤
      (d : ℚ≥0) / p * (p : ℚ≥0) ^ m := by
    refine hSZ.trans ?_
    gcongr
  have h3 := (NNRat.cast_le (K := ℝ)).mpr h2
  push_cast at h3
  calc _ ≤ (d : ℝ) / p * (p : ℝ) ^ m := h3
    _ = _ := by ring

open scoped Classical in
/-- **The pair bound.** For a prime `p > w`, two distinct forms `a ≠ a'`, `p ∤ y` and (if they
come from different `ψ_i`) `p ∤` some non-constant coefficient of `P_{i_a} − P_{i_{a'}}`:
`ω_p({a, a'}) ≤ d/p²`. -/
theorem omegaSys_pair_le {S : Finset (Fin L × Bool)} {d : ℕ} (hdeg : ∀ i, (P i).totalDegree ≤ d)
    {p : ℕ} (hp : p.Prime) (hw : w < p) (a a' : S) (hne : a ≠ a') (hy : ¬ (p : ℤ) ∣ y)
    (hcoef : a.1.1 ≠ a'.1.1 →
      ∃ s : Fin m →₀ ℕ, s ≠ 0 ∧ ¬ (p : ℤ) ∣ (P a.1.1 - P a'.1.1).coeff s) :
    omegaSys w b r y u Ntz P jj c S p {a, a'} ≤ (d : ℝ) / (p : ℝ) ^ 2 := by
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : NeZero p := ⟨hp.ne_zero⟩
  set f := Int.castRingHom (ZMod p) with hf
  set Wz : ZMod p := (((primorial w : ℕ) : ℤ) : ZMod p) with hWz
  have hW0 : Wz ≠ 0 := primorial_ne_zero_mod hp hw
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  -- the zero set of one form: `x = root(m)`
  set α : ZMod p := ((u + (if a.1.2 then y else 0) - c a.1.1 * Ntz : ℤ) : ZMod p) with hα
  set γ : ZMod p := ((bJ b r (jj a.1.1) : ℤ) : ZMod p) with hγ
  set E : (Fin m → ZMod p) → ZMod p := fun v =>
    MvPolynomial.eval v (MvPolynomial.map f (P a.1.1)) with hE
  set root : (Fin m → ZMod p) → ZMod p := fun v => Wz⁻¹ * (-γ) - α - E v with hroot
  have hinv : Wz * Wz⁻¹ = 1 := mul_inv_cancel₀ hW0
  have key : ∀ (x : ZMod p) (v : Fin m → ZMod p),
      formModP p w b r y u Ntz P jj c a.1 (x, v) = 0 → x = root v := by
    intro x v h
    have hform : formModP p w b r y u Ntz P jj c a.1 (x, v) = Wz * (α + x + E v) + γ := rfl
    rw [hform] at h
    apply mul_left_cancel₀ hW0
    simp only [hroot]
    linear_combination h + γ * hinv
  -- the joint zero set lies over the zero set `D(m) = 0` of the difference
  set D : (Fin m → ZMod p) → ZMod p := fun v =>
    formModP p w b r y u Ntz P jj c a.1 (0, v) - formModP p w b r y u Ntz P jj c a'.1 (0, v)
    with hD
  have hDx : ∀ x v, formModP p w b r y u Ntz P jj c a.1 (x, v) -
      formModP p w b r y u Ntz P jj c a'.1 (x, v) = D v := by
    intro x v
    simp only [hD, formModP_sub]
  set Z := univ.filter fun xm : ZMod p × (Fin m → ZMod p) =>
    ∀ a'' ∈ ({a, a'} : Finset S), formModP p w b r y u Ntz P jj c a''.1 xm = 0 with hZ
  set ZD := univ.filter fun v : Fin m → ZMod p => D v = 0 with hZD
  have hsub : Z ⊆ ZD.image (fun v => (root v, v)) := by
    intro xm hxm
    rw [hZ, mem_filter] at hxm
    have h1 := hxm.2 a (by simp)
    have h2 := hxm.2 a' (by simp)
    rw [mem_image]
    refine ⟨xm.2, ?_, ?_⟩
    · rw [hZD, mem_filter]
      refine ⟨mem_univ _, ?_⟩
      have := hDx xm.1 xm.2
      rw [h1, h2, sub_zero] at this
      exact this.symm
    · rw [← key xm.1 xm.2 h1]
  have hZcard : ((#Z : ℕ) : ℝ) ≤ ((#ZD : ℕ) : ℝ) := by
    exact_mod_cast (card_le_card hsub).trans card_image_le
  -- the count of `ZD`
  have hZD : ((#ZD : ℕ) : ℝ) ≤ (d : ℝ) * (p : ℝ) ^ m / p := by
    by_cases hii : a.1.1 = a'.1.1
    · -- the same form: the difference is `± W y ≠ 0`
      have h2 : a.1.2 ≠ a'.1.2 := by
        intro h2
        exact hne (Subtype.ext (Prod.ext hii h2))
      have hyz : ((y : ℤ) : ZMod p) ≠ 0 := intCast_ne_zero_of_not_dvd hy
      have hempty : ZD = ∅ := by
        rw [hZD, filter_eq_empty_iff]
        intro v _ hv
        simp only [hD, formModP_sub, hii] at hv
        simp only [sub_self, add_zero] at hv
        rcases Bool.eq_false_or_eq_true a.1.2 with ht | ht <;>
          rcases Bool.eq_false_or_eq_true a'.1.2 with ht' | ht' <;>
          simp only [ht, ht', ite_true, ite_false, Bool.false_eq_true] at hv h2 <;>
          first
          | exact absurd rfl h2
          | (push_cast at hv
             rcases mul_eq_zero.mp hv with h | h
             · exact hW0 (by rw [hWz]; exact_mod_cast h)
             · apply hyz; linear_combination h)
          | (push_cast at hv
             rcases mul_eq_zero.mp hv with h | h
             · exact hW0 (by rw [hWz]; exact_mod_cast h)
             · apply hyz; linear_combination -h)
      rw [hempty, card_empty, Nat.cast_zero]
      positivity
    · -- different forms: Schwartz–Zippel
      obtain ⟨s, hs0, hsn⟩ := hcoef hii
      set κ0 : ZMod p := Wz * (α - ((u + (if a'.1.2 then y else 0) - c a'.1.1 * Ntz : ℤ) : ZMod p))
        + (γ - ((bJ b r (jj a'.1.1) : ℤ) : ZMod p)) with hκ0
      set Q : MvPolynomial (Fin m) (ZMod p) := MvPolynomial.C κ0 +
        MvPolynomial.C Wz * MvPolynomial.map f (P a.1.1 - P a'.1.1) with hQ
      have hQeval : ∀ v, MvPolynomial.eval v Q = D v := by
        intro v
        simp only [hQ, hD, formModP_sub, hκ0, map_add, map_mul, map_sub, MvPolynomial.eval_C]
        ring
      have hQ0 : Q ≠ 0 := by
        intro h0
        have hc : Q.coeff s = 0 := by rw [h0]; rfl
        rw [hQ, MvPolynomial.coeff_add, MvPolynomial.coeff_C,
          if_neg (Ne.symm hs0), zero_add, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map] at hc
        rcases mul_eq_zero.mp hc with h | h
        · exact hW0 h
        · exact intCast_ne_zero_of_not_dvd hsn h
      have hQdeg : Q.totalDegree ≤ d := by
        refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
        · rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le _
        · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
          rw [MvPolynomial.totalDegree_C, zero_add]
          refine (totalDegree_map_le' f _).trans ?_
          exact (MvPolynomial.totalDegree_sub _ _).trans (max_le (hdeg _) (hdeg _))
      have hZDeq : ZD = univ.filter fun v : Fin m → ZMod p => MvPolynomial.eval v Q = 0 := by
        rw [hZD]; congr 1; funext v; rw [hQeval]
      rw [hZDeq]
      exact card_zeros_le Q hQ0 hQdeg
  -- assemble
  unfold omegaSys
  rw [dif_neg hp.ne_zero]
  have hpm : (0 : ℝ) < (p : ℝ) ^ (m + 1) := by positivity
  rw [div_le_div_iff₀ hpm (by positivity)]
  have hZ' : ((#Z : ℕ) : ℝ) ≤ (d : ℝ) * (p : ℝ) ^ m / p := hZcard.trans hZD
  calc ((#Z : ℕ) : ℝ) * (p : ℝ) ^ 2 ≤ (d : ℝ) * (p : ℝ) ^ m / p * (p : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right hZ' (by positivity)
    _ = (d : ℝ) * (p : ℝ) ^ (m + 1) := by
        field_simp
        ring

/-- **The defect bound** (`K = d + 1`): under the hypotheses of `omegaSys_pair_le` for every
pair, `|ω_p(V) − p^{−|V|}| ≤ (d + 1)/p²` for `|V| ≥ 2`. -/
theorem omegaSys_defect_le {S : Finset (Fin L × Bool)} {d : ℕ}
    (hdeg : ∀ i, (P i).totalDegree ≤ d) {p : ℕ} (hp : p.Prime) (hw : w < p)
    (hy : ¬ (p : ℤ) ∣ y)
    (hcoef : ∀ i i' : Fin L, i ≠ i' →
      ∃ s : Fin m →₀ ℕ, s ≠ 0 ∧ ¬ (p : ℤ) ∣ (P i - P i').coeff s)
    (V : Finset S) (hV : 2 ≤ V.card) :
    |omegaSys w b r y u Ntz P jj c S p V - (1 / (p : ℝ)) ^ V.card| ≤
      ((d : ℝ) + 1) / (p : ℝ) ^ 2 := by
  classical
  obtain ⟨a, ha, a', ha', hne⟩ := Finset.one_lt_card.mp (by omega : 1 < V.card)
  have hsub : ({a, a'} : Finset S) ⊆ V := by
    intro x hx
    rcases mem_insert.mp hx with h | h
    · rw [h]; exact ha
    · rw [mem_singleton.mp h]; exact ha'
  have h1 := (omegaSys_anti (w := w) (b := b) (r := r) (y := y) (u := u) (Ntz := Ntz) (P := P)
    (jj := jj) (c := c) p hsub).trans
    (omegaSys_pair_le (b := b) (r := r) (u := u) (Ntz := Ntz) (jj := jj) (c := c) hdeg hp hw
      a a' hne hy (fun h => hcoef _ _ h))
  have h0 := omegaSys_nonneg (w := w) (b := b) (r := r) (y := y) (u := u) (Ntz := Ntz) (P := P)
    (jj := jj) (c := c) (S := S) p V
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have hp0 : (0 : ℝ) < p := by linarith
  have hq0 : 0 ≤ (1 / (p : ℝ)) ^ V.card := by positivity
  have hq1 : (1 / (p : ℝ)) ^ V.card ≤ 1 / (p : ℝ) ^ 2 := by
    rw [one_div_pow]
    apply one_div_le_one_div_of_le (by positivity)
    exact pow_le_pow_right₀ hp1 hV
  have hd : (d : ℝ) / (p : ℝ) ^ 2 ≤ ((d : ℝ) + 1) / (p : ℝ) ^ 2 :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hd' : 1 / (p : ℝ) ^ 2 ≤ ((d : ℝ) + 1) / (p : ℝ) ^ 2 :=
    div_le_div_of_nonneg_right (by have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith)
      (by positivity)
  rw [abs_le]
  constructor <;> linarith

end Pair

/-! ## Counting the exceptional primes -/

/-- The primes `> w` dividing `n`. -/
def bigPF (w : ℕ) (n : ℤ) : Finset ℕ := n.natAbs.primeFactors.filter fun p => w < p

theorem mem_bigPF {w : ℕ} {n : ℤ} {p : ℕ} :
    p ∈ bigPF w n ↔ p.Prime ∧ p ∣ n.natAbs ∧ n.natAbs ≠ 0 ∧ w < p := by
  unfold bigPF
  rw [mem_filter, Nat.mem_primeFactors]
  tauto

/-- `∑_{p ∣ n, p > w} 1/p ≤ log|n| / ((w+1) log(w+1))` for `n ≠ 0`, `w ≥ 1`. -/
theorem sum_bigPF_le {w : ℕ} (hw : 1 ≤ w) {n : ℤ} (hn : n ≠ 0) :
    ∑ p ∈ bigPF w n, (1 : ℝ) / p ≤
      Real.log (n.natAbs : ℝ) / (((w : ℝ) + 1) * Real.log ((w : ℝ) + 1)) := by
  set F := bigPF w n
  have hw1 : (1 : ℝ) < (w : ℝ) + 1 := by
    have : (1 : ℝ) ≤ w := by exact_mod_cast hw
    linarith
  have hlw : 0 < Real.log ((w : ℝ) + 1) := Real.log_pos hw1
  have hn0 : n.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hn
  -- `(w+1)^{#F} ≤ |n|`
  have hprod : ∏ p ∈ F, p ∣ n.natAbs := by
    refine dvd_trans ?_ (Nat.prod_primeFactors_dvd n.natAbs)
    exact Finset.prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)
  have hprodle : ∏ p ∈ F, p ≤ n.natAbs := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hprod
  have hpow : (w + 1) ^ #F ≤ ∏ p ∈ F, p := by
    rw [← prod_const]
    exact prod_le_prod' fun p hp => (mem_bigPF.mp hp).2.2.2
  have hpowR : ((w : ℝ) + 1) ^ #F ≤ (n.natAbs : ℝ) := by
    have := hpow.trans hprodle
    exact_mod_cast this
  have hcard : (#F : ℝ) * Real.log ((w : ℝ) + 1) ≤ Real.log (n.natAbs : ℝ) := by
    have h := Real.log_le_log (by positivity) hpowR
    rwa [Real.log_pow] at h
  -- each term `< 1/(w+1)`
  have hterm : ∑ p ∈ F, (1 : ℝ) / p ≤ (#F : ℝ) / ((w : ℝ) + 1) := by
    calc ∑ p ∈ F, (1 : ℝ) / p ≤ ∑ _p ∈ F, (1 : ℝ) / ((w : ℝ) + 1) := by
          refine sum_le_sum fun p hp => ?_
          have hwp := (mem_bigPF.mp hp).2.2.2
          have : (w : ℝ) + 1 ≤ p := by exact_mod_cast hwp
          exact one_div_le_one_div_of_le (by linarith) this
      _ = _ := by rw [sum_const, nsmul_eq_mul]; ring
  calc ∑ p ∈ F, (1 : ℝ) / p ≤ (#F : ℝ) / ((w : ℝ) + 1) := hterm
    _ = (#F : ℝ) * Real.log ((w : ℝ) + 1) / (((w : ℝ) + 1) * Real.log ((w : ℝ) + 1)) := by
        field_simp
    _ ≤ _ := div_le_div_of_nonneg_right hcard (by positivity)

/-- `Σ_{A ∪ B} f ≤ Σ_A f + Σ_B f` for `f ≥ 0`. -/
theorem sum_union_le' {α : Type*} [DecidableEq α] (A B : Finset α) (f : α → ℝ)
    (hf : ∀ x, 0 ≤ f x) : ∑ x ∈ A ∪ B, f x ≤ ∑ x ∈ A, f x + ∑ x ∈ B, f x := by
  rw [← sum_union_inter]
  have : 0 ≤ ∑ x ∈ A ∩ B, f x := sum_nonneg fun x _ => hf x
  linarith

/-- `Σ_{⋃ t_i} f ≤ Σ_i Σ_{t_i} f` for `f ≥ 0`. -/
theorem sum_biUnion_le' {ι α : Type*} [DecidableEq α] [DecidableEq ι] (s : Finset ι)
    (t : ι → Finset α) (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [biUnion_insert, sum_insert ha]
    exact (sum_union_le' _ _ f hf).trans (by linarith)

/-- `log(2 A^C) ≤ w (log 2 + (C/κ) log 4)` for `A = W^{1/κ}`, `W = w# ≤ 4^w`, `w ≥ 1`. -/
theorem log_two_AC_le {κ Cc : ℝ} (hκ : 0 < κ) (hCc : 0 ≤ Cc) {w : ℕ} (hw : 1 ≤ w) :
    Real.log (2 * Apar κ w ^ Cc) ≤
      (w : ℝ) * (Real.log 2 + Cc / κ * Real.log 4) := by
  have hW1 : (1 : ℝ) ≤ primorial w := by exact_mod_cast HL2a.primorial_pos w
  have hW0 : (0 : ℝ) < primorial w := by linarith
  have hA0 : 0 < Apar κ w := by unfold Apar; positivity
  have hlogW : Real.log (primorial w : ℝ) ≤ (w : ℝ) * Real.log 4 := by
    have h : (primorial w : ℝ) ≤ (4 : ℝ) ^ w := by exact_mod_cast primorial_le_four_pow w
    calc Real.log (primorial w : ℝ) ≤ Real.log ((4 : ℝ) ^ w) := Real.log_le_log hW0 h
      _ = (w : ℝ) * Real.log 4 := by rw [Real.log_pow]
  have hlogA : Real.log (Apar κ w ^ Cc) = Cc / κ * Real.log (primorial w : ℝ) := by
    unfold Apar
    rw [Real.log_rpow (by positivity), Real.log_rpow hW0]
    ring
  have hw1 : (1 : ℝ) ≤ w := by exact_mod_cast hw
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hCκ : 0 ≤ Cc / κ := div_nonneg hCc hκ.le
  rw [Real.log_mul (by norm_num) (by positivity), hlogA]
  have : Cc / κ * Real.log (primorial w : ℝ) ≤ Cc / κ * ((w : ℝ) * Real.log 4) :=
    mul_le_mul_of_nonneg_left hlogW hCκ
  nlinarith

/-- **The exceptional coefficient primes.** For `n ≠ 0` with `|n| ≤ 2A^C`, `w ≥ 1`:
`∑_{p ∣ n, p > w} 1/p ≤ K₁ / log(w+1)`, `K₁ = log 2 + (C/κ) log 4`. -/
theorem sum_bigPF_coeff_le {κ Cc : ℝ} (hκ : 0 < κ) (hCc : 0 ≤ Cc) {w : ℕ} (hw : 1 ≤ w)
    {n : ℤ} (hn : n ≠ 0) (hnA : |(n : ℝ)| ≤ 2 * Apar κ w ^ Cc) :
    ∑ p ∈ bigPF w n, (1 : ℝ) / p ≤
      (Real.log 2 + Cc / κ * Real.log 4) / Real.log ((w : ℝ) + 1) := by
  have hw1 : (1 : ℝ) ≤ w := by exact_mod_cast hw
  have hlw : 0 < Real.log ((w : ℝ) + 1) := Real.log_pos (by linarith)
  have hK : 0 ≤ Real.log 2 + Cc / κ * Real.log 4 := by
    have : 0 ≤ Cc / κ := div_nonneg hCc hκ.le
    have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    positivity
  have hn1 : (1 : ℝ) ≤ (n.natAbs : ℝ) := by
    have : 1 ≤ n.natAbs := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hn)
    exact_mod_cast this
  have habs : (n.natAbs : ℝ) = |(n : ℝ)| := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  have hlogn : Real.log (n.natAbs : ℝ) ≤ (w : ℝ) * (Real.log 2 + Cc / κ * Real.log 4) := by
    refine le_trans ?_ (log_two_AC_le hκ hCc hw)
    exact Real.log_le_log (by linarith) (by rw [habs]; exact hnA)
  refine (sum_bigPF_le hw hn).trans ?_
  rw [div_le_div_iff₀ (by positivity) hlw]
  calc Real.log (n.natAbs : ℝ) * Real.log ((w : ℝ) + 1)
      ≤ (w : ℝ) * (Real.log 2 + Cc / κ * Real.log 4) * Real.log ((w : ℝ) + 1) :=
        mul_le_mul_of_nonneg_right hlogn hlw.le
    _ ≤ ((w : ℝ) + 1) * (Real.log 2 + Cc / κ * Real.log 4) * Real.log ((w : ℝ) + 1) := by
        gcongr; linarith
    _ = _ := by ring

/-! ## Good shifts -/

/-- `y ∈ Y \ E_w`: `y ≠ 0` and `S_w(y) ≤ w^{-1/2}`. -/
theorem lx_good_shift {w : ℕ} {X : ℝ} {y : ℤ} (hy : y ∈ yWin (Xp w X) \ D.R15.Ew w X) :
    y ≠ 0 ∧ SwR (w : ℝ) y.natAbs ≤ 1 / Real.sqrt w := by
  obtain ⟨hyY, hyE⟩ := mem_sdiff.mp hy
  have hIoo : y ∈ Ioo (-(⌈Xp w X⌉₊ : ℤ)) ⌈Xp w X⌉₊ :=
    (mem_Ioo_ceil_iff _ y).mpr ((mem_yWin _ y).mp hyY)
  have hn : ¬ (y = 0 ∨ 1 / Real.sqrt w < SwR w y.natAbs) := fun h =>
    hyE (by unfold D.R15.Ew EwCont; exact mem_filter.mpr ⟨hIoo, h⟩)
  push_neg at hn
  exact hn

/-- `∑_{p ∈ bigPF w y} 1/p = S_w(y)`. -/
theorem sum_bigPF_eq_SwR (w : ℕ) (y : ℤ) :
    ∑ p ∈ bigPF w y, (1 : ℝ) / p = SwR (w : ℝ) y.natAbs := by
  unfold bigPF SwR
  congr 1
  ext p
  simp only [mem_filter]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, by exact_mod_cast h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, by exact_mod_cast h2⟩

/-! ## `LocalFactorsExc` -/

/-- The limit `w^{-1/2} + c/log(w+1) → 0` as `w → ∞`. -/
theorem ev_small (c δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, 1 / Real.sqrt n + c / Real.log ((n : ℝ) + 1) ≤ δ := by
  have h1 : Tendsto (fun n : ℕ => 1 / Real.sqrt n) atTop (nhds 0) := by
    have := (tendsto_inv_atTop_zero.comp
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
    simpa [Function.comp_def, one_div] using this
  have h2 : Tendsto (fun n : ℕ => c / Real.log ((n : ℝ) + 1)) atTop (nhds 0) := by
    have hlog : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 1)) atTop atTop :=
      Real.tendsto_log_atTop.comp
        (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    have := (tendsto_inv_atTop_zero.comp hlog).const_mul c
    simpa [Function.comp_def, div_eq_mul_inv] using this
  have h := h1.add h2
  rw [add_zero] at h
  exact (h.eventually (gt_mem_nhds hδ)).mono fun n hn => hn.le

open scoped Classical in
/-- **The exceptional set for one system (core of R8.5).** For `w ≥ 1`, `y ≠ 0` and a system
satisfying `TZForms` with `L ≤ L_max`: there is a set `E` of primes `> w` with
`∑_{p∈E} 1/p ≤ S_w(y) + L_max² K₁ / log(w+1)` (`K₁ = log 2 + (C/κ) log 4`), outside which every
sub-system of `≥ 2` forms has `|ω_p(V) − p^{−|V|}| ≤ (d+1)/p²`, for every choice of the wrap
integers `c` and of the sub-system `S`. -/
theorem exists_excSet {d L m : ℕ} {Lmax Cc κ : ℝ} (hκ : 0 < κ) (hCc : 0 ≤ Cc) {w : ℕ}
    (hw1 : 1 ≤ w) {y : ℤ} (hy0 : y ≠ 0) {Ntz : ℕ} {t : Fin m → ℤ} {M : Fin m → ℕ}
    {P : Fin L → MvPolynomial (Fin m) ℤ} (hP : TZForms d (Apar κ w ^ Cc) Ntz t M P)
    (hL : (L : ℝ) ≤ Lmax) (b r : ℕ) (u : ℤ) (jj : Fin L → ℕ) :
    ∃ E : Finset ℕ, (∀ p ∈ E, p.Prime ∧ w < p) ∧
      ∑ p ∈ E, (1 : ℝ) / p ≤ SwR (w : ℝ) y.natAbs +
        max Lmax 0 ^ 2 * (Real.log 2 + Cc / κ * Real.log 4) / Real.log ((w : ℝ) + 1) ∧
      ∀ (c : Fin L → ℤ) (S : Finset (Fin L × Bool)) (p : ℕ), p.Prime → w < p → p ∉ E →
        ∀ V : Finset S, 2 ≤ V.card →
          |omegaSys w b r y u Ntz P jj c S p V - (1 / (p : ℝ)) ^ V.card| ≤
            ((d : ℝ) + 1) / (p : ℝ) ^ 2 := by
  set K₁ : ℝ := Real.log 2 + Cc / κ * Real.log 4 with hK₁
  have hK₁0 : 0 ≤ K₁ := by
    have : 0 ≤ Cc / κ := div_nonneg hCc hκ.le
    have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    positivity
  -- the chosen non-constant coefficients
  let nn : Fin L → Fin L → ℤ := fun i i' =>
    if h : i ≠ i' then (P i - P i').coeff (Classical.choose (hP.nonconst i i' h)) else 1
  have hnn0 : ∀ i i', nn i i' ≠ 0 := by
    intro i i'
    simp only [nn]
    split_ifs with h
    · exact (Classical.choose_spec (hP.nonconst i i' h)).2
    · exact one_ne_zero
  have hnnA : ∀ i i', i ≠ i' → |(nn i i' : ℝ)| ≤ 2 * Apar κ w ^ Cc := by
    intro i i' h
    simp only [nn, dif_pos h]
    set s := Classical.choose (hP.nonconst i i' h)
    have hs0 : s ≠ 0 := (Classical.choose_spec (hP.nonconst i i' h)).1
    rw [MvPolynomial.coeff_sub]
    push_cast
    calc |((P i).coeff s : ℝ) - ((P i').coeff s : ℝ)|
        ≤ |((P i).coeff s : ℝ)| + |((P i').coeff s : ℝ)| := abs_sub _ _
      _ ≤ Apar κ w ^ Cc + Apar κ w ^ Cc := add_le_add (hP.coeff i s hs0) (hP.coeff i' s hs0)
      _ = _ := by ring
  set Epairs : Finset ℕ := ((univ : Finset (Fin L × Fin L)).filter fun ii => ii.1 ≠ ii.2).biUnion
    fun ii => bigPF w (nn ii.1 ii.2) with hEpairs
  set E : Finset ℕ := bigPF w y ∪ Epairs with hE
  refine ⟨E, ?_, ?_, ?_⟩
  · intro p hp
    rcases mem_union.mp hp with h | h
    · exact ⟨(mem_bigPF.mp h).1, (mem_bigPF.mp h).2.2.2⟩
    · obtain ⟨ii, -, h'⟩ := mem_biUnion.mp h
      exact ⟨(mem_bigPF.mp h').1, (mem_bigPF.mp h').2.2.2⟩
  · -- the size of the exceptional set
    have hf : ∀ p : ℕ, (0 : ℝ) ≤ 1 / p := fun p => by positivity
    have hpairs : ∑ p ∈ Epairs, (1 : ℝ) / p ≤ max Lmax 0 ^ 2 * K₁ / Real.log ((w : ℝ) + 1) := by
      have hlw : 0 < Real.log ((w : ℝ) + 1) := by
        have : (1 : ℝ) ≤ w := by exact_mod_cast hw1
        exact Real.log_pos (by linarith)
      refine (sum_biUnion_le' _ _ _ hf).trans ?_
      calc ∑ ii ∈ (univ : Finset (Fin L × Fin L)).filter (fun ii => ii.1 ≠ ii.2),
            ∑ p ∈ bigPF w (nn ii.1 ii.2), (1 : ℝ) / p
          ≤ ∑ _ii ∈ (univ : Finset (Fin L × Fin L)).filter (fun ii => ii.1 ≠ ii.2),
              K₁ / Real.log ((w : ℝ) + 1) := by
            refine sum_le_sum fun ii hii => ?_
            have hne : ii.1 ≠ ii.2 := (mem_filter.mp hii).2
            exact sum_bigPF_coeff_le hκ hCc hw1 (hnn0 _ _) (hnnA _ _ hne)
        _ ≤ ∑ _ii ∈ (univ : Finset (Fin L × Fin L)), K₁ / Real.log ((w : ℝ) + 1) :=
            sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
        _ = (L : ℝ) ^ 2 * (K₁ / Real.log ((w : ℝ) + 1)) := by
            rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
            push_cast; ring
        _ ≤ max Lmax 0 ^ 2 * (K₁ / Real.log ((w : ℝ) + 1)) := by
            gcongr
            exact hL.trans (le_max_left _ _)
        _ = _ := by ring
    calc ∑ p ∈ E, (1 : ℝ) / p ≤ ∑ p ∈ bigPF w y, (1 : ℝ) / p + ∑ p ∈ Epairs, (1 : ℝ) / p :=
          sum_union_le' _ _ _ hf
      _ ≤ _ := by
          rw [sum_bigPF_eq_SwR]
          exact add_le_add le_rfl hpairs
  · -- the defect bound off `E`
    intro c S p hp hwp hpE V hV
    have hpy : ¬ (p : ℤ) ∣ y := by
      intro hdvd
      apply hpE
      apply mem_union_left
      rw [mem_bigPF]
      refine ⟨hp, ?_, Int.natAbs_ne_zero.mpr hy0, hwp⟩
      exact Int.natCast_dvd.mp hdvd
    have hcoef : ∀ i i' : Fin L, i ≠ i' →
        ∃ s : Fin m →₀ ℕ, s ≠ 0 ∧ ¬ (p : ℤ) ∣ (P i - P i').coeff s := by
      intro i i' h
      refine ⟨Classical.choose (hP.nonconst i i' h),
        (Classical.choose_spec (hP.nonconst i i' h)).1, ?_⟩
      intro hdvd
      apply hpE
      apply mem_union_right
      rw [hEpairs, mem_biUnion]
      refine ⟨(i, i'), mem_filter.mpr ⟨mem_univ _, h⟩, ?_⟩
      rw [mem_bigPF]
      have hn0 := hnn0 i i'
      have hval : nn i i' = (P i - P i').coeff (Classical.choose (hP.nonconst i i' h)) := by
        simp only [nn, dif_pos h]
      refine ⟨hp, ?_, Int.natAbs_ne_zero.mpr hn0, hwp⟩
      rw [hval]
      exact Int.natCast_dvd.mp hdvd
    exact omegaSys_defect_le hP.deg hp hwp hpy hcoef V hV

/-- **`LocalFactorsExc` (R8.5-exc), PROVED** for `κ > 0`, `C ≥ 0`, `w → ∞`, with `K = d + 1`. -/
theorem localFactorsExc_of {d : ℕ} {η Lmax Cc κ : ℝ} (hκ : 0 < κ) (hCc : 0 ≤ Cc)
    {w : ℝ → ℕ} (hw : Tendsto w atTop atTop) : LocalFactorsExc d η Lmax Cc κ w := by
  refine ⟨(d : ℝ) + 1, fun δ hδ => ?_⟩
  have hsmall := hw.eventually
    (ev_small (max Lmax 0 ^ 2 * (Real.log 2 + Cc / κ * Real.log 4)) δ hδ)
  filter_upwards [hsmall, hw.eventually_ge_atTop 1] with X hsX hw1
  intro H b r hv y hy u Ntz L m jj t M I P hsys S c
  obtain ⟨hy0, hSy⟩ := lx_good_shift hy
  obtain ⟨E, hEp, hEs, hEd⟩ := exists_excSet hκ hCc hw1 hy0 hsys.hP hsys.hL b r u jj
  refine ⟨E, hEp, ?_, fun p hp hwp hpE V hV => hEd c S p hp hwp hpE V hV⟩
  calc ∑ p ∈ E, (1 : ℝ) / p ≤ _ := hEs
    _ ≤ 1 / Real.sqrt (w X) + max Lmax 0 ^ 2 * (Real.log 2 + Cc / κ * Real.log 4) /
          Real.log ((w X : ℝ) + 1) := by linarith
    _ ≤ δ := hsX

/-- **`LocalFactors` (R8.5), PROVED** (the structural fields from `R8b_Local`, the exceptional
field from `localFactorsExc_of`). -/
theorem localFactors_of' {d : ℕ} {η Lmax Cc κ : ℝ} (hκ : 0 < κ) (hCc : 0 ≤ Cc)
    {w : ℝ → ℕ} (hw : Tendsto w atTop atTop) : LocalFactors d η Lmax Cc κ w :=
  localFactors_of (localFactorsExc_of hκ hCc hw)

end H4P.HL.E.R8b
