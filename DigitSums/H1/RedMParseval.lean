import Mathlib

/-!
# (B4) of `prop:both`: the Parseval core of the nonzero-mode mean square

Source: `/tmp/final/P1.tex`, proof of `prop:both`, paragraph "Nonzero modes", ll. 2160–2166:
"For each `D = x̄' - x̄ mod q₁` put `d = (D, q₁)`. For `b` a unit, `d = (z, q₁)`, so in opening
the absolute square one must justify fixing `D`: for each `b, z` it is unique. … The products
`jz'` are nonzero of size `≺ WL/d ≍ R`, with divisor multiplicity. Parseval costs `≺ R` times the
number of pairs in the class … Before normalization the cost per divisor is
`≺ d² R A²/d = q₁A²`."

We prove the exact finite inequality behind this paragraph. With `ψ` the standard additive
character of `ZMod q`, a pair weight `C r D` (the total weight of pairs `(x, x')` with
`x̄ = r`, `x̄' - x̄ = D`) and the mode sum `S(b, z, j) = Σ_r C(r, z b⁻¹) ψ(j b r)`
(`b` a unit, so `D = z b⁻¹` is unique, as the text says),

`Σ_{b unit} Σ_{z∈Z} Σ_{j∈J} |S(b,z,j)|² ≤ q · Σ_D (D,q) · M_D · Σ_r |C(r,D)|²`,

where `M_D` bounds the number of `(z, j) ∈ Z × J` with `z ∈ (ZMod q)ˣ·D` and `jz ≡ tD (mod q)`,
for every `t`. This replaces the text's Cauchy over classes `x̄ mod d` (cost `d`) and the `d`
lifts of `b` (cost `d`) by one count: a frequency `t = jb` is hit by at most `(D,q)·M_D` triples
`(b, z, j)`; the cost `q·(D,q)` equals the text's `d² R`.

Rigor: proved in Lean (standard axioms).
-/

open Finset
open scoped BigOperators ComplexConjugate

noncomputable section

namespace DigitSums.H1.RedM

variable {q : ℕ} [NeZero q]

/-- The standard additive character `ψ(t) = e(t/q)` on `ZMod q`. -/
abbrev psi (q : ℕ) [NeZero q] : AddChar (ZMod q) ℂ := ZMod.stdAddChar

/-- Finite Fourier transform `f̂(t) = Σ_r f(r) ψ(t r)`. -/
def fhat (f : ZMod q → ℂ) (t : ZMod q) : ℂ := ∑ r, f r * psi q (t * r)

lemma psi_mul_conj (t r s : ZMod q) :
    psi q (t * r) * conj (psi q (t * s)) = psi q (t * (r - s)) := by
  rw [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul]
  congr 1; ring

lemma sum_psi (u : ZMod q) : ∑ t : ZMod q, psi q (t * u) = if u = 0 then (q : ℂ) else 0 := by
  rw [AddChar.sum_mulShift u (ZMod.isPrimitive_stdAddChar q)]
  split_ifs <;> simp [ZMod.card]

lemma normSq_fhat (f : ZMod q → ℂ) (t : ZMod q) :
    ((‖fhat f t‖ ^ 2 : ℝ) : ℂ) = ∑ r, ∑ s, f r * conj (f s) * psi q (t * (r - s)) := by
  have h : ((‖fhat f t‖ ^ 2 : ℝ) : ℂ) = fhat f t * conj (fhat f t) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [h, fhat, map_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun s _ => ?_))
  rw [map_mul (starRingEnd ℂ), ← psi_mul_conj]; ring

/-- Parseval on `ZMod q`: `Σ_t |f̂(t)|² = q Σ_r |f(r)|²`. -/
theorem parseval (f : ZMod q → ℂ) :
    ∑ t, ‖fhat f t‖ ^ 2 = (q : ℝ) * ∑ r, ‖f r‖ ^ 2 := by
  apply Complex.ofReal_injective
  push_cast
  simp_rw [← Complex.ofReal_pow, normSq_fhat]
  rw [Finset.sum_comm]
  have : ∀ r, ∑ t : ZMod q, ∑ s, f r * conj (f s) * psi q (t * (r - s))
      = (q : ℂ) * (((‖f r‖ ^ 2 : ℝ)) : ℂ) := by
    intro r
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, sum_psi, sub_eq_zero]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
  simp_rw [this, ← Finset.mul_sum]

/-- Weighted Parseval: if `0 ≤ w t ≤ W` then `Σ_t w(t)|f̂(t)|² ≤ W q Σ_r |f(r)|²`. -/
theorem weighted_parseval (f : ZMod q → ℂ) (w : ZMod q → ℝ) (W : ℝ)
    (_hw0 : ∀ t, 0 ≤ w t) (hwW : ∀ t, w t ≤ W) :
    ∑ t, w t * ‖fhat f t‖ ^ 2 ≤ W * ((q : ℝ) * ∑ r, ‖f r‖ ^ 2) := by
  rw [← parseval, Finset.mul_sum]
  exact Finset.sum_le_sum (fun t _ => mul_le_mul_of_nonneg_right (hwW t) (by positivity))

/-- The annihilator of `D` in `ZMod q` has `gcd(D, q)` elements; we only need `≤`. -/
lemma card_annihilator_le (D : ZMod q) :
    (Finset.univ.filter (fun c : ZMod q => c * D = 0)).card ≤ Nat.gcd D.val q := by
  set g := Nat.gcd D.val q with hg
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_right _ hq
  set m := q / g with hm
  have hm0 : 0 < m := Nat.div_pos (Nat.gcd_le_right _ hq) hg0
  have hqm : q = m * g := (Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)).symm
  have hcop : Nat.Coprime m (D.val / g) := by
    have := Nat.coprime_div_gcd_div_gcd (m := q) (n := D.val) (by rw [Nat.gcd_comm]; exact hg0)
    rw [Nat.gcd_comm] at this
    simpa [hm, hg] using this
  have hdvd : ∀ c : ZMod q, c * D = 0 → m ∣ c.val := by
    intro c hc
    have h1 : ((c.val * D.val : ℕ) : ZMod q) = 0 := by
      push_cast; simpa [ZMod.natCast_val, ZMod.cast_id'] using hc
    rw [ZMod.natCast_eq_zero_iff] at h1
    have hDg : D.val = (D.val / g) * g := (Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)).symm
    have h1' : m * g ∣ c.val * (D.val / g) * g := by
      rw [← hqm, mul_assoc, ← hDg]; exact h1
    have h2 : m ∣ c.val * (D.val / g) := Nat.dvd_of_mul_dvd_mul_right hg0 h1'
    exact hcop.dvd_of_dvd_mul_right h2
  calc (Finset.univ.filter (fun c : ZMod q => c * D = 0)).card
      ≤ (Finset.range g).card := by
        apply Finset.card_le_card_of_injOn (fun c => c.val / m)
        · intro c hc
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hc
          simp only [Finset.coe_range, Set.mem_Iio]
          have hlt := ZMod.val_lt c
          rw [Nat.div_lt_iff_lt_mul hm0]
          exact lt_of_lt_of_eq hlt (by rw [hqm, mul_comm])
        · intro c1 hc1 c2 hc2 h
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hc1 hc2
          have e1 := Nat.div_mul_cancel (hdvd c1 hc1)
          have e2 := Nat.div_mul_cancel (hdvd c2 hc2)
          apply ZMod.val_injective
          simp only at h
          rw [← e1, ← e2, h]
    _ = g := Finset.card_range g

/-- The solutions `b` of `b D = z` number at most `gcd(D, q)`. -/
lemma card_solutions_le (D z : ZMod q) :
    (Finset.univ.filter (fun b : ZMod q => b * D = z)).card ≤ Nat.gcd D.val q := by
  by_cases hne : (Finset.univ.filter (fun b : ZMod q => b * D = z)).Nonempty
  · obtain ⟨b0, hb0⟩ := hne
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb0
    refine le_trans ?_ (card_annihilator_le D)
    apply Finset.card_le_card_of_injOn (fun b => b - b0)
    · intro b hb
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hb ⊢
      rw [sub_mul, hb, hb0, sub_self]
    · intro b1 _ b2 _ h
      simpa using h
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne]; simp

/-- The mode sum of (B4): `S(b, z, j) = Σ_r C(r, z b⁻¹) ψ(j b r)`. -/
def modeSum (C : ZMod q → ZMod q → ℂ) (b : (ZMod q)ˣ) (z j : ℤ) : ℂ :=
  ∑ r, C r ((z : ZMod q) * ((b⁻¹ : (ZMod q)ˣ) : ZMod q)) * psi q ((j : ZMod q) * b * r)

/-- The pairs `(z, j)` that can reach frequency `t` at difference `D`. -/
def reach (Z J : Finset ℤ) (D t : ZMod q) : Finset (ℤ × ℤ) :=
  (Z ×ˢ J).filter (fun p => (∃ b : (ZMod q)ˣ, (p.1 : ZMod q) = b * D) ∧
    ((p.2 * p.1 : ℤ) : ZMod q) = t * D)

/-- **(B4) core** (`prop:both`, ll. 2160–2166). For pair weights `C` and finite sets `Z, J` of
integers, if every frequency `t` at difference `D` is reached by at most `M D` pairs `(z, j)`,
then `Σ_{b unit} Σ_{z∈Z} Σ_{j∈J} |S(b,z,j)|² ≤ q Σ_D (D,q) M_D Σ_r |C(r,D)|²`.

Rigor: proved in Lean (standard axioms). -/
theorem modeSum_mean_square (C : ZMod q → ZMod q → ℂ) (Z J : Finset ℤ) (M : ZMod q → ℝ)
    (hM : ∀ D t, ((reach Z J D t).card : ℝ) ≤ M D) :
    ∑ b : (ZMod q)ˣ, ∑ z ∈ Z, ∑ j ∈ J, ‖modeSum C b z j‖ ^ 2
      ≤ (q : ℝ) * ∑ D, (Nat.gcd D.val q : ℝ) * M D * ∑ r, ‖C r D‖ ^ 2 := by
  classical
  -- Step 1: insert the unique difference `D = z b⁻¹`.
  have step1 : ∀ (b : (ZMod q)ˣ) (z j : ℤ), ‖modeSum C b z j‖ ^ 2 =
      ∑ D : ZMod q, if (z : ZMod q) = b * D then ‖fhat (fun r => C r D) ((j : ZMod q) * b)‖ ^ 2
        else 0 := by
    intro b z j
    have hD : ∀ D : ZMod q, ((z : ZMod q) = b * D ↔ D = (z : ZMod q) * ((b⁻¹ : (ZMod q)ˣ) : ZMod q)) := by
      intro D
      constructor
      · intro h; rw [h, mul_comm (b : ZMod q) D, mul_assoc, Units.mul_inv, mul_one]
      · intro h; rw [h, mul_comm, mul_assoc, Units.inv_mul, mul_one]
    simp_rw [hD]
    rw [Finset.sum_ite_eq' Finset.univ, if_pos (Finset.mem_univ _)]
    rfl
  -- Step 2: group by frequency `t = j b`.
  have step2 : ∀ D : ZMod q,
      ∑ b : (ZMod q)ˣ, ∑ z ∈ Z, ∑ j ∈ J,
        (if (z : ZMod q) = b * D then ‖fhat (fun r => C r D) ((j : ZMod q) * b)‖ ^ 2 else 0)
      = ∑ t : ZMod q, (∑ b : (ZMod q)ˣ, ∑ z ∈ Z, ∑ j ∈ J,
          (if (z : ZMod q) = b * D ∧ (j : ZMod q) * b = t then (1 : ℝ) else 0))
          * ‖fhat (fun r => C r D) t‖ ^ 2 := by
    intro D
    have hpt : ∀ (b : (ZMod q)ˣ) (z j : ℤ),
        (if (z : ZMod q) = b * D then ‖fhat (fun r => C r D) ((j : ZMod q) * b)‖ ^ 2 else 0)
        = ∑ t : ZMod q, (if (z : ZMod q) = b * D ∧ (j : ZMod q) * b = t then (1 : ℝ) else 0)
            * ‖fhat (fun r => C r D) t‖ ^ 2 := by
      intro b z j
      by_cases hz : (z : ZMod q) = b * D
      · simp only [hz, true_and, if_true, ite_mul, one_mul, zero_mul]
        rw [Finset.sum_ite_eq Finset.univ, if_pos (Finset.mem_univ _)]
      · simp [hz]
    simp_rw [hpt, Finset.sum_mul]
    calc ∑ b : (ZMod q)ˣ, ∑ z ∈ Z, ∑ j ∈ J, ∑ t : ZMod q,
          (if (z : ZMod q) = b * D ∧ (j : ZMod q) * b = t then (1 : ℝ) else 0)
            * ‖fhat (fun r => C r D) t‖ ^ 2
        = ∑ b : (ZMod q)ˣ, ∑ z ∈ Z, ∑ t : ZMod q, ∑ j ∈ J,
          (if (z : ZMod q) = b * D ∧ (j : ZMod q) * b = t then (1 : ℝ) else 0)
            * ‖fhat (fun r => C r D) t‖ ^ 2 :=
          Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun z _ => Finset.sum_comm))
      _ = ∑ b : (ZMod q)ˣ, ∑ t : ZMod q, ∑ z ∈ Z, ∑ j ∈ J,
          (if (z : ZMod q) = b * D ∧ (j : ZMod q) * b = t then (1 : ℝ) else 0)
            * ‖fhat (fun r => C r D) t‖ ^ 2 :=
          Finset.sum_congr rfl (fun b _ => Finset.sum_comm)
      _ = _ := Finset.sum_comm
  -- Step 3: bound the multiplicity of a frequency.
  have step3 : ∀ D t : ZMod q,
      (∑ b : (ZMod q)ˣ, ∑ z ∈ Z, ∑ j ∈ J,
          (if (z : ZMod q) = b * D ∧ (j : ZMod q) * b = t then (1 : ℝ) else 0))
        ≤ (Nat.gcd D.val q : ℝ) * M D := by
    intro D t
    rw [Finset.sum_comm]
    -- sum over (z,j) of #{b}
    have : ∀ z ∈ Z, (∑ b : (ZMod q)ˣ, ∑ j ∈ J,
          (if (z : ZMod q) = b * D ∧ (j : ZMod q) * b = t then (1 : ℝ) else 0))
        = ∑ j ∈ J, ∑ b : (ZMod q)ˣ,
          (if (z : ZMod q) = b * D ∧ (j : ZMod q) * b = t then (1 : ℝ) else 0) :=
      fun z _ => Finset.sum_comm
    rw [Finset.sum_congr rfl this, ← Finset.sum_product' (f := fun (z j : ℤ) => ∑ b : (ZMod q)ˣ,
          (if (z : ZMod q) = b * D ∧ (j : ZMod q) * b = t then (1 : ℝ) else 0))]
    have hpair : ∀ p ∈ Z ×ˢ J, (∑ b : (ZMod q)ˣ,
          (if (p.1 : ZMod q) = b * D ∧ (p.2 : ZMod q) * b = t then (1 : ℝ) else 0))
        ≤ if p ∈ reach Z J D t then (Nat.gcd D.val q : ℝ) else 0 := by
      intro p hp
      by_cases hr : p ∈ reach Z J D t
      · rw [if_pos hr]
        rw [Finset.sum_boole]
        have hsub : ((Finset.univ.filter (fun b : (ZMod q)ˣ =>
              (p.1 : ZMod q) = b * D ∧ (p.2 : ZMod q) * b = t)).card)
            ≤ (Finset.univ.filter (fun b : ZMod q => b * D = (p.1 : ZMod q))).card := by
          apply Finset.card_le_card_of_injOn (fun b : (ZMod q)ˣ => (b : ZMod q))
          · intro b hb
            simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hb ⊢
            exact hb.1.symm
          · intro b1 _ b2 _ h; exact Units.ext h
        exact_mod_cast hsub.trans (card_solutions_le D _)
      · rw [if_neg hr]
        apply le_of_eq
        apply Finset.sum_eq_zero
        intro b _
        rw [if_neg]
        rintro ⟨h1, h2⟩
        apply hr
        simp only [reach, Finset.mem_filter]
        refine ⟨hp, ⟨b, h1⟩, ?_⟩
        push_cast
        rw [h1, ← h2]; ring
    calc ∑ p ∈ Z ×ˢ J, (∑ b : (ZMod q)ˣ,
          (if (p.1 : ZMod q) = b * D ∧ (p.2 : ZMod q) * b = t then (1 : ℝ) else 0))
        ≤ ∑ p ∈ Z ×ˢ J, (if p ∈ reach Z J D t then (Nat.gcd D.val q : ℝ) else 0) :=
          Finset.sum_le_sum hpair
      _ = (Nat.gcd D.val q : ℝ) * (reach Z J D t).card := by
          rw [← Finset.sum_filter]
          have : (Z ×ˢ J).filter (fun p => p ∈ reach Z J D t) = reach Z J D t := by
            ext p; simp only [Finset.mem_filter, reach]; tauto
          rw [this, Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ (Nat.gcd D.val q : ℝ) * M D :=
          mul_le_mul_of_nonneg_left (hM D t) (by positivity)
  -- Assemble.
  calc ∑ b : (ZMod q)ˣ, ∑ z ∈ Z, ∑ j ∈ J, ‖modeSum C b z j‖ ^ 2
      = ∑ D : ZMod q, ∑ b : (ZMod q)ˣ, ∑ z ∈ Z, ∑ j ∈ J,
        (if (z : ZMod q) = b * D then ‖fhat (fun r => C r D) ((j : ZMod q) * b)‖ ^ 2
          else 0) := by
        simp_rw [step1]
        calc ∑ b : (ZMod q)ˣ, ∑ z ∈ Z, ∑ j ∈ J, ∑ D : ZMod q,
              (if (z : ZMod q) = b * D then ‖fhat (fun r => C r D) ((j : ZMod q) * b)‖ ^ 2
                else 0)
            = ∑ b : (ZMod q)ˣ, ∑ z ∈ Z, ∑ D : ZMod q, ∑ j ∈ J,
              (if (z : ZMod q) = b * D then ‖fhat (fun r => C r D) ((j : ZMod q) * b)‖ ^ 2
                else 0) :=
              Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun z _ => Finset.sum_comm))
          _ = ∑ b : (ZMod q)ˣ, ∑ D : ZMod q, ∑ z ∈ Z, ∑ j ∈ J,
              (if (z : ZMod q) = b * D then ‖fhat (fun r => C r D) ((j : ZMod q) * b)‖ ^ 2
                else 0) :=
              Finset.sum_congr rfl (fun b _ => Finset.sum_comm)
          _ = _ := Finset.sum_comm
    _ = ∑ D : ZMod q, ∑ t : ZMod q, (∑ b : (ZMod q)ˣ, ∑ z ∈ Z, ∑ j ∈ J,
          (if (z : ZMod q) = b * D ∧ (j : ZMod q) * b = t then (1 : ℝ) else 0))
          * ‖fhat (fun r => C r D) t‖ ^ 2 := Finset.sum_congr rfl (fun D _ => step2 D)
    _ ≤ ∑ D : ZMod q, ((Nat.gcd D.val q : ℝ) * M D) * ((q : ℝ) * ∑ r, ‖C r D‖ ^ 2) := by
        refine Finset.sum_le_sum (fun D _ => ?_)
        apply weighted_parseval
        · intro t; positivity
        · exact step3 D
    _ = (q : ℝ) * ∑ D, (Nat.gcd D.val q : ℝ) * M D * ∑ r, ‖C r D‖ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun D _ => ?_)
        ring

end DigitSums.H1.RedM
