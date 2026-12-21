import DigitSums.H1.D1220.Q12912.PeelStage

open DigitSums.H1.EndBlock DigitSums.H1.StructDecomp
namespace Q12409
open Finset

/-! ## The remainder `C'` of a peel stage is again cubic modulo `q` (Q13049)

If `p` is coprime to `q`, then `C' = (Q - F0 - ∑ AA_j BB_j) / p` is, modulo `q`, the cubic
`p⁻¹ · (Q - F0 - ∑ AA_j BB_j)`; so `C'` is a `ZMod q`-valued cubic polynomial function of the
digit residues (in particular `D⁴ C' = 0` modulo `q`), and re-enters the digit-bias theorems
at modulus `q` after lifting its coefficients to `ℤ`. -/

section Closure
variable {q n : ℕ}

lemma IsCubicZMod.add' {f g : (Fin n → ZMod q) → ZMod q} (hf : IsCubicZMod f)
    (hg : IsCubicZMod g) : IsCubicZMod (fun x => f x + g x) := by
  obtain ⟨c0, a, B, C, hf⟩ := hf
  obtain ⟨d0, b, M, D, hg⟩ := hg
  refine ⟨c0 + d0, fun i => a i + b i, fun i j => B i j + M i j,
    fun i j k => C i j k + D i j k, fun x => ?_⟩
  dsimp only
  rw [hf x, hg x]
  simp only [add_mul, Finset.sum_add_distrib]
  ring

lemma IsCubicZMod.smul' (c : ZMod q) {f : (Fin n → ZMod q) → ZMod q} (hf : IsCubicZMod f) :
    IsCubicZMod (fun x => c * f x) := by
  obtain ⟨c0, a, B, C, hf⟩ := hf
  refine ⟨c * c0, fun i => c * a i, fun i j => c * B i j, fun i j k => c * C i j k, fun x => ?_⟩
  dsimp only
  rw [hf x]
  simp only [mul_add, Finset.mul_sum, mul_assoc]

lemma IsCubicZMod.sum' {R : ℕ} {f : Fin R → (Fin n → ZMod q) → ZMod q}
    (h : ∀ j, IsCubicZMod (f j)) : IsCubicZMod (fun x => ∑ j, f j x) := by
  classical
  have key : ∀ s : Finset (Fin R), IsCubicZMod (fun x => ∑ j ∈ s, f j x) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨0, 0, 0, 0, fun x => by simp⟩
    | insert a s ha ih =>
      have := IsCubicZMod.add' (h a) ih
      simpa [Finset.sum_insert ha] using this
  simpa using key Finset.univ

lemma isCubicZMod_of_quad {f : (Fin n → ZMod q) → ZMod q} (hf : IsQuadZMod f) :
    IsCubicZMod f := by
  obtain ⟨c0, a, B, h⟩ := hf
  exact ⟨c0, a, B, 0, fun x => by simp [h x]⟩

lemma isCubicZMod_cubQ (A3 : Fin n → Fin n → Fin n → ZMod q) (A2 : Fin n → Fin n → ZMod q)
    (A1 : Fin n → ZMod q) (A0 : ZMod q) : IsCubicZMod (cubQ A3 A2 A1 A0) :=
  ⟨A0, A1, A2, A3, fun x => by simp only [cubQ]; ring⟩

lemma IsLinZ.toZMod {f : (Fin n → ℤ) → ℤ} (hf : IsLinZ f) :
    ∃ g : (Fin n → ZMod q) → ZMod q, IsLinZMod g ∧
      ∀ z : Fin n → ℤ, ((f z : ℤ) : ZMod q) = g (fun s => (z s : ZMod q)) := by
  obtain ⟨c0, a, h⟩ := hf
  refine ⟨fun y => (c0 : ZMod q) + ∑ i, (a i : ZMod q) * y i,
    ⟨(c0 : ZMod q), fun i => (a i : ZMod q), fun y => rfl⟩, fun z => ?_⟩
  rw [h]; push_cast; rfl

lemma IsQuadZ.toZMod {f : (Fin n → ℤ) → ℤ} (hf : IsQuadZ f) :
    ∃ g : (Fin n → ZMod q) → ZMod q, IsQuadZMod g ∧
      ∀ z : Fin n → ℤ, ((f z : ℤ) : ZMod q) = g (fun s => (z s : ZMod q)) := by
  obtain ⟨c0, a, B, h⟩ := hf
  refine ⟨fun y => (c0 : ZMod q) + (∑ i, (a i : ZMod q) * y i) +
      ∑ i, ∑ j, (B i j : ZMod q) * y i * y j,
    ⟨(c0 : ZMod q), fun i => (a i : ZMod q), fun i j => (B i j : ZMod q), fun y => rfl⟩,
    fun z => ?_⟩
  rw [h]; push_cast; rfl

/-- Lifting a `ZMod q` cubic back to an integer `cubQ`. -/
lemma exists_lift_cubic [NeZero q] {f : (Fin n → ZMod q) → ZMod q} (hf : IsCubicZMod f) :
    ∃ (A3 : Fin n → Fin n → Fin n → ℤ) (A2 : Fin n → Fin n → ℤ) (A1 : Fin n → ℤ) (A0 : ℤ),
      ∀ z : Fin n → ℤ, ((cubQ A3 A2 A1 A0 z : ℤ) : ZMod q) = f (fun s => (z s : ZMod q)) := by
  obtain ⟨c0, a, B, C, h⟩ := hf
  refine ⟨fun i j k => ((C i j k).val : ℤ), fun i j => ((B i j).val : ℤ),
    fun i => ((a i).val : ℤ), (c0.val : ℤ), fun z => ?_⟩
  rw [cubQ_intCast, h]
  simp only [cubQ, Int.cast_natCast, ZMod.natCast_zmod_val]
  ring

end Closure

/-- **`C'` is cubic modulo `q`** (`p` coprime to `q`): from `Q = F0 + ∑ AA_j BB_j + p C'` with
`Q` an integer cubic, `F0, BB_j` integer quadratics, `AA_j` integer linear forms, the function
`z ↦ C'(z) mod q` is a `ZMod q` cubic polynomial function of `z mod q`. -/
theorem peel_remainder_cubic {p q n R : ℕ} [NeZero q] (hpq : Nat.Coprime p q)
    (A3 : Fin n → Fin n → Fin n → ℤ) (A2 : Fin n → Fin n → ℤ) (A1 : Fin n → ℤ) (A0 : ℤ)
    (F0 : (Fin n → ℤ) → ℤ) (AA BB : Fin R → (Fin n → ℤ) → ℤ) (C' : (Fin n → ℤ) → ℤ)
    (hF0 : IsQuadZ F0) (hAA : ∀ j, IsLinZ (AA j)) (hBB : ∀ j, IsQuadZ (BB j))
    (hid : ∀ z, cubQ A3 A2 A1 A0 z = F0 z + ∑ j, AA j z * BB j z + (p : ℤ) * C' z) :
    ∃ Cq : (Fin n → ZMod q) → ZMod q, IsCubicZMod Cq ∧
      ∀ z : Fin n → ℤ, ((C' z : ℤ) : ZMod q) = Cq (fun s => (z s : ZMod q)) := by
  classical
  obtain ⟨F0q, hF0q, hF0e⟩ := hF0.toZMod (q := q)
  choose Aq hAq hAe using fun j => (hAA j).toZMod (q := q)
  choose Bq hBq hBe using fun j => (hBB j).toZMod (q := q)
  let Gq : (Fin n → ZMod q) → ZMod q := fun y =>
    cubQ (fun s t u => (A3 s t u : ZMod q)) (fun s t => (A2 s t : ZMod q))
      (fun s => (A1 s : ZMod q)) (A0 : ZMod q) y + (-1 : ZMod q) * F0q y +
    (-1 : ZMod q) * ∑ j, Aq j y * Bq j y
  have hG : IsCubicZMod Gq := by
    refine IsCubicZMod.add' (IsCubicZMod.add' (isCubicZMod_cubQ _ _ _ _)
      (IsCubicZMod.smul' _ (isCubicZMod_of_quad hF0q))) (IsCubicZMod.smul' _ ?_)
    exact IsCubicZMod.sum' (fun j => isCubicZMod_lin_mul_quad (hAq j) (hBq j))
  have hpq' : (p : ZMod q) * (p : ZMod q)⁻¹ = 1 := ZMod.coe_mul_inv_eq_one p hpq
  refine ⟨fun y => (p : ZMod q)⁻¹ * Gq y, IsCubicZMod.smul' _ hG, fun z => ?_⟩
  have h1 : (((cubQ A3 A2 A1 A0 z : ℤ)) : ZMod q) = ((F0 z + ∑ j, AA j z * BB j z +
      (p : ℤ) * C' z : ℤ) : ZMod q) := by rw [hid z]
  rw [cubQ_intCast] at h1
  push_cast at h1
  simp only [hF0e z, hAe, hBe] at h1
  have h2 : (p : ZMod q) * ((C' z : ℤ) : ZMod q) = Gq (fun s => (z s : ZMod q)) := by
    simp only [Gq]
    linear_combination (-1 : ZMod q) * h1
  calc ((C' z : ℤ) : ZMod q)
      = (p : ZMod q)⁻¹ * ((p : ZMod q) * ((C' z : ℤ) : ZMod q)) := by
        rw [← mul_assoc, mul_comm _ (p : ZMod q), hpq', one_mul]
    _ = _ := by rw [h2]

/-- **Stage with cubic remainder.** `digit_cubic_peel_stage` for `r = p q` with `p` coprime to
`q`, with the extra output: the remainder `C'` agrees modulo `q` with an integer cubic
`cubQ A3' A2' A1' A0'`, so the phase `e(C'(x)/q)` is the phase of an integer cubic polynomial at
modulus `q` (re-entry into `digit_cubic_bias_to_schmidt_lin_comp` / `digit_cubic_peel_stage`
at modulus `q`). -/
theorem digit_cubic_peel_stage_cubic {p q n b : ℕ} [Fact p.Prime] [NeZero q] (hr : p * q ≠ 0)
    (hpq : Nat.Coprime p q) (hrb : p * q ≤ b)
    (A3 : Fin n → Fin n → Fin n → ℤ) (A2 : Fin n → Fin n → ℤ) (A1 : Fin n → ℤ) (A0 : ℤ)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hbias : δ * (b : ℝ) ^ n ≤
      ‖∑ x : Fin n → Fin b, ee (((cubQ A3 A2 A1 A0 (dv x) : ℤ) : ℝ) / ((p * q : ℕ) : ℝ))‖)
    (R₁ R₂ a : ℕ)
    (hR₁ : ((1 - ((p * q : ℕ) : ℝ) * (1 / (b : ℝ)) ^ 4) +
      ((p * q : ℕ) : ℝ) * (1 / (b : ℝ)) ^ 4 * (1 - (1 / (b : ℝ)) ^ 4)) ^ (R₁ + 1) ≤ δ ^ 4 / 2)
    (hR₂ : (1 - (1 / (b : ℝ)) ^ 2) ^ (R₂ + 1) ≤ δ ^ 4 / 2 * ((p : ℝ) ^ R₁)⁻¹ / 2)
    (ha : ((p : ℝ) ^ a)⁻¹ ≤ δ ^ 4 / 2 * ((p : ℝ) ^ R₁)⁻¹ / 2 * ((p : ℝ) ^ R₂)⁻¹) :
    ∃ (R : ℕ) (F0 : (Fin n → ℤ) → ℤ) (AA BB : Fin R → (Fin n → ℤ) → ℤ)
      (C' : (Fin n → ℤ) → ℤ), R ≤ 9 * (a + 1) ∧ IsQuadZ F0 ∧ (∀ j, IsLinZ (AA j)) ∧
      (∀ j, IsQuadZ (BB j)) ∧
      (∀ z, cubQ A3 A2 A1 A0 z = F0 z + ∑ j, AA j z * BB j z + (p : ℤ) * C' z) ∧
      (∃ (A3' : Fin n → Fin n → Fin n → ℤ) (A2' : Fin n → Fin n → ℤ) (A1' : Fin n → ℤ) (A0' : ℤ),
        ∀ z : Fin n → ℤ, ((C' z : ℤ) : ZMod q) = ((cubQ A3' A2' A1' A0' z : ℤ) : ZMod q)) ∧
      ∀ x : Fin n → Fin b,
        (ZMod.stdAddChar ((cubQ A3 A2 A1 A0 (dv x) : ℤ) : ZMod (p * q)) : ℂ) =
          (ZMod.stdAddChar ((C' (dv x) : ℤ) : ZMod q) : ℂ) *
          ∑ s : Fin R → ZMod (p * q), ∑ t : Fin R → ZMod (p * q),
            ((((p * q : ℕ) : ℂ) ^ R)⁻¹ * ∏ j, (ZMod.stdAddChar (-(s j * t j)) : ℂ)) *
              ZMod.stdAddChar (((F0 (dv x) : ℤ) : ZMod (p * q)) +
                ∑ j, (s j * ((AA j (dv x) : ℤ) : ZMod (p * q)) +
                  t j * ((BB j (dv x) : ℤ) : ZMod (p * q)))) := by
  haveI : NeZero (p * q) := ⟨hr⟩
  obtain ⟨R, F0, AA, BB, C', hR, hF0, hAA, hBB, hid, hexp⟩ :=
    digit_cubic_peel_stage hr hrb A3 A2 A1 A0 δ hδ hbias R₁ R₂ a hR₁ hR₂ ha
  obtain ⟨Cq, hCq, hCe⟩ := peel_remainder_cubic hpq A3 A2 A1 A0 F0 AA BB C' hF0 hAA hBB hid
  obtain ⟨A3', A2', A1', A0', hl⟩ := exists_lift_cubic hCq
  exact ⟨R, F0, AA, BB, C', hR, hF0, hAA, hBB, hid,
    ⟨A3', A2', A1', A0', fun z => by rw [hl z, hCe z]⟩, hexp⟩

end Q12409

#print axioms Q12409.peel_remainder_cubic
#print axioms Q12409.digit_cubic_peel_stage_cubic
#print axioms Q12409.exists_lift_cubic
