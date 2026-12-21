import DigitSums.H1.D1220.Q12912.CompositeSchmidt

open DigitSums.H1.EndBlock DigitSums.H1.StructDecomp
namespace Q12409
open Finset

/-- **One peel stage (composite modulus `m = p q`).** If an integer-valued `Q` equals
`f0 + ∑_j A_j B_j + p C'` pointwise (integer lifts of the Schmidt decomposition mod `p`), then
`e(Q/m) = e(C'/q) · ∑_{s,t ∈ (ℤ/m)^R} c(s,t) e((f0 + ∑ (s_j A_j + t_j B_j))/m)`,
with `c(s,t) = m^{-R} ∏ ψ_m(-s_j t_j)`, `∑ ‖c‖ = m^R`. -/
theorem peel_stage {X : Type*} {m p q R : ℕ} [NeZero m] [NeZero q] (hm : m = p * q)
    (Q f0 C' : X → ℤ) (A B : Fin R → X → ℤ)
    (h : ∀ x, Q x = f0 x + ∑ j, A j x * B j x + (p : ℤ) * C' x) (x : X) :
    (ZMod.stdAddChar ((Q x : ℤ) : ZMod m) : ℂ) =
      (ZMod.stdAddChar ((C' x : ℤ) : ZMod q) : ℂ) *
      ∑ s : Fin R → ZMod m, ∑ t : Fin R → ZMod m,
        (((m : ℂ) ^ R)⁻¹ * ∏ j, (ZMod.stdAddChar (-(s j * t j)) : ℂ)) *
          ZMod.stdAddChar (((f0 x : ℤ) : ZMod m) +
            ∑ j, (s j * ((A j x : ℤ) : ZMod m) + t j * ((B j x : ℤ) : ZMod m))) := by
  have hp0 : (p : ℝ) ≠ 0 := by
    intro h0
    have : (m : ℝ) = 0 := by rw [hm]; push_cast; rw [h0, zero_mul]
    exact (NeZero.ne m) (by exact_mod_cast this)
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne q)
  have hsplit : ((Q x : ℤ) : ZMod m) = (((f0 x + ∑ j, A j x * B j x : ℤ)) : ZMod m) +
      (((p : ℤ) * C' x : ℤ) : ZMod m) := by
    rw [h x]; push_cast; ring
  have hpC : (ZMod.stdAddChar ((((p : ℤ) * C' x : ℤ)) : ZMod m) : ℂ) =
      (ZMod.stdAddChar ((C' x : ℤ) : ZMod q) : ℂ) := by
    rw [← ee_intCast_div m, ← ee_intCast_div q]
    have e : (((p : ℤ) * C' x : ℤ) : ℝ) / (m : ℝ) = ((C' x : ℤ) : ℝ) / (q : ℝ) := by
      rw [hm]; push_cast; field_simp
    rw [e]
  rw [hsplit, AddChar.map_add_eq_mul, hpC, mul_comm]
  congr 1
  have := Q12409M.schmidt_phase_expand_N (p := m) (X := X)
    (fun x => (((f0 x + ∑ j, A j x * B j x : ℤ)) : ZMod m))
    (fun x => ((f0 x : ℤ) : ZMod m))
    (fun j x => ((A j x : ℤ) : ZMod m)) (fun j x => ((B j x : ℤ) : ZMod m))
    (fun x => by push_cast; rfl) x
  exact this


/-- **Lifting a Schmidt decomposition mod `p` to an integer peel.** If `Q(dv x) mod p` equals
`f0 y + ∑ A_j y B_j y` with `y = x mod p`, there are integer lifts and an integer `C'` on digit
vectors with `Q(dv x) = f0~ + ∑ A~ B~ + p C'`. -/
theorem lift_schmidt_to_peel {p n b R : ℕ} [Fact p.Prime]
    (Qz : (Fin n → ℤ) → ℤ) (f0 : (Fin n → ZMod p) → ZMod p)
    (A B : Fin R → (Fin n → ZMod p) → ZMod p)
    (hQ : ∀ x : Fin n → Fin b, ((Qz (dv x) : ℤ) : ZMod p) =
      f0 (fun s => ((x s : ℕ) : ZMod p)) +
        ∑ j, A j (fun s => ((x s : ℕ) : ZMod p)) * B j (fun s => ((x s : ℕ) : ZMod p))) :
    ∃ (f0' C' : (Fin n → Fin b) → ℤ) (A' B' : Fin R → (Fin n → Fin b) → ℤ),
      ∀ x, Qz (dv x) = f0' x + ∑ j, A' j x * B' j x + (p : ℤ) * C' x := by
  classical
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let y : (Fin n → Fin b) → (Fin n → ZMod p) := fun x s => ((x s : ℕ) : ZMod p)
  let f0' : (Fin n → Fin b) → ℤ := fun x => ((f0 (y x)).val : ℤ)
  let A' : Fin R → (Fin n → Fin b) → ℤ := fun j x => ((A j (y x)).val : ℤ)
  let B' : Fin R → (Fin n → Fin b) → ℤ := fun j x => ((B j (y x)).val : ℤ)
  have hdiv : ∀ x, (p : ℤ) ∣ Qz (dv x) - (f0' x + ∑ j, A' j x * B' j x) := by
    intro x
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hQ x]
    simp [f0', A', B', y, ZMod.natCast_zmod_val]
  refine ⟨f0', fun x => (Qz (dv x) - (f0' x + ∑ j, A' j x * B' j x)) / p, A', B', fun x => ?_⟩
  have := Int.mul_ediv_cancel' (hdiv x)
  linarith


/-- Integer-coefficient linear / quadratic polynomial functions on `ℤ^n`. -/
def IsLinZ {n : ℕ} (f : (Fin n → ℤ) → ℤ) : Prop :=
  ∃ (c0 : ℤ) (a : Fin n → ℤ), ∀ z, f z = c0 + ∑ i, a i * z i

def IsQuadZ {n : ℕ} (f : (Fin n → ℤ) → ℤ) : Prop :=
  ∃ (c0 : ℤ) (a : Fin n → ℤ) (B : Fin n → Fin n → ℤ), ∀ z,
    f z = c0 + (∑ i, a i * z i) + ∑ i, ∑ j, B i j * z i * z j

lemma exists_lift_lin {p n : ℕ} [NeZero p] {f : (Fin n → ZMod p) → ZMod p} (hf : IsLinZMod f) :
    ∃ F : (Fin n → ℤ) → ℤ, IsLinZ F ∧ ∀ z : Fin n → ℤ,
      ((F z : ℤ) : ZMod p) = f (fun i => (z i : ZMod p)) := by
  obtain ⟨c0, a, h⟩ := hf
  refine ⟨fun z => (c0.val : ℤ) + ∑ i, (a i).val * z i, ⟨c0.val, fun i => (a i).val, fun z => rfl⟩,
    fun z => ?_⟩
  rw [h]; push_cast; simp [ZMod.natCast_zmod_val]

lemma exists_lift_quad {p n : ℕ} [NeZero p] {f : (Fin n → ZMod p) → ZMod p} (hf : IsQuadZMod f) :
    ∃ F : (Fin n → ℤ) → ℤ, IsQuadZ F ∧ ∀ z : Fin n → ℤ,
      ((F z : ℤ) : ZMod p) = f (fun i => (z i : ZMod p)) := by
  obtain ⟨c0, a, B, h⟩ := hf
  refine ⟨fun z => (c0.val : ℤ) + (∑ i, (a i).val * z i) + ∑ i, ∑ j, (B i j).val * z i * z j,
    ⟨c0.val, fun i => (a i).val, fun i j => (B i j).val, fun z => rfl⟩, fun z => ?_⟩
  rw [h]; push_cast; simp [ZMod.natCast_zmod_val]

/-- **Coefficient-level lift of a Schmidt decomposition mod `p` (what the next peel stage needs).**
The lifts `F0, A_j, B_j` are integer polynomials (quadratic, linear, quadratic), so the remainder
`C'` is `(Q - F0 - ∑ A_j B_j)/p`, evaluated on integer vectors. -/
theorem lift_schmidt_poly {p n R : ℕ} [Fact p.Prime]
    (Q : (Fin n → ℤ) → ℤ) (f0 : (Fin n → ZMod p) → ZMod p)
    (A B : Fin R → (Fin n → ZMod p) → ZMod p)
    (hf0 : IsQuadZMod f0) (hA : ∀ j, IsLinZMod (A j)) (hB : ∀ j, IsQuadZMod (B j))
    (hQ : ∀ z : Fin n → ℤ, ((Q z : ℤ) : ZMod p) = f0 (fun s => (z s : ZMod p)) +
      ∑ j, A j (fun s => (z s : ZMod p)) * B j (fun s => (z s : ZMod p))) :
    ∃ (F0 : (Fin n → ℤ) → ℤ) (AA BB : Fin R → (Fin n → ℤ) → ℤ),
      IsQuadZ F0 ∧ (∀ j, IsLinZ (AA j)) ∧ (∀ j, IsQuadZ (BB j)) ∧
      ∀ z, (p : ℤ) ∣ Q z - (F0 z + ∑ j, AA j z * BB j z) := by
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  obtain ⟨F0, hF0, hF0e⟩ := exists_lift_quad hf0
  choose AA hAA hAAe using fun j => exists_lift_lin (hA j)
  choose BB hBB hBBe using fun j => exists_lift_quad (hB j)
  refine ⟨F0, AA, BB, hF0, hAA, hBB, fun z => ?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  simp only [hF0e, hAAe, hBBe]
  rw [hQ z]; ring


lemma cubQ_intCast {p n : ℕ} (A3 : Fin n → Fin n → Fin n → ℤ) (A2 : Fin n → Fin n → ℤ)
    (A1 : Fin n → ℤ) (A0 : ℤ) (z : Fin n → ℤ) :
    ((cubQ A3 A2 A1 A0 z : ℤ) : ZMod p) =
      cubQ (fun s t u => (A3 s t u : ZMod p)) (fun s t => (A2 s t : ZMod p))
        (fun s => (A1 s : ZMod p)) (A0 : ZMod p) (fun s => (z s : ZMod p)) := by
  simp only [cubQ]; push_cast; rfl

/-- **One composite peel stage for a cubic digit polynomial** (`r = p q`, `p` prime, `r ≤ b`).
Digit bias `|E e(Q/r)| ≥ δ` gives integer polynomials `F0` (quadratic), `AA_j` (linear),
`BB_j` (quadratic), `R ≤ 9(a+1)`, and an integer `C'` with `Q = F0 + ∑ AA_j BB_j + p C'` on all
of `ℤ^n`; hence `e(Q(x)/r) = e(C'(x)/q) · ∑_{s,t} c(s,t) e((F0 + ∑ (s_j AA_j + t_j BB_j))/r)`
on every digit vector (mass `r^R`). -/
theorem digit_cubic_peel_stage {p q n b : ℕ} [Fact p.Prime] [NeZero q] (hr : p * q ≠ 0)
    (hrb : p * q ≤ b)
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
      ∀ x : Fin n → Fin b,
        (ZMod.stdAddChar ((cubQ A3 A2 A1 A0 (dv x) : ℤ) : ZMod (p * q)) : ℂ) =
          (ZMod.stdAddChar ((C' (dv x) : ℤ) : ZMod q) : ℂ) *
          ∑ s : Fin R → ZMod (p * q), ∑ t : Fin R → ZMod (p * q),
            ((((p * q : ℕ) : ℂ) ^ R)⁻¹ * ∏ j, (ZMod.stdAddChar (-(s j * t j)) : ℂ)) *
              ZMod.stdAddChar (((F0 (dv x) : ℤ) : ZMod (p * q)) +
                ∑ j, (s j * ((AA j (dv x) : ℤ) : ZMod (p * q)) +
                  t j * ((BB j (dv x) : ℤ) : ZMod (p * q)))) := by
  haveI : NeZero (p * q) := ⟨hr⟩
  obtain ⟨R, f0, A, B, hR, hf0, hA, hB, hQ⟩ := digit_cubic_bias_to_schmidt_lin_comp
    (dvd_mul_right p q) hrb A3 A2 A1 A0 δ hδ hbias R₁ R₂ a hR₁ hR₂ ha
  obtain ⟨F0, AA, BB, hF0, hAA, hBB, hdiv⟩ := lift_schmidt_poly (p := p)
    (cubQ A3 A2 A1 A0) f0 A B hf0 hA hB (fun z => by
      rw [cubQ_intCast]; exact hQ _)
  choose C' hC' using fun z => hdiv z
  have hid : ∀ z, cubQ A3 A2 A1 A0 z = F0 z + ∑ j, AA j z * BB j z + (p : ℤ) * C' z := by
    intro z; have := hC' z; linarith
  refine ⟨R, F0, AA, BB, C', hR, hF0, hAA, hBB, hid, fun x => ?_⟩
  exact peel_stage (m := p * q) rfl (fun x => cubQ A3 A2 A1 A0 x) (fun z => F0 z)
    (fun z => C' z) (fun j z => AA j z) (fun j z => BB j z) hid (dv x)

end Q12409
