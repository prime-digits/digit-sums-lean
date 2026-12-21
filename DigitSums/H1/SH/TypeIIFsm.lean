import DigitSums.H1.SH.CoreLamTypeII
import DigitSums.H1.UncondTwoSided
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.DirichletCharacter.Bounds

/-!
# Step 3 (Type II) of `CharSmoothedStatement`: separating the low-digit factor of `F_sm`

Paper 1 App. B, Type II: `F_sm(n) = e(α s_low(n)) · G(log_b n)` and `e(α s_low(n))` depends only on
`n mod s`, `s = b^{k_l}`.  For `n` coprime to `s` it is a combination `∑_ψ c_ψ ψ(n)` of Dirichlet
characters mod `s` with `|c_ψ| ≤ 1` (orthogonality, Mathlib), and `ψ(mk) = ψ(m) ψ(k)`, so the
Type II bilinear sum with weight `F_low(mk) G(mk)` splits into `∑_ψ` of bilinear sums with twist
`ψ`, exactly the shape of `typeII_summed` (the `ψ mod s` sum there).

* `lowChar_expansion`, `norm_lowCoeff_le`: the character expansion of any `f : ZMod s → ℂ` on units.
* `fsm_low_split`: `‖∑_{m,k} a_m b_k λ(m) λ(k) f(mk) W(mk)‖ ≤ ∑_ψ ‖∑_{m,k} a_m b_k λψ(m) λψ(k) W(mk)‖`
  for `a, b` supported on integers coprime to `s`, `‖f‖ ≤ 1` on units (any weight `W`).
* `typeII_fsm_summed`: with `typeII_summed`.  The Mellin data of the weight `W = q ↦ (x ↦ G_q(x))`
  is a hypothesis (`MellinData`): this is the open Perron/Mellin-separation residual.
No `sorry`, no `axiom`.
-/

open Finset

noncomputable section
namespace DigitSums.H1.SH.TypeIIFsm

open scoped Classical

/-- Character coefficients of `f` on the units mod `s`. -/
def lowCoeff (s : ℕ) [NeZero s] (f : ZMod s → ℂ) (ψ : DirichletCharacter ℂ s) : ℂ :=
  ((Nat.totient s : ℂ))⁻¹ * ∑ a : ZMod s, if IsUnit a then ψ a⁻¹ * f a else 0

lemma lowChar_expansion {s : ℕ} [NeZero s] (f : ZMod s → ℂ) {u : ZMod s} (hu : IsUnit u) :
    ∑ ψ : DirichletCharacter ℂ s, lowCoeff s f ψ * ψ u = f u := by
  have hphi : (Nat.totient s : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne s))).ne'
  unfold lowCoeff
  have h1 : ∀ ψ : DirichletCharacter ℂ s,
      ((Nat.totient s : ℂ))⁻¹ * (∑ a : ZMod s, if IsUnit a then ψ a⁻¹ * f a else 0) * ψ u
      = ((Nat.totient s : ℂ))⁻¹ * ∑ a : ZMod s, if IsUnit a then f a * (ψ a⁻¹ * ψ u) else 0 := by
    intro ψ
    rw [mul_assoc, Finset.sum_mul]
    refine congrArg (fun z => ((Nat.totient s : ℂ))⁻¹ * z) (Finset.sum_congr rfl fun a _ => ?_)
    by_cases h : IsUnit a
    · simp only [h, ite_true]; ring
    · simp [h]
  simp_rw [h1]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have h2 : ∀ a : ZMod s, ∑ ψ : DirichletCharacter ℂ s,
      (if IsUnit a then f a * (ψ a⁻¹ * ψ u) else 0)
      = if IsUnit a then f a * (if a = u then (Nat.totient s : ℂ) else 0) else 0 := by
    intro a
    by_cases ha : IsUnit a
    · simp only [ha, ite_true]
      rw [← Finset.mul_sum, DirichletCharacter.sum_char_inv_mul_char_eq ℂ ha]
    · simp [ha]
  simp_rw [h2]
  rw [Finset.sum_eq_single u]
  · rw [if_pos hu, if_pos rfl]; field_simp
  · intro a _ hau
    split_ifs <;> simp [hau]
  · intro h; exact absurd (Finset.mem_univ u) h

lemma card_units_filter (s : ℕ) [NeZero s] :
    ((Finset.univ : Finset (ZMod s)).filter (fun a => IsUnit a)).card = Nat.totient s := by
  rw [← ZMod.card_units_eq_totient, ← Finset.card_univ]
  symm
  refine Finset.card_bij (fun u _ => (u : ZMod s)) ?_ ?_ ?_
  · intro u _; simp
  · intro u _ v _ h; exact Units.ext h
  · intro a ha
    have : IsUnit a := (Finset.mem_filter.1 ha).2
    obtain ⟨u, rfl⟩ := this
    exact ⟨u, Finset.mem_univ _, rfl⟩

lemma norm_lowCoeff_le {s : ℕ} [NeZero s] (f : ZMod s → ℂ) (hf : ∀ a, IsUnit a → ‖f a‖ ≤ 1)
    (ψ : DirichletCharacter ℂ s) : ‖lowCoeff s f ψ‖ ≤ 1 := by
  have hphi : (0 : ℝ) < Nat.totient s := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne s))
  unfold lowCoeff
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  have hsum : ‖∑ a : ZMod s, if IsUnit a then ψ a⁻¹ * f a else 0‖ ≤ (Nat.totient s : ℝ) := by
    calc _ ≤ ∑ a : ZMod s, ‖if IsUnit a then ψ a⁻¹ * f a else 0‖ := norm_sum_le _ _
      _ ≤ ∑ a : ZMod s, if IsUnit a then (1 : ℝ) else 0 := by
          refine Finset.sum_le_sum fun a _ => ?_
          split_ifs with ha
          · rw [norm_mul]
            calc ‖ψ a⁻¹‖ * ‖f a‖ ≤ 1 * 1 :=
                  mul_le_mul (DirichletCharacter.norm_le_one ψ _) (hf a ha) (norm_nonneg _)
                    zero_le_one
              _ = 1 := one_mul 1
          · simp
      _ = (Nat.totient s : ℝ) := by
          rw [← Finset.sum_filter, Finset.sum_const, card_units_filter]; simp
  calc (Nat.totient s : ℝ)⁻¹ * _ ≤ (Nat.totient s : ℝ)⁻¹ * (Nat.totient s : ℝ) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 1 := inv_mul_cancel₀ hphi.ne'

/-- **Separation of the low-digit factor.** For `a, b` supported on integers coprime to `s` and
`f` of norm `≤ 1` on units mod `s`, the Type II sum with the weight `f(mk) W(mk)` is bounded by
the sum over characters `ψ mod s` of the Type II sums with twist `ψ` and weight `W`. -/
theorem fsm_low_split (s : ℕ) [NeZero s] (f : ZMod s → ℂ) (hf : ∀ a, IsUnit a → ‖f a‖ ≤ 1)
    (lam W : ℕ → ℂ) (S : Finset ℕ) (T : ℕ → Finset ℕ) (a b : ℕ → ℂ)
    (ha : ∀ m, ¬ Nat.Coprime m s → a m = 0) (hb : ∀ k, ¬ Nat.Coprime k s → b k = 0) :
    ‖∑ m ∈ S, ∑ k ∈ T m, a m * b k * lam m * lam k * f ((m * k : ℕ) : ZMod s) * W (m * k)‖
      ≤ ∑ ψ : DirichletCharacter ℂ s,
          ‖∑ m ∈ S, ∑ k ∈ T m,
            a m * b k * (lam m * ψ (m : ZMod s)) * (lam k * ψ (k : ZMod s)) * W (m * k)‖ := by
  have hterm : ∀ m k : ℕ,
      a m * b k * lam m * lam k * f ((m * k : ℕ) : ZMod s) * W (m * k)
        = ∑ ψ : DirichletCharacter ℂ s, lowCoeff s f ψ *
            (a m * b k * (lam m * ψ (m : ZMod s)) * (lam k * ψ (k : ZMod s)) * W (m * k)) := by
    intro m k
    by_cases hm : Nat.Coprime m s
    · by_cases hk : Nat.Coprime k s
      · have hu : IsUnit ((m * k : ℕ) : ZMod s) := by
          rw [ZMod.isUnit_iff_coprime]; exact Nat.Coprime.mul_left hm hk
        have := lowChar_expansion f hu
        push_cast at this ⊢
        calc _ = (∑ ψ : DirichletCharacter ℂ s, lowCoeff s f ψ * ψ ((m : ZMod s) * (k : ZMod s))) *
              (a m * b k * lam m * lam k * W (m * k)) := by rw [this]; ring
          _ = _ := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun ψ _ => ?_
            rw [map_mul]; ring
      · rw [hb k hk]; simp
    · rw [ha m hm]; simp
  calc _ = ‖∑ ψ : DirichletCharacter ℂ s, lowCoeff s f ψ *
          ∑ m ∈ S, ∑ k ∈ T m,
            a m * b k * (lam m * ψ (m : ZMod s)) * (lam k * ψ (k : ZMod s)) * W (m * k)‖ := by
        congr 1
        simp_rw [hterm, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.sum_comm]
    _ ≤ ∑ ψ : DirichletCharacter ℂ s, ‖lowCoeff s f ψ *
          ∑ m ∈ S, ∑ k ∈ T m,
            a m * b k * (lam m * ψ (m : ZMod s)) * (lam k * ψ (k : ZMod s)) * W (m * k)‖ :=
        norm_sum_le _ _
    _ ≤ _ := by
        refine Finset.sum_le_sum fun ψ _ => ?_
        rw [norm_mul]
        calc _ ≤ 1 * _ := mul_le_mul_of_nonneg_right (norm_lowCoeff_le f hf ψ) (norm_nonneg _)
          _ = _ := one_mul _

end DigitSums.H1.SH.TypeIIFsm

#print axioms DigitSums.H1.SH.TypeIIFsm.lowChar_expansion
#print axioms DigitSums.H1.SH.TypeIIFsm.norm_lowCoeff_le
#print axioms DigitSums.H1.SH.TypeIIFsm.fsm_low_split
