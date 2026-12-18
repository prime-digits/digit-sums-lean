import Mathlib
import DigitSums.H1.RedMPBCc

/-!
# `prop:both`, B-17: the class sums of the six pieces

Uniform (over the admissible multiplier classes) bounds for the square sums of mode sums that
`side_generic` asks for: `j ≠ 0` on both sides (`jne0_class`), the zero modes with one zero
outer lift (`z0_class`), and the zero modes with both lifts nonzero (`b16_zeroMode_X/Y`).
-/

open Finset
open scoped BigOperators ComplexConjugate

noncomputable section

namespace DigitSums.H1.RedM

namespace B17C

open B17 B16

lemma card_Icc_W (W : ℕ) : ((Icc (-(W : ℤ)) W).card : ℝ) = 2 * W + 1 := by
  rw [Int.card_Icc]
  have : ((W : ℤ) + 1 - -(W : ℤ)).toNat = 2 * W + 1 := by omega
  rw [this]; push_cast; ring

/-- `j ≠ 0`, the `X` side: the coefficient depends on `n`, the lift is `z`. -/
theorem classJ_X (q : ℕ) [NeZero q] (G : Finset ℕ) (hG : ∀ e ∈ G, e ∣ q)
    (hGpos : ∀ e ∈ G, 0 < e) (Y : Finset ℤ)
    (lo : ℤ) (H : ℕ) (hYI : ∀ y ∈ Y, lo ≤ y ∧ y ≤ lo + H) (hY : ∀ y ∈ Y, IsUnit (y : ZMod q))
    (cf : ℤ → ℤ → ℤ → ℂ) (hc : ∀ n y y', ‖cf n y y'‖ ≤ 1) (μ : ℕ)
    (hμ : ∀ e ∈ G, ∀ q' : ℕ, q = e * q' → ∀ r : ZMod q',
      (Y.filter (fun y : ℤ => ((y : ZMod q'))⁻¹ = r)).card ≤ μ)
    (W0 J0 T : ℕ) (hWq : W0 < q)
    (hτT : ∀ n : ℕ, 1 ≤ n → n ≤ J0 * W0 → 2 * n.divisors.card ≤ T) (τ0 : ℝ)
    (hτ0 : ∀ e ∈ G, ((q / e).divisors.card : ℝ) ≤ τ0) :
    ∑ r ∈ univ.filter (fun r : ZMod q => Nat.gcd r.val q ∈ G),
        ∑ t ∈ Icc (-(W0 : ℤ)) W0 ×ˢ Icc (-(W0 : ℤ)) W0 ×ˢ nz J0,
          ‖SXg q Y (cf t.2.1) r t.1 t.2.2‖ ^ 2
      ≤ (2 * W0 + 1) * (G.card * (μ : ℝ) ^ 2 * Y.card *
          (2 * q * ((T * (2 * (J0 * W0) / q + 1) : ℕ) : ℝ) * H * τ0
            + 2 * H * J0 * τ0 + 4 * q * J0)) := by
  have e1 : ∀ r : ZMod q, ∑ t ∈ Icc (-(W0 : ℤ)) W0 ×ˢ Icc (-(W0 : ℤ)) W0 ×ˢ nz J0,
      ‖SXg q Y (cf t.2.1) r t.1 t.2.2‖ ^ 2
      = ∑ n ∈ Icc (-(W0 : ℤ)) W0, ∑ z ∈ Icc (-(W0 : ℤ)) W0, ∑ j ∈ nz J0,
          ‖SXg q Y (cf n) r z j‖ ^ 2 := by
    intro r
    simp only [sum_product]
    rw [sum_comm]
  rw [sum_congr rfl (fun r _ => e1 r), sum_comm]
  calc _ ≤ ∑ _n ∈ Icc (-(W0 : ℤ)) W0, (G.card * (μ : ℝ) ^ 2 * Y.card *
          (2 * q * ((T * (2 * (J0 * W0) / q + 1) : ℕ) : ℝ) * H * τ0
            + 2 * H * J0 * τ0 + 4 * q * J0)) :=
        sum_le_sum fun n _ => jne0_class q G hG hGpos Y lo H hYI hY (cf n) (hc n) μ hμ W0 J0 T
          hWq hτT τ0 hτ0
    _ = _ := by rw [sum_const, nsmul_eq_mul, card_Icc_W]

/-- `j ≠ 0`, the `Y` side: the coefficient depends on `z`, the lift is `n`. -/
theorem classJ_Y (q : ℕ) [NeZero q] (G : Finset ℕ) (hG : ∀ e ∈ G, e ∣ q)
    (hGpos : ∀ e ∈ G, 0 < e) (Y : Finset ℤ)
    (lo : ℤ) (H : ℕ) (hYI : ∀ y ∈ Y, lo ≤ y ∧ y ≤ lo + H) (hY : ∀ y ∈ Y, IsUnit (y : ZMod q))
    (cf : ℤ → ℤ → ℤ → ℂ) (hc : ∀ n y y', ‖cf n y y'‖ ≤ 1) (μ : ℕ)
    (hμ : ∀ e ∈ G, ∀ q' : ℕ, q = e * q' → ∀ r : ZMod q',
      (Y.filter (fun y : ℤ => ((y : ZMod q'))⁻¹ = r)).card ≤ μ)
    (W0 J0 T : ℕ) (hWq : W0 < q)
    (hτT : ∀ n : ℕ, 1 ≤ n → n ≤ J0 * W0 → 2 * n.divisors.card ≤ T) (τ0 : ℝ)
    (hτ0 : ∀ e ∈ G, ((q / e).divisors.card : ℝ) ≤ τ0) :
    ∑ r ∈ univ.filter (fun r : ZMod q => Nat.gcd r.val q ∈ G),
        ∑ t ∈ Icc (-(W0 : ℤ)) W0 ×ˢ Icc (-(W0 : ℤ)) W0 ×ˢ nz J0,
          ‖SXg q Y (cf t.1) r t.2.1 t.2.2‖ ^ 2
      ≤ (2 * W0 + 1) * (G.card * (μ : ℝ) ^ 2 * Y.card *
          (2 * q * ((T * (2 * (J0 * W0) / q + 1) : ℕ) : ℝ) * H * τ0
            + 2 * H * J0 * τ0 + 4 * q * J0)) := by
  have e1 : ∀ r : ZMod q, ∑ t ∈ Icc (-(W0 : ℤ)) W0 ×ˢ Icc (-(W0 : ℤ)) W0 ×ˢ nz J0,
      ‖SXg q Y (cf t.1) r t.2.1 t.2.2‖ ^ 2
      = ∑ z ∈ Icc (-(W0 : ℤ)) W0, ∑ n ∈ Icc (-(W0 : ℤ)) W0, ∑ j ∈ nz J0,
          ‖SXg q Y (cf z) r n j‖ ^ 2 := by
    intro r
    simp only [sum_product]
  rw [sum_congr rfl (fun r _ => e1 r), sum_comm]
  calc _ ≤ ∑ _z ∈ Icc (-(W0 : ℤ)) W0, (G.card * (μ : ℝ) ^ 2 * Y.card *
          (2 * q * ((T * (2 * (J0 * W0) / q + 1) : ℕ) : ℝ) * H * τ0
            + 2 * H * J0 * τ0 + 4 * q * J0)) :=
        sum_le_sum fun z _ => jne0_class q G hG hGpos Y lo H hYI hY (cf z) (hc z) μ hμ W0 J0 T
          hWq hτT τ0 hτ0
    _ = _ := by rw [sum_const, nsmul_eq_mul, card_Icc_W]

/-- The zero modes with `n = 0`, `z ≠ 0` (`X` side), through `z0_class`. -/
theorem classZ_X (hW : WeilKloosterman) (q : ℕ) [NeZero q] (G : Finset ℕ)
    (hG : ∀ e ∈ G, e ∣ q) (hGpos : ∀ e ∈ G, 0 < e) (M M1 M2 : ℕ) (hM : 0 < M) (hqM : q ∣ M)
    (α : ℝ) (k : ℤ) (τM τq ℓ qlo : ℝ) (hqlo : 0 < qlo) (hℓ0 : 0 ≤ ℓ)
    (hτM : (M.divisors.card : ℝ) ≤ τM)
    (hb : ∀ e ∈ G, ((q / e).divisors.card : ℝ) ≤ τq ∧ Real.log ((q / e : ℕ) : ℝ) ≤ ℓ ∧
      qlo ≤ ((q / e : ℕ) : ℝ))
    (μ : ℕ) (hμ : ∀ e ∈ G, ∀ q' : ℕ, q = e * q' → ∀ r : ZMod q',
      ((cbox M M1 M2).filter (fun y : ℤ => ((y : ZMod q'))⁻¹ = r)).card ≤ μ) (W0 : ℕ) :
    ∑ r ∈ univ.filter (fun r : ZMod q => Nat.gcd r.val q ∈ G),
        ∑ t ∈ nz W0 ×ˢ ({0} : Finset ℤ) ×ˢ ({0} : Finset ℤ),
          ‖SXg q (cbox M M1 M2) (b11cX (fun _ => (1 : ℝ)) α k t.2.1) r t.1 t.2.2‖ ^ 2
      ≤ G.card * (2 * W0 * τq * (τq * (τM * τq * (3 + 2 * ℓ)) ^ 4 * ((M2 + 1 - M1 : ℕ) : ℝ) ^ 4
          / qlo + (τM * τq * (3 + 2 * ℓ)) ^ 2 * q * (μ * ((M2 + 1 - M1 : ℕ) : ℝ)))) := by
  have e1 : ∀ r : ZMod q, ∑ t ∈ nz W0 ×ˢ ({0} : Finset ℤ) ×ˢ ({0} : Finset ℤ),
      ‖SXg q (cbox M M1 M2) (b11cX (fun _ => (1 : ℝ)) α k t.2.1) r t.1 t.2.2‖ ^ 2
      = ∑ z ∈ nz W0, ‖SXg q (cbox M M1 M2)
          (fun x x' => ephase (α * k * ((0 : ℤ) : ℝ)) x * conj (ephase (α * k * ((0 : ℤ) : ℝ)) x')) r z 0‖ ^ 2 := by
    intro r
    simp only [sum_product, sum_singleton]
    refine sum_congr rfl fun z _ => ?_
    rw [SXg_congr _ _ _ (fun x _ x' _ => b11cX_ephase (fun _ => (1 : ℝ)) α k 0 x x' rfl rfl)]
  rw [sum_congr rfl (fun r _ => e1 r)]
  exact z0_class hW q G hG hGpos M M1 M2 hM hqM _ τM τq ℓ qlo hqlo hℓ0 hτM hb μ hμ (nz W0) W0
    (fun z hz => mem_nz.1 hz)

/-- The zero modes with `z = 0`, `n ≠ 0` (`Y` side), through `z0_class`. -/
theorem classZ_Y (hW : WeilKloosterman) (q : ℕ) [NeZero q] (G : Finset ℕ)
    (hG : ∀ e ∈ G, e ∣ q) (hGpos : ∀ e ∈ G, 0 < e) (M M1 M2 : ℕ) (hM : 0 < M) (hqM : q ∣ M)
    (α : ℝ) (k : ℤ) (τM τq ℓ qlo : ℝ) (hqlo : 0 < qlo) (hℓ0 : 0 ≤ ℓ)
    (hτM : (M.divisors.card : ℝ) ≤ τM)
    (hb : ∀ e ∈ G, ((q / e).divisors.card : ℝ) ≤ τq ∧ Real.log ((q / e : ℕ) : ℝ) ≤ ℓ ∧
      qlo ≤ ((q / e : ℕ) : ℝ))
    (μ : ℕ) (hμ : ∀ e ∈ G, ∀ q' : ℕ, q = e * q' → ∀ r : ZMod q',
      ((cbox M M1 M2).filter (fun y : ℤ => ((y : ZMod q'))⁻¹ = r)).card ≤ μ) (W0 : ℕ) :
    ∑ r ∈ univ.filter (fun r : ZMod q => Nat.gcd r.val q ∈ G),
        ∑ t ∈ ({0} : Finset ℤ) ×ˢ nz W0 ×ˢ ({0} : Finset ℤ),
          ‖SXg q (cbox M M1 M2) (b11cY (fun _ => (1 : ℝ)) α k t.1) r t.2.1 t.2.2‖ ^ 2
      ≤ G.card * (2 * W0 * τq * (τq * (τM * τq * (3 + 2 * ℓ)) ^ 4 * ((M2 + 1 - M1 : ℕ) : ℝ) ^ 4
          / qlo + (τM * τq * (3 + 2 * ℓ)) ^ 2 * q * (μ * ((M2 + 1 - M1 : ℕ) : ℝ)))) := by
  have e1 : ∀ r : ZMod q, ∑ t ∈ ({0} : Finset ℤ) ×ˢ nz W0 ×ˢ ({0} : Finset ℤ),
      ‖SXg q (cbox M M1 M2) (b11cY (fun _ => (1 : ℝ)) α k t.1) r t.2.1 t.2.2‖ ^ 2
      = ∑ n ∈ nz W0, ‖SXg q (cbox M M1 M2)
          (fun x x' => ephase (-(α * k * ((0 : ℤ) : ℝ))) x * conj (ephase (-(α * k * ((0 : ℤ) : ℝ))) x')) r n 0‖ ^ 2 := by
    intro r
    simp only [sum_product, sum_singleton]
    refine sum_congr rfl fun n _ => ?_
    rw [SXg_congr _ _ _ (fun x _ x' _ => b11cY_ephase (fun _ => (1 : ℝ)) α k 0 x x' rfl rfl)]
  rw [sum_congr rfl (fun r _ => e1 r)]
  exact z0_class hW q G hG hGpos M M1 M2 hM hqM _ τM τq ℓ qlo hqlo hℓ0 hτM hb μ hμ (nz W0) W0
    (fun z hz => mem_nz.1 hz)

lemma sum_gcd_one_eq_units (q : ℕ) [NeZero q] (f : ZMod q → ℝ) :
    ∑ r ∈ univ.filter (fun r : ZMod q => Nat.gcd r.val q ∈ ({1} : Finset ℕ)), f r
      = ∑ u : (ZMod q)ˣ, f u := by
  classical
  symm
  refine Finset.sum_bij (fun u _ => (u : ZMod q)) ?_ ?_ ?_ ?_
  · intro u _
    simp only [mem_filter, mem_univ, mem_singleton, true_and]
    exact ZMod.val_coe_unit_coprime u
  · intro u1 _ u2 _ h
    exact Units.ext h
  · intro r hr
    simp only [mem_filter, mem_univ, mem_singleton, true_and] at hr
    refine ⟨ZMod.unitOfCoprime r.val hr, mem_univ _, ?_⟩
    rw [ZMod.coe_unitOfCoprime, ZMod.natCast_zmod_val]
  · intro u _; rfl

/-- The `X`-side bound of `X = 1` multiplier class for the zero modes with both lifts nonzero
(`b16_zeroMode_X`). -/
theorem classB_X (hW : WeilKloosterman) : ∃ A0 : ℝ, ∀ (N α A Xr a : ℝ), 2 ≤ N → A0 ≤ a →
    Spec.heightAtLeast N α (a ^ 32) → a ^ 100 ≤ A → a ^ 100 ≤ Xr → N ≤ a * (A * Xr) →
    ∀ (Ks : Finset ℕ) (qk Mf : ℕ → ℕ) [∀ k, NeZero (qk k)],
    (∀ k ∈ Ks, 0 < Mf k ∧ qk k ∣ Mf k) →
    ∀ (M1 M2 : ℕ) (τM τq ℓ qlo qhi : ℝ), 0 < qlo → 0 ≤ ℓ → 0 ≤ τM → 0 ≤ τq →
    (∀ k ∈ Ks, ((Mf k).divisors.card : ℝ) ≤ τM ∧ ((qk k).divisors.card : ℝ) ≤ τq ∧
      Real.log (qk k) ≤ ℓ ∧ qlo ≤ qk k ∧ (qk k : ℝ) ≤ qhi) →
    ∀ (μ : ℕ), (∀ k ∈ Ks, ∀ r : ZMod (qk k),
      ((cbox (Mf k) M1 M2).filter (fun x : ℤ => ((x : ZMod (qk k)))⁻¹ = r)).card ≤ μ) →
    ∀ (W0 T0 : ℕ), (∀ pn ∈ Ks ×ˢ nz W0, ((pn.1 * pn.2.natAbs : ℕ) : ℝ) ≤ Xr) →
      (∀ m : ℕ, ((Ks ×ˢ nz W0).filter (fun pn => pn.1 * pn.2.natAbs = m)).card ≤ T0) →
    ∀ (D0 T : ℕ), 1 ≤ D0 → ((T * D0 : ℕ) : ℝ) ≤ a ^ 5 →
    ∑ k ∈ Ks, ∑ r ∈ univ.filter (fun r : ZMod (qk k) => Nat.gcd r.val (qk k) ∈ ({1} : Finset ℕ)),
        ∑ t ∈ nz W0 ×ˢ nz W0 ×ˢ ({0} : Finset ℤ),
          ‖SXg (qk k) (cbox (Mf k) M1 M2) (b11cX (fun _ => (1 : ℝ)) α (k : ℤ) t.2.1) r t.1 t.2.2‖ ^ 2
      ≤ 2 * W0 * τq / qlo *
        (((Ks ×ˢ nz W0).card : ℝ) *
            ((D0 : ℝ) ^ 2 * (τM * ((D0 : ℝ) ^ 2 / (2 * (a ^ 10 / A))
                + ((M2 + 1 - M1 : ℕ) : ℝ) / (T + 1) + 1)) ^ 4
              + τq * (τM * τq * (3 + 2 * ℓ)) ^ 4 * ((M2 + 1 - M1 : ℕ) : ℝ) ^ 4 / D0
              + (τM * τq * (3 + 2 * ℓ)) ^ 2 * qhi * (qhi * (μ * ((M2 + 1 - M1 : ℕ) : ℝ))))
          + a ^ 5 * T0 * (Xr / a ^ 10) * ((D0 : ℝ) ^ 2 * ((M2 + 1 - M1 : ℕ) : ℝ) ^ 4)) := by
  obtain ⟨A0, hA0⟩ := b16_zeroMode_X hW
  refine ⟨A0, ?_⟩
  intro N α A Xr a hN ha hH hA hX hAX Ks qk Mf _ hMf M1 M2 τM τq ℓ qlo qhi hqlo hℓ0 hτM0 hτq0
    hb μ hμ W0 T0 hPX hT0 D0 T hD0 hTD
  have h := hA0 N α A Xr a hN ha hH hA hX hAX Ks (nz W0) qk Mf hMf M1 M2 (fun _ => (1 : ℝ))
    (fun _ _ _ _ => rfl) τM τq ℓ qlo qhi hqlo hℓ0 hτM0 hτq0 hb μ hμ (nz W0) W0
    (fun z hz => mem_nz.1 hz) T0 hPX hT0 D0 T hD0 hTD
  refine le_trans (le_of_eq ?_) h
  refine sum_congr rfl fun k _ => ?_
  have e1 : ∀ r : ZMod (qk k), ∑ t ∈ nz W0 ×ˢ nz W0 ×ˢ ({0} : Finset ℤ),
      ‖SXg (qk k) (cbox (Mf k) M1 M2) (b11cX (fun _ => (1 : ℝ)) α (k : ℤ) t.2.1) r t.1 t.2.2‖ ^ 2
      = ∑ n ∈ nz W0, ∑ z ∈ nz W0,
          ‖SXg (qk k) (cbox (Mf k) M1 M2) (b11cX (fun _ => (1 : ℝ)) α (k : ℤ) n) r z 0‖ ^ 2 := by
    intro r
    simp only [sum_product, sum_singleton]
    rw [sum_comm]
  rw [sum_congr rfl (fun r _ => e1 r), sum_comm,
    sum_congr rfl (fun n _ => sum_gcd_one_eq_units (qk k) (fun r => ∑ z ∈ nz W0,
      ‖SXg (qk k) (cbox (Mf k) M1 M2) (b11cX (fun _ => (1 : ℝ)) α (k : ℤ) n) r z 0‖ ^ 2))]

/-- The `Y`-side bound (multiplier gcds powers of two) for the zero modes with both lifts nonzero:
`b16_class_reduce`, then `b16_zeroMode_Y` for each class `e`. -/
theorem classB_Y (hW : WeilKloosterman) : ∃ A0 : ℝ, ∀ (N α A Xr a : ℝ), 2 ≤ N → A0 ≤ a →
    Spec.heightAtLeast N α (a ^ 32) → a ^ 100 ≤ A → a ^ 100 ≤ Xr → N ≤ a * (A * Xr) →
    ∀ (Ks : Finset ℕ) (qk Mf : ℕ → ℕ) [∀ k, NeZero (qk k)],
    (∀ k ∈ Ks, 0 < Mf k ∧ qk k ∣ Mf k) →
    ∀ (M1 M2 : ℕ) (τM τq ℓ qlo qhi : ℝ), 0 < qlo → 0 ≤ ℓ → 0 ≤ τM → 0 ≤ τq → 0 ≤ qhi →
    ∀ (E : Finset ℕ), (∀ k ∈ Ks, twoG (qk k) ⊆ E) → (∀ e ∈ E, 0 < e) →
    (∀ e ∈ E, ∀ k ∈ Ks, e ∣ qk k → ((Mf k).divisors.card : ℝ) ≤ τM ∧
      ((max (qk k / e) 1).divisors.card : ℝ) ≤ τq ∧ Real.log ((max (qk k / e) 1 : ℕ) : ℝ) ≤ ℓ ∧
      qlo ≤ ((max (qk k / e) 1 : ℕ) : ℝ) ∧ ((max (qk k / e) 1 : ℕ) : ℝ) ≤ qhi) →
    ∀ (μ : ℕ), (∀ e ∈ E, ∀ k ∈ Ks, e ∣ qk k → ∀ r : ZMod (max (qk k / e) 1),
      ((cbox (Mf k) M1 M2).filter (fun x : ℤ => ((x : ZMod (max (qk k / e) 1)))⁻¹ = r)).card
        ≤ μ) →
    ∀ (W0 T0 : ℕ), (∀ pn ∈ Ks ×ˢ nz W0, ((pn.1 * pn.2.natAbs : ℕ) : ℝ) ≤ Xr) →
      (∀ m : ℕ, ((Ks ×ˢ nz W0).filter (fun pn => pn.1 * pn.2.natAbs = m)).card ≤ T0) →
    ∀ (D0 T : ℕ), 1 ≤ D0 → ((T * D0 : ℕ) : ℝ) ≤ a ^ 5 →
    ∑ k ∈ Ks, ∑ r ∈ univ.filter (fun r : ZMod (qk k) => Nat.gcd r.val (qk k) ∈ twoG (qk k)),
        ∑ t ∈ nz W0 ×ˢ nz W0 ×ˢ ({0} : Finset ℤ),
          ‖SXg (qk k) (cbox (Mf k) M1 M2) (b11cY (fun _ => (1 : ℝ)) α (k : ℤ) t.1) r t.2.1 t.2.2‖ ^ 2
      ≤ E.card * (2 * W0 * τq / qlo *
        (((Ks ×ˢ nz W0).card : ℝ) *
            ((D0 : ℝ) ^ 2 * (τM * ((D0 : ℝ) ^ 2 / (2 * (a ^ 10 / A))
                + ((M2 + 1 - M1 : ℕ) : ℝ) / (T + 1) + 1)) ^ 4
              + τq * (τM * τq * (3 + 2 * ℓ)) ^ 4 * ((M2 + 1 - M1 : ℕ) : ℝ) ^ 4 / D0
              + (τM * τq * (3 + 2 * ℓ)) ^ 2 * qhi * (qhi * (μ * ((M2 + 1 - M1 : ℕ) : ℝ))))
          + a ^ 5 * T0 * (Xr / a ^ 10) * ((D0 : ℝ) ^ 2 * ((M2 + 1 - M1 : ℕ) : ℝ) ^ 4))) := by
  classical
  obtain ⟨A0, hA0⟩ := b16_zeroMode_Y hW
  refine ⟨A0, ?_⟩
  intro N α A Xr a hN ha hH hA hX hAX Ks qk Mf _ hMf M1 M2 τM τq ℓ qlo qhi hqlo hℓ0 hτM0 hτq0 hqhi
    E hE hEpos hb μ hμ W0 T0 hPX hT0 D0 T hD0 hTD
  have e1 : ∀ k ∈ Ks, ∀ r : ZMod (qk k), ∑ t ∈ nz W0 ×ˢ nz W0 ×ˢ ({0} : Finset ℤ),
      ‖SXg (qk k) (cbox (Mf k) M1 M2) (b11cY (fun _ => (1 : ℝ)) α (k : ℤ) t.1) r t.2.1 t.2.2‖ ^ 2
      = ∑ o ∈ nz W0, ∑ l ∈ nz W0,
          ‖SXg (qk k) (cbox (Mf k) M1 M2) (b11cY (fun _ => (1 : ℝ)) α (k : ℤ) o) r l 0‖ ^ 2 := by
    intro k _ r
    simp only [sum_product, sum_singleton]
  rw [sum_congr rfl (fun k hk => sum_congr rfl (fun r _ => e1 k hk r))]
  refine (b16_class_reduce Ks qk (fun k => cbox (Mf k) M1 M2)
    (fun k hk y hy => cbox_unit (Mf k) M1 M2 (hMf k hk).2 y hy)
    (fun k o => b11cY (fun _ => (1 : ℝ)) α (k : ℤ) o) (nz W0) (nz W0) E hE).trans ?_
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun e he => ?_
  have he0 := hEpos e he
  set Pe := Ks.filter (fun k => e ∣ qk k) with hPe
  have hqf : ∀ k ∈ Pe, max (qk k / e) 1 = qk k / e := by
    intro k hk
    have hd := (mem_filter.1 hk).2
    have hq0 : 0 < qk k := Nat.pos_of_ne_zero (NeZero.ne _)
    exact max_eq_left ((Nat.le_div_iff_mul_le he0).2 (by rw [one_mul]; exact Nat.le_of_dvd hq0 hd))
  have hMf' : ∀ k ∈ Pe, 0 < Mf k ∧ max (qk k / e) 1 ∣ Mf k := by
    intro k hk
    have hkK := (mem_filter.1 hk).1
    refine ⟨(hMf k hkK).1, ?_⟩
    rw [hqf k hk]
    exact (Nat.div_dvd_of_dvd (mem_filter.1 hk).2).trans (hMf k hkK).2
  have hsubP : Pe ×ˢ nz W0 ⊆ Ks ×ˢ nz W0 := product_subset_product_left (filter_subset _ _)
  have h := hA0 N α A Xr a hN ha hH hA hX hAX Pe (nz W0) (fun k => max (qk k / e) 1) Mf hMf'
    M1 M2 (fun _ => (1 : ℝ)) (fun _ _ _ _ => rfl) τM τq ℓ qlo qhi hqlo hℓ0 hτM0 hτq0
    (fun k hk => hb e he k (mem_filter.1 hk).1 (mem_filter.1 hk).2) μ
    (fun k hk => hμ e he k (mem_filter.1 hk).1 (mem_filter.1 hk).2) (redL e (nz W0)) W0
    (redL_prop e he0 (nz W0) W0 (fun z hz => mem_nz.1 hz)) T0
    (fun pn hpn => hPX pn (hsubP hpn))
    (fun m => le_trans (card_le_card (filter_subset_filter _ hsubP)) (hT0 m)) D0 T hD0 hTD
  refine h.trans ?_
  · have hc : ((Pe ×ˢ nz W0).card : ℝ) ≤ ((Ks ×ˢ nz W0).card : ℝ) := by
      exact_mod_cast card_le_card hsubP
    have hX1 : 0 ≤ (D0 : ℝ) ^ 2 * (τM * ((D0 : ℝ) ^ 2 / (2 * (a ^ 10 / A))
                + ((M2 + 1 - M1 : ℕ) : ℝ) / (T + 1) + 1)) ^ 4
              + τq * (τM * τq * (3 + 2 * ℓ)) ^ 4 * ((M2 + 1 - M1 : ℕ) : ℝ) ^ 4 / D0
              + (τM * τq * (3 + 2 * ℓ)) ^ 2 * qhi * (qhi * (μ * ((M2 + 1 - M1 : ℕ) : ℝ))) := by
      positivity
    have hpre : 0 ≤ 2 * W0 * τq / qlo := by positivity
    gcongr
end B17C

end DigitSums.H1.RedM
#print axioms DigitSums.H1.RedM.B17C.classB_Y
#print axioms DigitSums.H1.RedM.B17C.classJ_Y
#print axioms DigitSums.H1.RedM.B17C.main_split
#print axioms DigitSums.H1.RedM.B17C.b11_apply
