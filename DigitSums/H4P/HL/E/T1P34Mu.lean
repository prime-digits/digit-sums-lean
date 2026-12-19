import DigitSums.H4P.HL.E.T1P34UDual
import DigitSums.H4P.HL.E.T1DensBox

/-!
# T1P34 (the mixed boxes `□^{m+D}(Q[T]^m, R(h)[-M,M])` for `μ`): [TZ18, Prop. 3.3] instances

`guMixed` : `|E_h ‖μ - 1‖^{2^{m+D}}_{□(Q[T]^m, R(h)[-M,M])}| ≤ 2^{2^{m+D}} ε` for any family `R`
(on any finite variable type) of nonzero polynomials of degree `≤ d - 1`, from `guForms_sub`.
Instances: `R = P` (`K' = 1`, `B1_bound`) and `R = (P(h), P(h'))` (`K' = 2`, `B2_bound`).
`AD_mul_AD` : the product of two averaged box duals is one averaged box dual on `□^{2D}`.
-/

open Finset MvPolynomial
open H4P.SpecHL H4P.HL2a H4P.HL H4P.HL.C3 H4P.HL.D.R15 H4P.HL.D.R8

namespace H4P.HL.E.T1Dens

open H4P.HL.E.R9f.CFZBox
open T1Core (aOf SOf hBox)

theorem append_eval_C {τ : Type*} {m D : ℕ} (Q : ℤ) (R' : Fin D → MvPolynomial τ ℤ)
    (h : τ → ℤ) :
    (fun i => eval h (Fin.append (fun _ : Fin m => C Q) R' i)) =
      Fin.append (fun _ : Fin m => Q) (fun i => eval h (R' i)) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp [Fin.append_left]
  · simp

theorem append_windows (m D T M : ℕ) :
    (fun i => Icc (Fin.append (fun _ : Fin m => (0 : ℤ)) (fun _ : Fin D => -(M : ℤ) - 1) i + 1)
      (Fin.append (fun _ : Fin m => (0 : ℤ)) (fun _ : Fin D => -(M : ℤ) - 1) i +
        Fin.append (fun _ : Fin m => T) (fun _ : Fin D => 2 * M + 1) i)) =
      Fin.append (fun _ : Fin m => Icc (1 : ℤ) T) (fun _ : Fin D => Icc (-(M : ℤ)) M) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp [Fin.append_left]
  · simp only [Fin.append_right]; push_cast; congr 1 <;> ring

set_option maxHeartbeats 800000 in
/-- **[TZ18, Prop. 3.3] for the mixed boxes.** -/
theorem guMixed {τ : Type*} [Fintype τ] [DecidableEq τ] {d : ℕ} {Lmax Cc : ℝ} {χ : ℝ → ℝ}
    {w : ℕ} {Rr : ℝ} {b r j : ℕ} {y u : ℤ} {Nt : ℕ} [NeZero Nt] {Hr AC ε : ℝ}
    (hM : MPt d Lmax Cc χ w Rr b r y u Nt Hr AC ε) (hj : j ≤ d) (hε : 0 ≤ ε) (hd : 1 ≤ d)
    {m D : ℕ} (Q : ℤ) (hQ : Q ≠ 0) (R' : Fin D → MvPolynomial τ ℤ) (T M : ℕ)
    (hσC : ((Fintype.card τ + 2 * (m + D) : ℕ) : ℝ) + 1 ≤ Cc)
    (hL : ((2 ^ (m + D) : ℕ) : ℝ) ≤ Lmax)
    (hT : Hr ≤ T ∧ T ≤ Nt) (hT1 : 1 ≤ T) (hMr : Hr ≤ M) (hM2 : 2 * M + 1 ≤ Nt) (hM1 : 1 ≤ M)
    (hNt : Hr ≤ Nt)
    (hne : ∀ i, R' i ≠ 0) (hdeg : ∀ i, (R' i).totalDegree ≤ d - 1)
    {B BR BS : ℝ} (hQB : |(Q : ℝ)| ≤ B) (hRB : ∀ i s, |((R' i).coeff s : ℝ)| ≤ B)
    (hDB : ((m + D : ℕ) : ℝ) * B ≤ AC) (hQR : |(Q : ℝ)| ≤ BR)
    (hRR : ∀ i, ∀ h ∈ boxS (fun _ : τ => (0 : ℤ)) (fun _ => M), |((eval h (R' i) : ℤ) : ℝ)| ≤ BR)
    (hTS : (T : ℝ) ≤ BS) (hMS : (M : ℝ) ≤ BS) (hrange : ((m + D : ℕ) : ℝ) * (BR * BS) ≤ AC * Nt) :
    |avg (boxS (fun _ : τ => (0 : ℤ)) (fun _ => M)) (fun h =>
        boxPow (Fin.append (fun _ : Fin m => Q) (fun i => eval h (R' i)))
          (Fin.append (fun _ : Fin m => Icc (1 : ℤ) T) (fun _ : Fin D => Icc (-(M : ℤ)) M))
          (fun z => mT χ w Rr (bJ b r j) y u Nt z - 1))| ≤ 2 ^ (2 ^ (m + D)) * ε := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans hQB
  have key := guForms_sub (τ := τ) (D := m + D) hM hj hε hd
    (Fin.append (fun _ : Fin m => C Q) R') (fun _ => 0) (fun _ => M)
    (Fin.append (fun _ : Fin m => (0 : ℤ)) (fun _ : Fin D => -(M : ℤ) - 1))
    (Fin.append (fun _ : Fin m => T) (fun _ : Fin D => 2 * M + 1))
    hσC hL (fun _ => ⟨hMr, by omega⟩)
    (fun i => by
      refine Fin.addCases (fun k => ?_) (fun k => ?_) i
      · simpa [Fin.append_left] using hT
      · simp only [Fin.append_right]
        refine ⟨?_, by exact_mod_cast hM2⟩
        push_cast; linarith [show (0 : ℝ) ≤ M from by positivity])
    (fun _ => hM1)
    (fun i => by
      refine Fin.addCases (fun k => ?_) (fun k => ?_) i
      · simpa [Fin.append_left] using hT1
      · simp only [Fin.append_right]; omega)
    hNt
    (fun i => by
      refine Fin.addCases (fun k => ?_) (fun k => ?_) i
      · simp only [Fin.append_left]; intro h0; exact hQ (C_injective _ _ (h0.trans C_0.symm))
      · simp only [Fin.append_right]; exact hne k)
    (fun i => by
      refine Fin.addCases (fun k => ?_) (fun k => ?_) i
      · simp only [Fin.append_left, totalDegree_C]; exact Nat.zero_le _
      · simp only [Fin.append_right]; exact hdeg k)
    hB0
    (fun i s => by
      refine Fin.addCases (fun k => ?_) (fun k => ?_) i
      · simp only [Fin.append_left, coeff_C]; split_ifs
        · exact hQB
        · simpa using hB0
      · simp only [Fin.append_right]; exact hRB k s)
    hDB (BR := BR) (BS := BS)
    (fun i h hh => by
      refine Fin.addCases (fun k => ?_) (fun k => ?_) i
      · simpa [Fin.append_left] using hQR
      · simp only [Fin.append_right]; exact hRR k h hh)
    (fun i p h1 h2 => by
      revert h1 h2
      refine Fin.addCases (fun k => ?_) (fun k => ?_) i
      · simp only [Fin.append_left, zero_add]
        intro h1 h2
        rw [abs_le]; constructor
        · have : (0 : ℝ) ≤ p := by exact_mod_cast (by omega : (0 : ℤ) ≤ p)
          have : (0 : ℝ) ≤ T := by positivity
          linarith
        · have : p ≤ (T : ℤ) := by omega
          have : (p : ℝ) ≤ T := by exact_mod_cast this
          linarith
      · simp only [Fin.append_right]
        intro h1 h2
        push_cast at h1 h2
        have : |p| ≤ (M : ℤ) := abs_le.2 ⟨by omega, by omega⟩
        have : |(p : ℝ)| ≤ M := by rw [← Int.cast_abs]; exact_mod_cast this
        linarith)
    hrange
  rw [append_windows] at key
  simp only [append_eval_C] at key
  exact key

theorem hBox_eq_boxS (s0 M : ℕ) : hBox s0 M = boxS (fun _ : Fin s0 => (0 : ℤ)) (fun _ => M) := by
  ext v; simp [hBox, mem_boxS, Fintype.mem_piFinset]

theorem SOf_eq (D M : ℕ) : SOf D M = fun _ : Fin D => Icc (-(M : ℤ)) M := rfl

/-- `|P_i(h)| ≤ d^{s} B M^{d-1}` on `[0, M]^{s}`. -/
theorem eval_box_le {τ : Type*} [Fintype τ] [DecidableEq τ] {d : ℕ} (R : MvPolynomial τ ℤ)
    (hdeg : R.totalDegree ≤ d - 1) {B : ℝ} (hB : ∀ s, |(R.coeff s : ℝ)| ≤ B) {M : ℕ}
    (hM1 : 1 ≤ M) (h : τ → ℤ) (hh : h ∈ boxS (fun _ : τ => (0 : ℤ)) (fun _ => M)) :
    |((eval h R : ℤ) : ℝ)| ≤ ((d - 1 + 1) ^ Fintype.card τ : ℕ) * B * (M : ℝ) ^ (d - 1) := by
  rw [mem_boxS] at hh
  refine abs_eval_le R (d - 1) hdeg hB (by exact_mod_cast hM1) h fun i => ?_
  have := hh i
  exact abs_cast_le (by omega) (by omega)

/-- **`K' = 1` box bound for `μ`**. -/
theorem B1_bound {d : ℕ} {Lmax Cc : ℝ} {χ : ℝ → ℝ}
    {w : ℕ} {Rr : ℝ} {b r j : ℕ} {y u : ℤ} {Nt : ℕ} [NeZero Nt] {Hr AC ε : ℝ}
    (hM : MPt d Lmax Cc χ w Rr b r y u Nt Hr AC ε) (hj : j ≤ d) (hε : 0 ≤ ε) (hd : 1 ≤ d)
    {m s0 D' : ℕ} (hm : 1 ≤ m) (Q : ℤ) (hQ : Q ≠ 0) (P : Fin D' → MvPolynomial (Fin s0) ℤ)
    (T M : ℕ)
    (hσC : ((s0 + 2 * (m + D') : ℕ) : ℝ) + 1 ≤ Cc)
    (hL : ((2 ^ (m + D') : ℕ) : ℝ) ≤ Lmax)
    (hT : Hr ≤ T ∧ T ≤ Nt) (hT1 : 1 ≤ T) (hMr : Hr ≤ M) (hM2 : 2 * M + 1 ≤ Nt) (hM1 : 1 ≤ M)
    (hNt : Hr ≤ Nt)
    (hne : ∀ i, P i ≠ 0) (hdeg : ∀ i, (P i).totalDegree ≤ d - 1)
    {B0 : ℝ} (hB0 : 0 ≤ B0) (hcoef : ∀ i s, |((P i).coeff s : ℝ)| ≤ B0)
    (hQB : ((m + D' : ℕ) : ℝ) * |(Q : ℝ)| ≤ AC) (hPB : ((m + D' : ℕ) : ℝ) * B0 ≤ AC)
    (hrange : ((m + D' : ℕ) : ℝ) * (max |(Q : ℝ)| (((d - 1 + 1) ^ s0 : ℕ) * B0 * (M : ℝ) ^ (d - 1)) *
      max (T : ℝ) M) ≤ AC * Nt) :
    avg (hBox s0 M) (fun h => |boxPow (Fin.append (fun _ : Fin m => Q) (aOf P h))
      (Fin.append (fun _ : Fin m => Icc (1 : ℤ) T) (SOf D' M))
      (fun z => mT χ w Rr (bJ b r j) y u Nt z - 1)|) ≤ 2 ^ (2 ^ (m + D')) * ε := by
  have hnn : ∀ h, 0 ≤ boxPow (N := Nt) (Fin.append (fun _ : Fin m => Q) (aOf P h))
      (Fin.append (fun _ : Fin m => Icc (1 : ℤ) T) (SOf D' M))
      (fun z => mT χ w Rr (bJ b r j) y u Nt z - 1) := fun h => boxPow_nonneg (by omega) _ _ _
  rw [avg_congr fun h _ => abs_of_nonneg (hnn h)]
  set E := ((d - 1 + 1) ^ s0 : ℕ) * B0 * (M : ℝ) ^ (d - 1)
  have hE0 : 0 ≤ E := by positivity
  have key := guMixed (τ := Fin s0) (m := m) hM hj hε hd Q hQ P T M (by simpa using hσC) hL hT hT1
    hMr hM2 hM1 hNt hne hdeg (B := max |(Q : ℝ)| B0) (BR := max |(Q : ℝ)| E)
    (BS := max (T : ℝ) M) (le_max_left _ _) (fun i s => (hcoef i s).trans (le_max_right _ _))
    (by rw [mul_max_of_nonneg _ _ (by positivity)]; exact max_le hQB hPB)
    (le_max_left _ _)
    (fun i h hh => by
      have := eval_box_le (P i) (hdeg i) (hcoef i) hM1 h hh
      simp only [Fintype.card_fin] at this
      exact this.trans (le_max_right _ _))
    (le_max_left _ _) (le_max_right _ _) hrange
  rw [← hBox_eq_boxS] at key
  exact (le_abs_self _).trans key

theorem abs_comb_le' {N m D : ℕ} (F : (Fin m → Bool) → ZMod N → ℝ)
    (G : (Fin D → Bool) → ZMod N → ℝ) (hF : ∀ ω, ω ≠ (fun _ => false) → ∀ y, |F ω y| ≤ 1)
    (hG : ∀ ω, ω ≠ (fun _ => false) → ∀ y, |G ω y| ≤ 1) (Ω : Fin (m + D) → Bool)
    (hΩ : Ω ≠ (fun _ => false)) (y : ZMod N) : |comb F G Ω y| ≤ 1 := by
  unfold comb
  split_ifs with h1 h2
  · refine hF _ (fun h => hΩ ?_) _
    funext i; refine Fin.addCases (fun k => ?_) (fun k => ?_) i
    · exact congrFun h k
    · exact congrFun h1 k
  · exact hG _ h1 _
  · simp

/-- **The product of two averaged box duals is one averaged box dual on `□^{2D}`.** -/
theorem AD_mul_AD {N D : ℕ} {ι : Type*} (Hs : Finset ι) (b : ι → Fin D → ℤ)
    (S : Fin D → Finset ℤ) (G G' : (Fin D → Bool) → ZMod N → ℝ) (x : ZMod N) :
    T1Core.Densify.AD Hs b S G x * T1Core.Densify.AD Hs b S G' x =
      T1Core.Densify.AD (Hs ×ˢ Hs) (fun hh => Fin.append (b hh.1) (b hh.2)) (Fin.append S S)
        (comb G G') x := by
  unfold T1Core.Densify.AD
  rw [T1Core.Densify.avg_mul_avg]
  refine avg_congr fun hh _ => ?_
  exact boxDualGen_mul_boxDualGen _ _ _ _ _ _ x

theorem avg_hBox2 (s0 M : ℕ) (Φ : (Fin s0 → ℤ) × (Fin s0 → ℤ) → ℝ) :
    avg (boxS (fun _ : Fin s0 ⊕ Fin s0 => (0 : ℤ)) (fun _ => M))
      (fun v => Φ (v ∘ Sum.inl, v ∘ Sum.inr)) = avg (hBox s0 M ×ˢ hBox s0 M) Φ := by
  refine avg_nbij' (fun v => (v ∘ Sum.inl, v ∘ Sum.inr)) (fun hh => Sum.elim hh.1 hh.2)
    (fun v hv => ?_) (fun hh hh' => ?_) (fun v _ => ?_) (fun hh _ => ?_) Φ
  · rw [mem_boxS] at hv
    rw [mem_product, hBox_eq_boxS, mem_boxS, mem_boxS]
    exact ⟨fun a => hv _, fun a => hv _⟩
  · rw [mem_product, hBox_eq_boxS, mem_boxS, mem_boxS] at hh'
    rw [mem_boxS]; rintro (a | a)
    · exact hh'.1 a
    · exact hh'.2 a
  · exact Sum.elim_comp_inl_inr v
  · rfl

set_option maxHeartbeats 800000 in
/-- **`K' = 2` box bound for `μ`**. -/
theorem B2_bound {d : ℕ} {Lmax Cc : ℝ} {χ : ℝ → ℝ}
    {w : ℕ} {Rr : ℝ} {b r j : ℕ} {y u : ℤ} {Nt : ℕ} [NeZero Nt] {Hr AC ε : ℝ}
    (hM : MPt d Lmax Cc χ w Rr b r y u Nt Hr AC ε) (hj : j ≤ d) (hε : 0 ≤ ε) (hd : 1 ≤ d)
    {m s0 D' : ℕ} (hm : 1 ≤ m) (Q : ℤ) (hQ : Q ≠ 0) (P : Fin D' → MvPolynomial (Fin s0) ℤ)
    (T M : ℕ)
    (hσC : ((s0 + s0 + 2 * (m + (D' + D')) : ℕ) : ℝ) + 1 ≤ Cc)
    (hL : ((2 ^ (m + (D' + D')) : ℕ) : ℝ) ≤ Lmax)
    (hT : Hr ≤ T ∧ T ≤ Nt) (hT1 : 1 ≤ T) (hMr : Hr ≤ M) (hM2 : 2 * M + 1 ≤ Nt) (hM1 : 1 ≤ M)
    (hNt : Hr ≤ Nt)
    (hne : ∀ i, P i ≠ 0) (hdeg : ∀ i, (P i).totalDegree ≤ d - 1)
    {B0 : ℝ} (hB0 : 0 ≤ B0) (hcoef : ∀ i s, |((P i).coeff s : ℝ)| ≤ B0)
    (hQB : ((m + (D' + D') : ℕ) : ℝ) * |(Q : ℝ)| ≤ AC)
    (hPB : ((m + (D' + D') : ℕ) : ℝ) * B0 ≤ AC)
    (hrange : ((m + (D' + D') : ℕ) : ℝ) *
      (max |(Q : ℝ)| (((d - 1 + 1) ^ (s0 + s0) : ℕ) * B0 * (M : ℝ) ^ (d - 1)) *
      max (T : ℝ) M) ≤ AC * Nt) :
    avg (hBox s0 M ×ˢ hBox s0 M) (fun hh =>
      |boxPow (Fin.append (fun _ : Fin m => Q) (Fin.append (aOf P hh.1) (aOf P hh.2)))
      (Fin.append (fun _ : Fin m => Icc (1 : ℤ) T) (Fin.append (SOf D' M) (SOf D' M)))
      (fun z => mT χ w Rr (bJ b r j) y u Nt z - 1)|) ≤ 2 ^ (2 ^ (m + (D' + D'))) * ε := by
  rw [append_SOf]
  have hnn : ∀ hh : (Fin s0 → ℤ) × (Fin s0 → ℤ), 0 ≤ boxPow (N := Nt)
      (Fin.append (fun _ : Fin m => Q) (Fin.append (aOf P hh.1) (aOf P hh.2)))
      (Fin.append (fun _ : Fin m => Icc (1 : ℤ) T) (SOf (D' + D') M))
      (fun z => mT χ w Rr (bJ b r j) y u Nt z - 1) := fun hh => boxPow_nonneg (by omega) _ _ _
  rw [avg_congr fun hh _ => abs_of_nonneg (hnn hh)]
  set E := ((d - 1 + 1) ^ (s0 + s0) : ℕ) * B0 * (M : ℝ) ^ (d - 1)
  have hE0 : 0 ≤ E := by positivity
  have key := guMixed (τ := Fin s0 ⊕ Fin s0) (m := m) hM hj hε hd Q hQ (P2 P) T M
    (by simpa using hσC) hL hT hT1
    hMr hM2 hM1 hNt (P2_ne_zero P hne) (P2_deg P hdeg) (B := max |(Q : ℝ)| B0)
    (BR := max |(Q : ℝ)| E)
    (BS := max (T : ℝ) M) (le_max_left _ _) (fun i s => (P2_coeff P hB0 hcoef i s).trans
      (le_max_right _ _))
    (by rw [mul_max_of_nonneg _ _ (by positivity)]; exact max_le hQB hPB)
    (le_max_left _ _)
    (fun i h hh => by
      have := eval_box_le (P2 P i) (P2_deg P hdeg i) (P2_coeff P hB0 hcoef i) hM1 h hh
      simp only [Fintype.card_sum, Fintype.card_fin] at this
      exact this.trans (le_max_right _ _))
    (le_max_left _ _) (le_max_right _ _) hrange
  have e1 : ∀ v : Fin s0 ⊕ Fin s0 → ℤ, (fun i => eval v (P2 P i)) =
      Fin.append (aOf P (v ∘ Sum.inl)) (aOf P (v ∘ Sum.inr)) := by
    intro v; funext i
    have := eval_P2 P (v ∘ Sum.inl) (v ∘ Sum.inr) i
    rwa [Sum.elim_comp_inl_inr] at this
  simp only [e1] at key
  rw [avg_hBox2 s0 M (fun hh => boxPow (N := Nt)
      (Fin.append (fun _ : Fin m => Q) (Fin.append (aOf P hh.1) (aOf P hh.2)))
      (Fin.append (fun _ : Fin m => Icc (1 : ℤ) T) (fun _ => Icc (-(M : ℤ)) M))
      (fun z => mT χ w Rr (bJ b r j) y u Nt z - 1))] at key
  exact (le_abs_self _).trans key

end H4P.HL.E.T1Dens
