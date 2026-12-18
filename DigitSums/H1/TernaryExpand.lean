import Mathlib
import DigitSums.H1.Defs
import DigitSums.H1.DivisorFourier
import DigitSums.H1.TernaryDefs

/-!
# `thm:quarter`, step (c), first half: the square of one `(q,z)` sum as shifted correlations

Source: `Paper1-v2.5-final.tex`, proof of `thm:quarter`, paragraph "Cauchy in `q,z` costs …
additive orthogonality gives for the rest …".

For `z` coprime to `q` the congruence `zw ≡ b (q)` on both `w` and `w'` means `q ∣ w - w'`;
writing `w = w' + qh` and expanding the remaining congruence additively gives
`|Σ_{zw≡b} g(w) e(φw)|² = Σ_h e(φqh) (1/q) Σ_{a<q} e(-ab/q) S(qh, az/q)` with
`S(l,t) = Σ_w g(w+l) conj g(w) e(tw)`.  Exact identities only (rigor: proved).
-/

open Finset

noncomputable section

namespace DigitSums.H1

/-- `g(w) = ψ(w/W) Σ_{x∼A, x|w} v_x` on `1 ≤ w ≤ M'`, extended by zero to `ℤ`. -/
def gT (ψ : ℝ → ℝ) (W A : ℝ) (v : ℕ → ℂ) (M' : ℕ) (w : ℤ) : ℂ :=
  if 1 ≤ w ∧ w ≤ (M' : ℤ) then (ψ ((w : ℝ) / W) : ℂ) * divW A v w.toNat else 0

/-- The shifted correlation `S(l,t) = Σ_{1≤w≤M'} f(w+l) conj f(w) e(tw)`. -/
def corrS (f : ℤ → ℂ) (M' : ℕ) (l : ℤ) (t : ℝ) : ℂ :=
  ∑ w ∈ Icc (1 : ℤ) M', f (w + l) * (starRingEnd ℂ) (f w) * Spec.e (t * w)

namespace TernaryExpandAux

lemma e_add (x y : ℝ) : Spec.e (x + y) = Spec.e x * Spec.e y := DivisorFourierAux.e_add x y

lemma e_neg_conj (x : ℝ) : (starRingEnd ℂ) (Spec.e x) = Spec.e (-x) := by
  unfold Spec.e
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

/-- Re-indexing a progression through `w'` by its step count. -/
lemma reindex_prog (F : ℤ → ℂ) (M' q : ℕ) (hq : 1 ≤ q)
    (hF : ∀ w, ¬ (1 ≤ w ∧ w ≤ (M' : ℤ)) → F w = 0) (w' : ℤ) (hw' : 1 ≤ w' ∧ w' ≤ (M' : ℤ)) :
    ∑ h ∈ Icc (-((M' / q : ℕ) : ℤ)) ((M' / q : ℕ) : ℤ), F (w' + q * h)
      = ∑ w ∈ Icc (1 : ℤ) M', if (q : ℤ) ∣ w - w' then F w else 0 := by
  have hq0 : (0 : ℤ) < q := by exact_mod_cast hq
  rw [← Finset.sum_filter]
  refine Finset.sum_bij_ne_zero (fun h _ _ => w' + q * h) ?_ ?_ ?_ ?_
  · intro h _ hne
    have hs : 1 ≤ w' + q * h ∧ w' + q * h ≤ (M' : ℤ) := by
      by_contra hc; exact hne (hF _ hc)
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨hs, ⟨h, by ring⟩⟩
  · intro h1 _ _ h2 _ _ he
    have : (q : ℤ) * h1 = q * h2 := by linarith
    exact mul_left_cancel₀ hq0.ne' this
  · intro w hw hne
    rw [Finset.mem_filter, Finset.mem_Icc] at hw
    obtain ⟨⟨hw1, hw2⟩, ⟨h, hh⟩⟩ := hw
    refine ⟨h, ?_, ?_, by linarith⟩
    · rw [Finset.mem_Icc]
      have habs : |(q : ℤ) * h| ≤ M' := by
        rw [abs_le]; constructor <;> linarith [hw'.1, hw'.2]
      have hqh : |(q : ℤ) * h| = q * |h| := by rw [abs_mul, abs_of_pos hq0]
      rw [hqh] at habs
      have hle : |h| ≤ ((M' / q : ℕ) : ℤ) := by
        rw [Int.natCast_div]
        exact (Int.le_ediv_iff_mul_le hq0).2 (by linarith)
      constructor <;> [linarith [neg_abs_le h]; linarith [le_abs_self h]]
    · have : w' + q * h = w := by linarith
      rw [this]; exact hne
  · intro h _ _; rfl

/-- `|Σ_{P w} f(w) e(φw)|²` when `P` cuts out one residue class modulo `q`. -/
lemma sq_expand (f : ℤ → ℂ) (M' q : ℕ) (hq : 1 ≤ q)
    (hf : ∀ w, ¬ (1 ≤ w ∧ w ≤ (M' : ℤ)) → f w = 0)
    (P : ℤ → Prop) [DecidablePred P] (hP : ∀ w w', P w' → (P w ↔ (q : ℤ) ∣ w - w')) (φ : ℝ) :
    (((‖∑ w ∈ Icc (1 : ℤ) M', if P w then f w * Spec.e (φ * w) else 0‖ ^ 2 : ℝ)) : ℂ)
      = ∑ h ∈ Icc (-((M' / q : ℕ) : ℤ)) ((M' / q : ℕ) : ℤ),
          Spec.e (φ * ((q : ℤ) * h : ℤ)) *
            ∑ w ∈ Icc (1 : ℤ) M', if P w then f (w + q * h) * (starRingEnd ℂ) (f w) else 0 := by
  set x := ∑ w ∈ Icc (1 : ℤ) M', if P w then f w * Spec.e (φ * w) else 0 with hx
  have h1 : (((‖x‖ ^ 2 : ℝ)) : ℂ) = x * (starRingEnd ℂ) x := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [h1, hx, map_sum, Finset.sum_mul_sum, Finset.sum_comm]
  have hR : ∀ G : ℤ → ℤ → ℂ, ∑ h ∈ Icc (-((M' / q : ℕ) : ℤ)) ((M' / q : ℕ) : ℤ),
      Spec.e (φ * ((q : ℤ) * h : ℤ)) * ∑ w ∈ Icc (1 : ℤ) M', G h w
      = ∑ w ∈ Icc (1 : ℤ) M', ∑ h ∈ Icc (-((M' / q : ℕ) : ℤ)) ((M' / q : ℕ) : ℤ),
          Spec.e (φ * ((q : ℤ) * h : ℤ)) * G h w := by
    intro G; simp_rw [Finset.mul_sum]; exact Finset.sum_comm
  rw [hR]
  refine Finset.sum_congr rfl (fun w' hw' => ?_)
  rw [Finset.mem_Icc] at hw'
  by_cases hPw' : P w'
  · simp only [hPw', if_true]
    have hrhs : ∑ h ∈ Icc (-((M' / q : ℕ) : ℤ)) ((M' / q : ℕ) : ℤ),
        Spec.e (φ * ((q : ℤ) * h : ℤ)) * (f (w' + q * h) * (starRingEnd ℂ) (f w'))
        = ∑ h ∈ Icc (-((M' / q : ℕ) : ℤ)) ((M' / q : ℕ) : ℤ),
            f (w' + q * h) * Spec.e (φ * ((w' + q * h : ℤ) : ℝ)) *
              (starRingEnd ℂ) (f w' * Spec.e (φ * w')) := by
      refine Finset.sum_congr rfl (fun h _ => ?_)
      simp only [map_mul, e_neg_conj]
      have : Spec.e (φ * ((q : ℤ) * h : ℤ)) = Spec.e (φ * ((w' + q * h : ℤ) : ℝ)) * Spec.e (-(φ * w')) := by
        rw [← e_add]; congr 1; push_cast; ring
      rw [this]; ring
    have key := reindex_prog (fun w => f w * Spec.e (φ * w) * (starRingEnd ℂ) (f w' * Spec.e (φ * w')))
      M' q hq (by intro w hw; simp [hf w hw]) w' hw'
    beta_reduce at key
    rw [hrhs, key]
    refine Finset.sum_congr rfl (fun w _ => ?_)
    by_cases hw : P w
    · have hd := (hP w w' hPw').1 hw
      simp [hw, hd]
    · have hd : ¬ (q : ℤ) ∣ w - w' := fun h => hw ((hP w w' hPw').2 h)
      simp [hw, hd]
  · simp only [hPw', if_false, map_zero, mul_zero, Finset.sum_const_zero]

/-- Additive orthogonality for the congruence `zw ≡ b (mod q)`. -/
lemma ortho (q : ℕ) (hq : 1 ≤ q) (z b : ℕ) (s : Finset ℤ) (F : ℤ → ℂ) :
    ∑ w ∈ s, (if (q : ℤ) ∣ (z : ℤ) * w - b then F w else 0)
      = (1 / (q : ℂ)) * ∑ a ∈ range q, Spec.e (-((a : ℝ) * b / q)) *
          ∑ w ∈ s, F w * Spec.e ((a : ℝ) * z / q * w) := by
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpt : ∀ w, (if (q : ℤ) ∣ (z : ℤ) * w - b then F w else 0)
      = (1 / (q : ℂ)) * ∑ a ∈ range q,
          Spec.e (-((a : ℝ) * b / q)) * (F w * Spec.e ((a : ℝ) * z / q * w)) := by
    intro w
    have hc := DivisorFourierAux.csum q hq ((z : ℤ) * w - b)
    have hs : ∑ a ∈ range q, Spec.e (-((a : ℝ) * b / q)) * (F w * Spec.e ((a : ℝ) * z / q * w))
        = F w * ∑ k ∈ range q, Spec.e ((k : ℝ) * (((z : ℤ) * w - b : ℤ) : ℝ) / q) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      have : Spec.e ((a : ℝ) * (((z : ℤ) * w - b : ℤ) : ℝ) / q)
          = Spec.e (-((a : ℝ) * b / q)) * Spec.e ((a : ℝ) * z / q * w) := by
        rw [← e_add]; congr 1; push_cast; ring
      rw [this]; ring
    rw [hs, hc]
    split_ifs
    · field_simp
    · simp
  rw [Finset.sum_congr rfl (fun w _ => hpt w), ← Finset.mul_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Finset.mul_sum]

lemma modEq_iff_int (q z w b : ℕ) :
    z * w ≡ b [MOD q] ↔ (q : ℤ) ∣ (z : ℤ) * (w : ℤ) - b := by
  rw [Nat.modEq_iff_dvd, ← dvd_neg]
  push_cast
  constructor <;> intro h <;> convert h using 1 <;> ring

lemma sum_nat_int (M' : ℕ) (F : ℕ → ℂ) :
    ∑ w ∈ Icc 1 M', F w = ∑ w ∈ Icc (1 : ℤ) M', F w.toNat := by
  refine Finset.sum_nbij' (fun w => (w : ℤ)) (fun w => w.toNat) ?_ ?_ ?_ ?_ ?_
  · intro w hw; simp only [Finset.mem_Icc] at hw ⊢; omega
  · intro w hw; simp only [Finset.mem_Icc] at hw ⊢; omega
  · intro w _; simp
  · intro w hw; simp only [Finset.mem_coe, Finset.mem_Icc] at hw; omega
  · intro w _; simp

end TernaryExpandAux

open TernaryExpandAux in
/-- The square of one `(q,z)` inner sum of `coreInner`, for `z` coprime to `q`:
`|Σ_{zw≡b} g(w) e(ξzw+θw)|² = Σ_{|h| ≤ M'/q} e((ξz+θ)qh) (1/q) Σ_{a<q} e(-ab/q) S(qh, az/q)`. -/
theorem coreInner_sq (ψ : ℝ → ℝ) (W ξ θ A : ℝ) (v : ℕ → ℂ) (q z b : ℕ) (hq : 1 ≤ q)
    (hz : Nat.Coprime z q) :
    (((‖coreInner ψ W ξ θ A v q z b‖ ^ 2 : ℝ)) : ℂ)
      = ∑ h ∈ Icc (-((⌊8 * W⌋₊ / q : ℕ) : ℤ)) ((⌊8 * W⌋₊ / q : ℕ) : ℤ),
          Spec.e ((ξ * z + θ) * ((q : ℤ) * h : ℤ)) * ((1 / (q : ℂ)) *
            ∑ a ∈ range q, Spec.e (-((a : ℝ) * b / q)) *
              corrS (gT ψ W A v ⌊8 * W⌋₊) ⌊8 * W⌋₊ ((q : ℤ) * h) ((a : ℝ) * z / q)) := by
  set M' := ⌊8 * W⌋₊ with hM'
  set f := gT ψ W A v M' with hf
  have hfs : ∀ w, ¬ (1 ≤ w ∧ w ≤ (M' : ℤ)) → f w = 0 := by
    intro w hw; simp only [hf, gT, if_neg hw]
  set P : ℤ → Prop := fun w => (q : ℤ) ∣ (z : ℤ) * w - b with hPdef
  have hP : ∀ w w', P w' → (P w ↔ (q : ℤ) ∣ w - w') := by
    intro w w' hw'
    have hcop : IsCoprime (z : ℤ) (q : ℤ) := Nat.isCoprime_iff_coprime.2 hz
    constructor
    · intro hw
      have : (q : ℤ) ∣ (z : ℤ) * (w - w') := by
        have := dvd_sub hw hw'; convert this using 1; ring
      exact hcop.symm.dvd_of_dvd_mul_left this
    · intro hd
      have : (q : ℤ) ∣ ((z : ℤ) * w' - b) + (z : ℤ) * (w - w') := dvd_add hw' (dvd_mul_of_dvd_right hd _)
      convert this using 1; ring
  have hcore : coreInner ψ W ξ θ A v q z b
      = ∑ w ∈ Icc (1 : ℤ) M', if P w then f w * Spec.e ((ξ * z + θ) * w) else 0 := by
    unfold coreInner
    rw [sum_nat_int]
    refine Finset.sum_congr rfl (fun w hw => ?_)
    rw [Finset.mem_Icc] at hw
    have hw0 : (w.toNat : ℤ) = w := Int.toNat_of_nonneg (by omega)
    have hiff : z * w.toNat ≡ b [MOD q] ↔ P w := by
      rw [modEq_iff_int, hw0]
    by_cases hPw : P w
    · rw [if_pos (hiff.2 hPw), if_pos hPw]
      have hfw : f w = (ψ ((w : ℝ) / W) : ℂ) * divW A v w.toNat := by
        simp only [hf, gT, if_pos hw]
      have hcast : ((w.toNat : ℕ) : ℝ) = (w : ℝ) := by exact_mod_cast hw0
      rw [hfw]
      have : Spec.e (ξ * ((z * w.toNat : ℕ) : ℝ) + θ * (w.toNat : ℕ))
          = Spec.e ((ξ * z + θ) * w) := by
        congr 1; push_cast; rw [hcast]; ring
      rw [this, hcast]; ring
    · rw [if_neg (fun h => hPw (hiff.1 h)), if_neg hPw]
  rw [hcore, sq_expand f M' q hq hfs P hP]
  refine Finset.sum_congr rfl (fun h _ => ?_)
  congr 1
  rw [ortho q hq z b (Icc (1 : ℤ) M') (fun w => f (w + q * h) * (starRingEnd ℂ) (f w))]
  rfl

end DigitSums.H1
