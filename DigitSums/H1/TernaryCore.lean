import Mathlib
import DigitSums.H1.Defs
import DigitSums.H1.P2Subpower
import DigitSums.H1.TwoLongFactors
import DigitSums.H1.TernaryDefs
import DigitSums.H1.TernaryExpand
import DigitSums.H1.TernarySplit
import DigitSums.H1.TernaryD3
import DigitSums.H1.TernaryCoreSum
import DigitSums.H1.TernaryCoreSmall

/-!
# `thm:quarter`: the core bound from the variance bound (Q2)

Source: `Paper1-v2.5-final.tex`, proof of `thm:quarter`, from "Cauchy in `q,z` costs …" to
"This proves (Q1) once (Q2) is shown". `Q2Prop ψ` is the consequence of (Q2) that the paper uses
there: under (Q1), `V ≪ W² H N^{-c}` with `H = N/Q²`, for every `0 < ρ < δ` (`D₀ = C N^{-ρ}`).
`core_of_Q2` proves `coreStatement ψ` from it, for any cutoff with `|ψ| ≤ 1`.

Rigor: [Formal] (Lean, fully proved), conditional on the hypothesis `Q2Prop ψ`, which is the
paper's (Q2) and is not yet formalized.
-/

open Finset
open scoped BigOperators
noncomputable section
namespace DigitSums.H1

/-- The consequence of (Q2) used in `thm:quarter`: under (Q1), for every `0 < ρ < δ`,
`V ≪ W² (N/Q²) N^{-c}` with `W = AB` and `D₀ = C N^{-ρ}`. -/
def Q2Prop (ψ : ℝ → ℝ) : Prop :=
  ∀ (ε δ ρ : ℝ), 0 < ε → 0 < δ → 0 < ρ → ρ < δ → ∀ (Bd : ℝ → ℝ),
  ∃ c : ℝ, 0 < c ∧ ∃ K0 : ℝ,
    ∀ (N A B C Q : ℝ), 2 ≤ N → 1 ≤ A → 1 ≤ B → 1 ≤ C → A * B * C = N →
      N ^ (2 / 5 : ℝ) ≤ Q → Q ≤ N ^ (1 / 2 - ε) →
      Q ^ (1 / 2 : ℝ) * N ^ δ ≤ C → C ≤ Q → A ≤ N ^ (1 / 4 - δ) →
    ∀ (v : ℕ → ℂ), Spec.SubpowerBy Bd N v →
      Vsum ψ A (A * B) Q (C * N ^ (-ρ)) v ≤ K0 * (A * B) ^ 2 * (N / Q ^ 2) * N ^ (-c)

namespace TernaryCoreAux

lemma divW_bound (A : ℝ) (v : ℕ → ℂ) (Bv Tw : ℝ) (hv : ∀ n, ‖v n‖ ≤ Bv) (hBv : 0 ≤ Bv)
    (n : ℕ) (hn : 1 ≤ n) (hτ : (n.divisors.card : ℝ) ≤ Tw) : ‖divW A v n‖ ≤ Tw * Bv := by
  unfold divW
  refine (norm_sum_le _ _).trans ?_
  have e : ∀ x ∈ Spec.dy A, ‖(if x ∣ n then v x else 0)‖ = if x ∣ n then ‖v x‖ else 0 := by
    intro x _; split_ifs <;> simp
  rw [Finset.sum_congr rfl e, ← Finset.sum_filter]
  calc ∑ x ∈ (Spec.dy A).filter (fun x => x ∣ n), ‖v x‖
      ≤ ∑ x ∈ (Spec.dy A).filter (fun x => x ∣ n), Bv := Finset.sum_le_sum (fun x _ => hv x)
    _ = ((Spec.dy A).filter (fun x => x ∣ n)).card * Bv := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (n.divisors.card : ℝ) * Bv := by
        apply mul_le_mul_of_nonneg_right _ hBv
        exact_mod_cast Finset.card_le_card (by
          intro x hx
          rw [Finset.mem_filter] at hx
          exact Nat.mem_divisors.2 ⟨hx.2, by omega⟩)
    _ ≤ Tw * Bv := mul_le_mul_of_nonneg_right hτ hBv

lemma gT_bound (ψ : ℝ → ℝ) (hψ : ∀ x, |ψ x| ≤ 1) (W A : ℝ) (v : ℕ → ℂ) (M' : ℕ) (Bv Tw : ℝ)
    (hv : ∀ n, ‖v n‖ ≤ Bv) (hBv : 0 ≤ Bv) (hTw : 0 ≤ Tw)
    (hτ : ∀ n : ℕ, 1 ≤ n → n ≤ M' → (n.divisors.card : ℝ) ≤ Tw) (w : ℤ) :
    ‖gT ψ W A v M' w‖ ≤ Tw * Bv := by
  unfold gT
  split_ifs with h
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hn1 : 1 ≤ w.toNat := by omega
    have hn2 : w.toNat ≤ M' := by omega
    have hd := divW_bound A v Bv Tw hv hBv w.toNat hn1 (hτ _ hn1 hn2)
    have := hψ ((w : ℝ) / W)
    calc |ψ ((w : ℝ) / W)| * ‖divW A v w.toNat‖ ≤ 1 * (Tw * Bv) :=
          mul_le_mul this hd (norm_nonneg _) (by norm_num)
      _ = Tw * Bv := one_mul _
  · simp only [norm_zero]; positivity

lemma coreInner_bound (ψ : ℝ → ℝ) (hψ : ∀ x, |ψ x| ≤ 1) (W ξ θ A : ℝ) (v : ℕ → ℂ) (q z b : ℕ)
    (Bv Tw : ℝ) (hv : ∀ n, ‖v n‖ ≤ Bv) (hBv : 0 ≤ Bv) (hTw : 0 ≤ Tw)
    (hτ : ∀ n : ℕ, 1 ≤ n → n ≤ ⌊8 * W⌋₊ → (n.divisors.card : ℝ) ≤ Tw) :
    ‖coreInner ψ W ξ θ A v q z b‖ ≤ ⌊8 * W⌋₊ * (Tw * Bv) := by
  unfold coreInner
  refine (norm_sum_le _ _).trans ?_
  calc ∑ w ∈ Finset.Icc 1 ⌊8 * W⌋₊, ‖(if z * w ≡ b [MOD q] then
        (ψ (w / W) : ℂ) * Spec.e (ξ * ((z * w : ℕ) : ℝ) + θ * w) * divW A v w else 0)‖
      ≤ ∑ w ∈ Finset.Icc 1 ⌊8 * W⌋₊, Tw * Bv := by
        apply Finset.sum_le_sum
        intro w hw
        rw [Finset.mem_Icc] at hw
        split_ifs
        · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            IntervalFourierAux.norm_e, mul_one]
          exact mul_le_mul (hψ _) (divW_bound A v Bv Tw hv hBv w hw.1 (hτ w hw.1 hw.2))
            (norm_nonneg _) (by norm_num) |>.trans (by rw [one_mul])
        · simp only [norm_zero]; positivity
    _ = ⌊8 * W⌋₊ * (Tw * Bv) := by
        rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; simp

lemma cauchy (Qs : Finset ℕ) (Z : ℕ → Finset ℕ) (a : ℕ → ℕ → ℝ) :
    (∑ q ∈ Qs, ∑ z ∈ Z q, a q z) ^ 2 ≤
      (∑ q ∈ Qs, ((Z q).card : ℝ)) * ∑ q ∈ Qs, ∑ z ∈ Z q, (a q z) ^ 2 := by
  rw [Finset.sum_sigma' Qs Z, Finset.sum_sigma' Qs Z]
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Qs.sigma Z) (fun _ => (1 : ℝ)) (fun x => a x.1 x.2)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h
  rw [Finset.card_sigma] at h
  push_cast at h
  exact h

lemma hRange_card (W : ℝ) (hW : 0 ≤ W) (q : ℕ) (hq : 1 ≤ q) :
    ((hRange W q).card : ℝ) ≤ 16 * W / q := by
  unfold hRange
  set H := ⌊8 * W⌋₊ / q
  have hc : (Finset.Icc (-(H : ℤ)) (H : ℤ)).erase 0 ⊆ Finset.Icc (-(H : ℤ)) (H : ℤ) :=
    Finset.erase_subset _ _
  have hmem : (0 : ℤ) ∈ Finset.Icc (-(H : ℤ)) (H : ℤ) := by
    have := Int.natCast_nonneg H
    rw [Finset.mem_Icc]; constructor <;> linarith
  rw [Finset.card_erase_of_mem hmem, Int.card_Icc]
  have h1 : ((H : ℤ) + 1 - -(H : ℤ)).toNat - 1 = 2 * H := by omega
  rw [h1]
  have h2 : (H : ℝ) ≤ (⌊8 * W⌋₊ : ℝ) / q := Nat.cast_div_le
  have h3 : (⌊8 * W⌋₊ : ℝ) ≤ 8 * W := Nat.floor_le (by positivity)
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  push_cast
  calc 2 * (H : ℝ) ≤ 2 * ((⌊8 * W⌋₊ : ℝ) / q) := by linarith
    _ ≤ 2 * (8 * W / q) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact div_le_div_of_nonneg_right h3 hq0.le
    _ = 16 * W / q := by ring

lemma hRange_mem (W Q : ℝ) (hW : 0 ≤ W) (hQ : 0 < Q) (q : ℕ) (hqQ : Q < q) (h : ℤ)
    (hh : h ∈ hRange W q) : h ≠ 0 ∧ h.natAbs ≤ ⌊8 * (W / Q)⌋₊ := by
  unfold hRange at hh
  rw [Finset.mem_erase, Finset.mem_Icc] at hh
  refine ⟨hh.1, ?_⟩
  set H := ⌊8 * W⌋₊ / q
  have hn : h.natAbs ≤ H := by
    have : ((h.natAbs : ℕ) : ℤ) ≤ (H : ℤ) := by
      rw [Int.natCast_natAbs, abs_le]; exact ⟨hh.2.1, hh.2.2⟩
    exact_mod_cast this
  apply Nat.le_floor
  have hq0 : (0 : ℝ) < q := by linarith
  have h2 : (H : ℝ) ≤ (⌊8 * W⌋₊ : ℝ) / q := Nat.cast_div_le
  have h3 : (⌊8 * W⌋₊ : ℝ) ≤ 8 * W := Nat.floor_le (by positivity)
  calc (h.natAbs : ℝ) ≤ H := by exact_mod_cast hn
    _ ≤ (⌊8 * W⌋₊ : ℝ) / q := h2
    _ ≤ 8 * W / q := div_le_div_of_nonneg_right h3 hq0.le
    _ ≤ 8 * W / Q := div_le_div_of_nonneg_left (by positivity) hQ hqQ.le
    _ = 8 * (W / Q) := by ring


lemma chain_alg (S S2 Z Dg Sm Lg N Q C W G T R d3 V s Hs Hz K3 K2 X Y Zc M : ℝ)
    (hQ : 0 < Q) (hC : 0 < C) (hW : 0 < W) (hT : 0 ≤ T) (hZc : 0 < Zc)
    (hX : 0 ≤ X) (hCW : C * W = N) (hs : s = Q / (W * Zc))
    (h1 : S ^ 2 ≤ Z * S2) (hZ : Z ≤ 4 * Q * C) (hS2 : 0 ≤ S2)
    (h2 : S2 ≤ Dg + Sm + Lg) (hDg : Dg ≤ 16 * Q * W * G ^ 2) (hM : M ≤ 8 * W)
    (hSm : Sm ≤ M * G ^ 2 / Q * (3 * C * T ^ 2 * d3 + R * T ^ 3 * Hs))
    (hd3 : d3 ≤ K3 * Y * W) (hR : R ≤ 3 * C * X) (hHs : Hs ≤ 32 * W) (hR0 : 0 ≤ R)
    (hHs0 : 0 ≤ Hs) (hd30 : 0 ≤ d3)
    (hLg : Lg ≤ s / 2 * V + 1 / (2 * s) * Hz) (hV : V ≤ K2 * W ^ 2 * (N / Q ^ 2) * Zc ^ 2)
    (hHz : Hz ≤ 64 * W * C) :
    S ^ 2 ≤ N ^ 2 * (64 * (Q ^ 2 / N) * G ^ 2 + 96 * K3 * G ^ 2 * T ^ 2 * Y +
      3072 * G ^ 2 * T ^ 3 * X + (2 * K2 + 128) * Zc) := by
  have hs0 : 0 < s := by rw [hs]; positivity
  have hP : 0 ≤ 8 * W * G ^ 2 / Q := by positivity
  have hin : 0 ≤ 3 * C * T ^ 2 * d3 + R * T ^ 3 * Hs := by positivity
  have hSm0 : Sm ≤ 8 * W * G ^ 2 / Q * (3 * C * T ^ 2 * d3 + R * T ^ 3 * Hs) := by
    refine hSm.trans (mul_le_mul_of_nonneg_right ?_ hin)
    apply div_le_div_of_nonneg_right _ hQ.le
    exact mul_le_mul_of_nonneg_right hM (by positivity)
  have hSm' : Sm ≤ 8 * W * G ^ 2 / Q *
      (3 * C * T ^ 2 * (K3 * Y * W) + (3 * C * X) * T ^ 3 * (32 * W)) := by
    refine hSm0.trans (mul_le_mul_of_nonneg_left ?_ hP)
    have a1 : 3 * C * T ^ 2 * d3 ≤ 3 * C * T ^ 2 * (K3 * Y * W) :=
      mul_le_mul_of_nonneg_left hd3 (by positivity)
    have a2 : R * T ^ 3 * Hs ≤ (3 * C * X) * T ^ 3 * (32 * W) := by
      have := mul_le_mul hR hHs hHs0 (by positivity)
      calc R * T ^ 3 * Hs = (R * Hs) * T ^ 3 := by ring
        _ ≤ (3 * C * X * (32 * W)) * T ^ 3 := mul_le_mul_of_nonneg_right this (by positivity)
        _ = _ := by ring
    linarith
  have hLg' : Lg ≤ s / 2 * (K2 * W ^ 2 * (N / Q ^ 2) * Zc ^ 2) + 1 / (2 * s) * (64 * W * C) := by
    refine hLg.trans ?_
    have := mul_le_mul_of_nonneg_left hV (by positivity : 0 ≤ s / 2)
    have := mul_le_mul_of_nonneg_left hHz (by positivity : 0 ≤ 1 / (2 * s))
    linarith
  have hS2' := h2.trans (add_le_add (add_le_add hDg hSm') hLg')
  have key := h1.trans ((mul_le_mul_of_nonneg_right hZ hS2).trans
    (mul_le_mul_of_nonneg_left hS2' (by positivity)))
  refine key.trans (le_of_eq ?_)
  subst hCW; subst hs
  field_simp
  ring

lemma expo_bound (u v Gc Tc G T P X Y Zc K3 K2 : ℝ) (huv : u * v = 1) (hv0 : 0 < v)
    (hv1 : v ≤ 1) (hG0 : 0 ≤ G) (hG : G ≤ Gc * u ^ 2) (hT0 : 0 ≤ T) (hT : T ≤ Tc * u)
    (_hP0 : 0 ≤ P) (hP : P ≤ v ^ 20) (hX0 : 0 ≤ X) (hX : X ≤ v ^ 20) (hY0 : 0 ≤ Y)
    (hY : Y ≤ v ^ 20) (_hZc0 : 0 ≤ Zc) (hZc : Zc ≤ v ^ 20) (hK3 : 0 ≤ K3) (hK2 : 0 ≤ K2) :
    64 * P * G ^ 2 + 96 * K3 * G ^ 2 * T ^ 2 * Y + 3072 * G ^ 2 * T ^ 3 * X + (2 * K2 + 128) * Zc
      ≤ (64 * Gc ^ 2 + 96 * K3 * Gc ^ 2 * Tc ^ 2 + 3072 * Gc ^ 2 * Tc ^ 3 + (2 * K2 + 128)) *
          v ^ 12 := by
  have hu0 : 0 < u := by
    by_contra h; push Not at h; nlinarith
  have hGc : 0 ≤ Gc := by
    by_contra h; push Not at h; nlinarith [pow_pos hu0 2]
  have hTc : 0 ≤ Tc := by
    by_contra h; push Not at h; nlinarith
  have hG2 : G ^ 2 ≤ (Gc * u ^ 2) ^ 2 := pow_le_pow_left₀ hG0 hG 2
  have hT2 : T ^ 2 ≤ (Tc * u) ^ 2 := pow_le_pow_left₀ hT0 hT 2
  have hT3 : T ^ 3 ≤ (Tc * u) ^ 3 := pow_le_pow_left₀ hT0 hT 3
  have mono : ∀ k : ℕ, 12 ≤ k → v ^ k ≤ v ^ 12 := fun k hk => pow_le_pow_of_le_one hv0.le hv1 hk
  have t1 : P * G ^ 2 ≤ Gc ^ 2 * v ^ 12 := by
    calc P * G ^ 2 ≤ v ^ 20 * (Gc * u ^ 2) ^ 2 := by gcongr
      _ = Gc ^ 2 * v ^ 16 * (u * v) ^ 4 := by ring
      _ = Gc ^ 2 * v ^ 16 := by rw [huv]; ring
      _ ≤ Gc ^ 2 * v ^ 12 := mul_le_mul_of_nonneg_left (mono 16 (by norm_num)) (by positivity)
  have t2 : G ^ 2 * T ^ 2 * Y ≤ Gc ^ 2 * Tc ^ 2 * v ^ 12 := by
    calc G ^ 2 * T ^ 2 * Y ≤ (Gc * u ^ 2) ^ 2 * (Tc * u) ^ 2 * v ^ 20 := by gcongr
      _ = Gc ^ 2 * Tc ^ 2 * v ^ 14 * (u * v) ^ 6 := by ring
      _ = Gc ^ 2 * Tc ^ 2 * v ^ 14 := by rw [huv]; ring
      _ ≤ Gc ^ 2 * Tc ^ 2 * v ^ 12 := mul_le_mul_of_nonneg_left (mono 14 (by norm_num)) (by positivity)
  have t3 : G ^ 2 * T ^ 3 * X ≤ Gc ^ 2 * Tc ^ 3 * v ^ 12 := by
    calc G ^ 2 * T ^ 3 * X ≤ (Gc * u ^ 2) ^ 2 * (Tc * u) ^ 3 * v ^ 20 := by gcongr
      _ = Gc ^ 2 * Tc ^ 3 * v ^ 13 * (u * v) ^ 7 := by ring
      _ = Gc ^ 2 * Tc ^ 3 * v ^ 13 := by rw [huv]; ring
      _ ≤ Gc ^ 2 * Tc ^ 3 * v ^ 12 := mul_le_mul_of_nonneg_left (mono 13 (by norm_num)) (by positivity)
  have t4 : Zc ≤ v ^ 12 := hZc.trans (mono 20 (by norm_num))
  have e1 := mul_le_mul_of_nonneg_left t2 (by positivity : (0:ℝ) ≤ 96 * K3)
  have e4 := mul_le_mul_of_nonneg_left t4 (by positivity : (0:ℝ) ≤ 2 * K2 + 128)
  nlinarith [t1, t3, e1, e4]

lemma card_dyadic (Q : ℝ) (hQ : 1 ≤ Q) : ((Spec.dyadic Q).card : ℝ) ≤ 2 * Q := by
  unfold Spec.dyadic
  rw [Nat.card_Ioc]
  have hle : ⌊Q⌋₊ ≤ ⌊2 * Q⌋₊ := Nat.floor_le_floor (by linarith)
  rw [Nat.cast_sub hle]
  have a := Nat.floor_le (show (0 : ℝ) ≤ 2 * Q by linarith)
  have b := Nat.lt_floor_add_one Q
  linarith

lemma card_zRange (C : ℝ) (hC : 1 ≤ C) (q : ℕ) : ((zRange C q).card : ℝ) ≤ 2 * C := by
  have hsub : zRange C q ⊆ Spec.dyadic C := by
    intro x hx
    unfold zRange Spec.dy at hx
    simp only [Finset.mem_filter, Finset.mem_range] at hx
    unfold Spec.dyadic
    rw [Finset.mem_Ioc]
    exact ⟨(Nat.floor_lt (by linarith)).2 hx.1.2, by omega⟩
  calc ((zRange C q).card : ℝ) ≤ (Spec.dyadic C).card := by exact_mod_cast Finset.card_le_card hsub
    _ ≤ 2 * C := card_dyadic C hC

lemma tau8 (η Cτ N : ℝ) (hη : 0 < η) (hη1 : η ≤ 1) (hCτ : 0 < Cτ) (hN : 1 ≤ N)
    (hτ : ∀ n : ℕ, 1 ≤ n → ((n.divisors.card : ℕ) : ℝ) ≤ Cτ * (n : ℝ) ^ η)
    (n : ℕ) (hn : 1 ≤ n) (hnN : (n : ℝ) ≤ 8 * N) :
    (n.divisors.card : ℝ) ≤ 8 * Cτ * N ^ η := by
  refine (hτ n hn).trans ?_
  have h1 : (n : ℝ) ^ η ≤ (8 * N) ^ η := Real.rpow_le_rpow (by positivity) hnN hη.le
  rw [Real.mul_rpow (by norm_num) (by linarith)] at h1
  have h8 : (8 : ℝ) ^ η ≤ 8 := by
    have := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 8 by norm_num) hη1
    rwa [Real.rpow_one] at this
  have hNη : 0 ≤ N ^ η := by positivity
  calc Cτ * (n : ℝ) ^ η ≤ Cτ * ((8 : ℝ) ^ η * N ^ η) := mul_le_mul_of_nonneg_left h1 hCτ.le
    _ ≤ Cτ * (8 * N ^ η) := by
        apply mul_le_mul_of_nonneg_left _ hCτ.le
        exact mul_le_mul_of_nonneg_right h8 hNη
    _ = 8 * Cτ * N ^ η := by ring

/-- `N^{-x} ≤ (N^{-η})^20` once `20η ≤ x`. -/
lemma rpow_neg_le (N η x : ℝ) (hN : 1 ≤ N) (hx : 20 * η ≤ x) :
    N ^ (-x) ≤ (N ^ (-η)) ^ 20 := by
  have e : (N ^ (-η)) ^ 20 = N ^ (-(20 * η)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; congr 1; push_cast; ring
  rw [e]; exact Real.rpow_le_rpow_of_exponent_le hN (by linarith)

end TernaryCoreAux

set_option maxHeartbeats 1000000 in
open TernaryCoreAux TernaryCoreSumAux in
/-- `thm:quarter` core bound from (Q2): Cauchy in `(q,z)`, the split into diagonal, small and
large denominators, the small-denominator sum (`d3_bound`), and (Q2) for the large ones.
Rigor: [Formal], conditional on `Q2Prop ψ`. -/
theorem core_of_Q2 (ψ : ℝ → ℝ) (hψ : ∀ x, |ψ x| ≤ 1) (hQ2 : Q2Prop ψ) : coreStatement ψ := by
  intro ε δ σ hε hδ hσ Bd
  set ρ : ℝ := min (min (δ / 2) ε) (1 / 5) with hρdef
  have hρ0 : 0 < ρ := lt_min (lt_min (by linarith) hε) (by norm_num)
  have hρδ : ρ ≤ δ / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hρε : ρ ≤ ε := (min_le_left _ _).trans (min_le_right _ _)
  have hρ5 : ρ ≤ 1 / 5 := min_le_right _ _
  obtain ⟨c3, hc3, K3, hd3⟩ := d3_bound σ (ρ / 4) hσ (by positivity)
  obtain ⟨c2, hc2, K2, hV⟩ := hQ2 ε δ ρ hε hδ hρ0 (by linarith) Bd
  set e : ℝ := min (min (2 * ε) c3) (min (ρ / 2) (c2 / 2)) with hedef
  have he0 : 0 < e := lt_min (lt_min (by linarith) hc3) (lt_min (by linarith) (by linarith))
  have he1 : e ≤ 2 * ε := (min_le_left _ _).trans (min_le_left _ _)
  have he2 : e ≤ c3 := (min_le_left _ _).trans (min_le_right _ _)
  have he3 : e ≤ ρ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have he4 : e ≤ c2 / 2 := (min_le_right _ _).trans (min_le_right _ _)
  set η : ℝ := e / 20 with hηdef
  have hη0 : 0 < η := by positivity
  have hη1 : η ≤ 1 / 200 := by rw [hηdef]; linarith
  obtain ⟨Cτ, hCτ, hτ⟩ := P2SubpowerAux.tau_bound η hη0
  set Bη : ℝ := max (Bd η) 0 with hBη
  have hBη0 : 0 ≤ Bη := le_max_right _ _
  set Gc : ℝ := 8 * Cτ * Bη with hGc
  set Tc : ℝ := 8 * Cτ with hTc
  set K3' : ℝ := max K3 0 with hK3'
  set K2' : ℝ := max K2 0 with hK2'
  set Kb : ℝ := 64 * Gc ^ 2 + 96 * K3' * Gc ^ 2 * Tc ^ 2 + 3072 * Gc ^ 2 * Tc ^ 3 +
    (2 * K2' + 128) with hKb
  set N1 : ℝ := (4 : ℝ) ^ (2 / σ) + (2 : ℝ) ^ (4 / ρ) with hN1def
  set K : ℝ := max (max Kb 1) (32 * Gc * N1 ^ 4) with hKdef
  have hK1 : 1 ≤ K := (le_max_right _ _).trans (le_max_left _ _)
  have hKb : Kb ≤ K := (le_max_left _ _).trans (le_max_left _ _)
  have hKs : 32 * Gc * N1 ^ 4 ≤ K := le_max_right _ _
  refine ⟨6 * η, by positivity, K, ?_⟩
  intro N A B C Q ξ hN hA hB hC hABC hQlo hQhi hCQlo hCQ hAup hH θ v hv bq hb
  have hN0 : 0 < N := by linarith
  have hN1 : 1 ≤ N := by linarith
  set W : ℝ := A * B with hWdef
  have hW1 : 1 ≤ W := one_le_mul_of_one_le_of_one_le hA hB
  have hW0 : 0 < W := by linarith
  have hC0 : 0 < C := by linarith
  have hCW : C * W = N := by rw [← hABC, hWdef]; ring
  have hWN : W ≤ N := by rw [← hCW]; exact le_mul_of_one_le_left hW0.le hC
  have hQ1 : 1 ≤ Q := (Real.one_le_rpow hN1 (by norm_num)).trans hQlo
  have hQ0 : 0 < Q := by linarith
  have hQN : Q ≤ N := by
    refine hQhi.trans ?_
    have := Real.rpow_le_rpow_of_exponent_le hN1 (show 1 / 2 - ε ≤ 1 by linarith)
    rwa [Real.rpow_one] at this
  -- `u = N^η`, `vv = N^{-η}`
  set u : ℝ := N ^ η with hu
  set vv : ℝ := N ^ (-η) with hvv
  have hu1 : 1 ≤ u := Real.one_le_rpow hN1 hη0.le
  have hvv0 : 0 < vv := by positivity
  have hvv1 : vv ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith)
  have huv : u * vv = 1 := by rw [hu, hvv, ← Real.rpow_add hN0]; simp
  have hNc : N ^ (1 - 6 * η) = N * vv ^ 6 := by
    rw [sub_eq_add_neg, Real.rpow_add hN0, Real.rpow_one, hvv, ← Real.rpow_natCast,
      ← Real.rpow_mul hN0.le]
    congr 2; push_cast; ring
  rw [hNc]
  -- divisor and coefficient bounds
  have hτ8 : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ 8 * N → (n.divisors.card : ℝ) ≤ Tc * u := by
    intro n hn hnN
    have := tau8 η Cτ N hη0 (by linarith) hCτ hN1 hτ n hn hnN
    rw [hTc, hu]; exact this
  have hτW : ∀ n : ℕ, 1 ≤ n → n ≤ ⌊8 * W⌋₊ → (n.divisors.card : ℝ) ≤ Tc * u := by
    intro n hn hnW
    apply hτ8 n hn
    have : (n : ℝ) ≤ 8 * W := (Nat.cast_le.2 hnW).trans (Nat.floor_le (by positivity))
    linarith
  have hvb : ∀ n, ‖v n‖ ≤ Bη * u := fun n =>
    (hv η hη0 n).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hTu : 0 ≤ Tc * u := by positivity
  set G : ℝ := (Tc * u) * (Bη * u) with hGdef
  have hG0 : 0 ≤ G := by positivity
  have hGu : G = Gc * u ^ 2 := by rw [hGdef, hGc, hTc]; ring
  have hgT : ∀ w, ‖gT ψ W A v ⌊8 * W⌋₊ w‖ ≤ G := fun w =>
    gT_bound ψ hψ W A v _ (Bη * u) (Tc * u) hvb (by positivity) hTu hτW w
  have hterm : ∀ q z, ‖coreInner ψ W ξ θ A v q z (bq q)‖ ≤ ⌊8 * W⌋₊ * G := fun q z =>
    coreInner_bound ψ hψ W ξ θ A v q z (bq q) (Bη * u) (Tc * u) hvb (by positivity) hTu hτW
  have hM8 : (⌊8 * W⌋₊ : ℝ) ≤ 8 * W := Nat.floor_le (by positivity)
  have hS0 : 0 ≤ coreSum ψ A B C Q ξ θ v bq := by
    unfold coreSum
    exact Finset.sum_nonneg (fun q _ => Finset.sum_nonneg (fun z _ => norm_nonneg _))
  have hcs : coreSum ψ A B C Q ξ θ v bq =
      ∑ q ∈ Spec.dyadic Q, ∑ z ∈ zRange C q, ‖coreInner ψ W ξ θ A v q z (bq q)‖ := rfl
  have hdyQ : ((Spec.dyadic Q).card : ℝ) ≤ 2 * Q := card_dyadic Q hQ1
  have hzC : ∀ q, ((zRange C q).card : ℝ) ≤ 2 * C := card_zRange C hC
  by_cases hlarge : 4 ≤ N ^ (σ / 2) ∧ 2 ≤ N ^ (ρ / 4)
  · obtain ⟨hl1, hl2⟩ := hlarge
    -- Cauchy
    have h1 := cauchy (Spec.dyadic Q) (zRange C)
      (fun q z => ‖coreInner ψ W ξ θ A v q z (bq q)‖)
    rw [← hcs] at h1
    have hZ : ∑ q ∈ Spec.dyadic Q, ((zRange C q).card : ℝ) ≤ 4 * Q * C := by
      calc ∑ q ∈ Spec.dyadic Q, ((zRange C q).card : ℝ) ≤ ∑ q ∈ Spec.dyadic Q, 2 * C :=
            Finset.sum_le_sum (fun q _ => hzC q)
        _ = ((Spec.dyadic Q).card : ℝ) * (2 * C) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 2 * Q * (2 * C) := mul_le_mul_of_nonneg_right hdyQ (by positivity)
        _ = 4 * Q * C := by ring
    have hS2 : 0 ≤ ∑ q ∈ Spec.dyadic Q, ∑ z ∈ zRange C q,
        ‖coreInner ψ W ξ θ A v q z (bq q)‖ ^ 2 :=
      Finset.sum_nonneg (fun q _ => Finset.sum_nonneg (fun z _ => by positivity))
    set D0 : ℝ := C * N ^ (-ρ) with hD0
    have h2 := sumsq_split ψ W ξ θ A D0 C Q v bq hC0.le hCQ hb
    -- diagonal
    have hDg : ∑ q ∈ Spec.dyadic Q, ∑ w ∈ Icc (1 : ℤ) ⌊8 * W⌋₊, ‖gT ψ W A v ⌊8 * W⌋₊ w‖ ^ 2
        ≤ 16 * Q * W * G ^ 2 := by
      have hin : ∀ q ∈ Spec.dyadic Q, ∑ w ∈ Icc (1 : ℤ) ⌊8 * W⌋₊, ‖gT ψ W A v ⌊8 * W⌋₊ w‖ ^ 2
          ≤ 8 * W * G ^ 2 := by
        intro q _
        calc ∑ w ∈ Icc (1 : ℤ) ⌊8 * W⌋₊, ‖gT ψ W A v ⌊8 * W⌋₊ w‖ ^ 2
            ≤ ∑ w ∈ Icc (1 : ℤ) ⌊8 * W⌋₊, G ^ 2 :=
              Finset.sum_le_sum (fun w _ => pow_le_pow_left₀ (norm_nonneg _) (hgT w) 2)
          _ = (⌊8 * W⌋₊ : ℝ) * G ^ 2 := by
              rw [Finset.sum_const, Int.card_Icc, nsmul_eq_mul]; simp
          _ ≤ 8 * W * G ^ 2 := mul_le_mul_of_nonneg_right hM8 (by positivity)
      calc _ ≤ ∑ q ∈ Spec.dyadic Q, 8 * W * G ^ 2 := Finset.sum_le_sum hin
        _ = ((Spec.dyadic Q).card : ℝ) * (8 * W * G ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 2 * Q * (8 * W * G ^ 2) := mul_le_mul_of_nonneg_right hdyQ (by positivity)
        _ = 16 * Q * W * G ^ 2 := by ring
    -- h-range counts
    have hhq : ∀ q ∈ Spec.dyadic Q, ((hRange W q).card : ℝ) ≤ 16 * W / Q := by
      intro q hq
      obtain ⟨hqQ, hq1⟩ := mem_dyadic_ge Q hQ0.le q hq
      exact (hRange_card W hW0.le q hq1).trans (div_le_div_of_nonneg_left (by positivity) hQ0 hqQ.le)
    have hHs : ∑ q ∈ Spec.dyadic Q, ((hRange W q).card : ℝ) ≤ 32 * W := by
      calc _ ≤ ∑ q ∈ Spec.dyadic Q, 16 * W / Q := Finset.sum_le_sum hhq
        _ = ((Spec.dyadic Q).card : ℝ) * (16 * W / Q) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 2 * Q * (16 * W / Q) := mul_le_mul_of_nonneg_right hdyQ (by positivity)
        _ = 32 * W := by field_simp; ring
    have hHz : ∑ q ∈ Spec.dyadic Q, ((hRange W q).card : ℝ) * (zRange C q).card ≤ 64 * W * C := by
      calc _ ≤ ∑ q ∈ Spec.dyadic Q, 16 * W / Q * (2 * C) := by
            apply Finset.sum_le_sum; intro q hq
            exact mul_le_mul (hhq q hq) (hzC q) (by positivity) (by positivity)
        _ = ((Spec.dyadic Q).card : ℝ) * (16 * W / Q * (2 * C)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 2 * Q * (16 * W / Q * (2 * C)) := mul_le_mul_of_nonneg_right hdyQ (by positivity)
        _ = 64 * W * C := by field_simp; ring
    -- powers of `N`
    have hQ2b : Q ^ 2 / N ≤ N ^ (-ε * 2) := by
      have hq2 : Q ^ 2 ≤ N ^ ((1 / 2 - ε) * 2) := by
        rw [Real.rpow_mul hN0.le, Real.rpow_two]
        exact pow_le_pow_left₀ hQ0.le hQhi 2
      rw [div_le_iff₀ hN0]
      calc Q ^ 2 ≤ N ^ ((1 / 2 - ε) * 2) := hq2
        _ = N ^ (-ε * 2) * N := by
            rw [← Real.rpow_add_one hN0.ne']; congr 1; ring
    have hP : Q ^ 2 / N ≤ vv ^ 20 := by
      refine hQ2b.trans ?_
      have := rpow_neg_le N η (ε * 2) hN1 (by rw [hηdef]; linarith)
      rwa [show -ε * 2 = -(ε * 2) by ring]
    set X : ℝ := N ^ (-(ρ / 2)) with hX
    set Y : ℝ := N ^ (-c3) with hY
    set Zc : ℝ := N ^ (-(c2 / 2)) with hZc
    have hX0 : 0 ≤ X := by positivity
    have hZc0 : 0 < Zc := by positivity
    have hXv : X ≤ vv ^ 20 := rpow_neg_le N η _ hN1 (by rw [hηdef]; linarith)
    have hYv : Y ≤ vv ^ 20 := rpow_neg_le N η _ hN1 (by rw [hηdef]; linarith)
    have hZv : Zc ≤ vv ^ 20 := rpow_neg_le N η _ hN1 (by rw [hηdef]; linarith)
    -- small denominators
    set L0 : ℝ := C * X with hL0
    set E0 : ℝ := N ^ (ρ / 2) with hE0
    have hE00 : 0 < E0 := by positivity
    have hX1 : X ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith)
    have hL0C : L0 ≤ C := by rw [hL0]; exact mul_le_of_le_one_right hC0.le hX1
    have hNρ : N ^ (-ρ) ≤ X := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    have hD00 : 0 ≤ D0 := by positivity
    have hDE : D0 * E0 ≤ L0 := by
      rw [hD0, hE0, hL0, hX, mul_assoc, ← Real.rpow_add hN0]
      apply le_of_eq; congr 2; ring
    have hT : ∀ q ∈ Spec.dyadic Q, (q.divisors.card : ℝ) ≤ Tc * u := by
      intro q hq
      obtain ⟨hqQ, hq1⟩ := mem_dyadic_ge Q hQ0.le q hq
      apply hτ8 q hq1
      unfold Spec.dyadic at hq
      rw [Finset.mem_Ioc] at hq
      have : (q : ℝ) ≤ 2 * Q := (Nat.cast_le.2 hq.2).trans (Nat.floor_le (by positivity))
      linarith
    have hsm := small_total ψ W ξ θ A C Q D0 L0 E0 G (Tc * u) v bq hb hgT hC0 hCQ hL0C hE00
      hD00 hDE hT
    have hR : C / E0 + 2 * D0 ≤ 3 * C * X := by
      have e1 : C / E0 = C * X := by
        rw [hE0, hX, Real.rpow_neg hN0.le, div_eq_mul_inv]
      have e2 : D0 ≤ C * X := mul_le_mul_of_nonneg_left hNρ hC0.le
      rw [e1]; linarith
    -- `d3_bound`
    have hd3s : d3Sum ξ C Q L0 (hRange W) ≤ K3 * Y * W := by
      set Eof : ℕ → Finset ℤ := fun q => if Q < (q : ℝ) then hRange W q else ∅ with hEof
      have heq : d3Sum ξ C Q L0 (hRange W) = d3Sum ξ C Q L0 Eof := by
        unfold d3Sum
        refine Finset.sum_congr rfl (fun q hq => ?_)
        have := (mem_dyadic_ge Q hQ0.le q hq).1
        simp only [hEof, this, ↓reduceIte]
      have hE : ∀ q h, h ∈ Eof q → h ≠ 0 ∧ h.natAbs ≤ ⌊8 * (W / Q)⌋₊ := by
        intro q h hh
        simp only [hEof] at hh
        split_ifs at hh with hq
        · exact hRange_mem W Q hW0.le hQ0 q hq h hh
        · simp at hh
      have hL01 : 1 ≤ L0 := by
        have hCd : N ^ δ ≤ C := by
          refine le_trans ?_ hCQlo
          have : 1 ≤ Q ^ (1 / 2 : ℝ) := Real.one_le_rpow hQ1 (by norm_num)
          exact le_mul_of_one_le_left (Real.rpow_nonneg hN0.le δ) this
        have : 1 ≤ N ^ δ * X := by
          rw [hX, ← Real.rpow_add hN0]; exact Real.one_le_rpow hN1 (by linarith)
        calc 1 ≤ N ^ δ * X := this
          _ ≤ C * X := mul_le_mul_of_nonneg_right hCd hX0
      have hLN : L0 ≤ N := by
        have : C ≤ N := by rw [← hCW]; exact le_mul_of_one_le_right hC0.le hW1
        linarith
      have hk2 : X * N ^ (ρ / 4) ≤ 1 / 2 := by
        have e : X * N ^ (ρ / 4) = (N ^ (ρ / 4))⁻¹ := by
          rw [hX, ← Real.rpow_add hN0, ← Real.rpow_neg hN0.le]; congr 1; ring
        rw [e]
        rw [inv_le_comm₀ (by positivity) (by norm_num)]
        norm_num; exact hl2
      have hLC : L0 * N ^ (ρ / 4) ≤ C / 2 := by
        rw [hL0, mul_assoc]
        have := mul_le_mul_of_nonneg_left hk2 hC0.le
        linarith
      have hLQ : L0 * N ^ (ρ / 4) ≤ Q / 2 := by linarith
      have hKQ : N ^ (ρ / 4) ≤ 8 * (W / Q) := by
        have hNQ : N ^ (ε * 2) ≤ W / Q := by
          have h3 : N ^ (ε * 2) ≤ N / Q ^ 2 := by
            rw [le_div_iff₀ (by positivity)]
            have hq : Q ^ 2 ≤ N ^ (-ε * 2) * N := (div_le_iff₀ hN0).1 hQ2b
            calc N ^ (ε * 2) * Q ^ 2 ≤ N ^ (ε * 2) * (N ^ (-ε * 2) * N) :=
                  mul_le_mul_of_nonneg_left hq (Real.rpow_nonneg hN0.le _)
              _ = N := by
                  rw [← mul_assoc, ← Real.rpow_add hN0, show ε * 2 + -ε * 2 = 0 by ring,
                    Real.rpow_zero, one_mul]
          have h4 : N / Q ^ 2 ≤ W / Q := by
            rw [div_le_div_iff₀ (by positivity) hQ0, ← hCW]
            have : C * W * Q ≤ W * Q ^ 2 := by
              calc C * W * Q = C * (W * Q) := by ring
                _ ≤ Q * (W * Q) := mul_le_mul_of_nonneg_right hCQ (by positivity)
                _ = W * Q ^ 2 := by ring
            linarith
          linarith
        have : N ^ (ρ / 4) ≤ N ^ (ε * 2) := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
        linarith
      have hCKQ : C * (W / Q) * Q = N := by field_simp; linarith [hCW]
      have := hd3 N ξ Q (W / Q) C L0 Eof hN hH hl1 hL01 hLN hLQ hLC hKQ hCKQ hE
      rw [heq]
      calc d3Sum ξ C Q L0 Eof ≤ K3 * N ^ (-c3) * (Q * (W / Q)) := this
        _ = K3 * Y * W := by rw [hY]; field_simp
    have hd30 : 0 ≤ d3Sum ξ C Q L0 (hRange W) := by
      unfold d3Sum
      refine Finset.sum_nonneg (fun q _ => Finset.sum_nonneg (fun h _ =>
        Finset.sum_nonneg (fun m _ => TernaryD3Aux.saw_nonneg _ _ ?_)))
      positivity
    -- large denominators via (Q2)
    set s : ℝ := Q / (W * Zc) with hsdef
    have hs0 : 0 < s := by positivity
    have hlg := large_total ψ W ξ θ A D0 C Q s v bq hs0 hC0.le hCQ hb
    have hVb : Vsum ψ A W Q D0 v ≤ K2' * W ^ 2 * (N / Q ^ 2) * Zc ^ 2 := by
      have := hV N A B C Q hN hA hB hC hABC hQlo hQhi hCQlo hCQ hAup v hv
      have hz2 : N ^ (-c2) = Zc ^ 2 := by
        rw [hZc, ← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; congr 1; push_cast; ring
      rw [hz2] at this
      refine this.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    have hd3' : d3Sum ξ C Q L0 (hRange W) ≤ K3' * Y * W :=
      hd3s.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (by positivity)) hW0.le)
    have hchain := chain_alg _ _ _ _ _ _ N Q C W G (Tc * u) (C / E0 + 2 * D0)
      (d3Sum ξ C Q L0 (hRange W)) (Vsum ψ A W Q D0 v) s _ _ K3' K2' X Y Zc
      (⌊8 * W⌋₊ : ℝ) hQ0 hC0 hW0 hTu hZc0 hX0 hCW rfl h1 hZ hS2 h2 hDg hM8 hsm hd3' hR hHs
      (by positivity) (Finset.sum_nonneg (fun _ _ => by positivity)) hd30 hlg hVb hHz
    have hexp := expo_bound u vv Gc Tc G (Tc * u) (Q ^ 2 / N) X Y Zc K3' K2' huv hvv0 hvv1 hG0
      hGu.le hTu le_rfl (by positivity) hP hX0 hXv (by positivity) hYv hZc0.le hZv
      (le_max_right _ _) (le_max_right _ _)
    have hsq : coreSum ψ A B C Q ξ θ v bq ^ 2 ≤ (K * (N * vv ^ 6)) ^ 2 := by
      refine hchain.trans ?_
      have hKb0 : Kb ≤ K ^ 2 := hKb.trans (le_self_pow₀ hK1 two_ne_zero)
      calc N ^ 2 * (64 * (Q ^ 2 / N) * G ^ 2 + 96 * K3' * G ^ 2 * (Tc * u) ^ 2 * Y +
            3072 * G ^ 2 * (Tc * u) ^ 3 * X + (2 * K2' + 128) * Zc)
          ≤ N ^ 2 * (Kb * vv ^ 12) := mul_le_mul_of_nonneg_left hexp (by positivity)
        _ ≤ N ^ 2 * (K ^ 2 * vv ^ 12) := by gcongr
        _ = (K * (N * vv ^ 6)) ^ 2 := by ring
    exact (pow_le_pow_iff_left₀ hS0 (by positivity) two_ne_zero).1 hsq
  · -- small `N`: the trivial bound
    have hNN1 : N ≤ N1 := by
      have h4 : 0 ≤ (4 : ℝ) ^ (2 / σ) := by positivity
      have h2' : 0 ≤ (2 : ℝ) ^ (4 / ρ) := by positivity
      rcases not_and_or.1 hlarge with h | h
      · push Not at h
        have : N < (4 : ℝ) ^ (2 / σ) := by
          have e : N = (N ^ (σ / 2)) ^ (2 / σ) := by
            rw [← Real.rpow_mul hN0.le]; field_simp; simp
          rw [e]; exact Real.rpow_lt_rpow (by positivity) h (by positivity)
        linarith
      · push Not at h
        have : N < (2 : ℝ) ^ (4 / ρ) := by
          have e : N = (N ^ (ρ / 4)) ^ (4 / ρ) := by
            rw [← Real.rpow_mul hN0.le]; field_simp; simp
          rw [e]; exact Real.rpow_lt_rpow (by positivity) h (by positivity)
        linarith
    have hub : u ≤ N := by
      have := Real.rpow_le_rpow_of_exponent_le hN1 (show η ≤ 1 by linarith)
      rwa [Real.rpow_one] at this
    have hGc0 : 0 ≤ Gc := by positivity
    have htriv : coreSum ψ A B C Q ξ θ v bq ≤ 32 * Gc * N ^ 4 := by
      rw [hcs]
      calc ∑ q ∈ Spec.dyadic Q, ∑ z ∈ zRange C q, ‖coreInner ψ W ξ θ A v q z (bq q)‖
          ≤ ∑ q ∈ Spec.dyadic Q, ∑ z ∈ zRange C q, 8 * W * G :=
            Finset.sum_le_sum (fun q _ => Finset.sum_le_sum (fun z _ =>
              (hterm q z).trans (mul_le_mul_of_nonneg_right hM8 hG0)))
        _ = ∑ q ∈ Spec.dyadic Q, ((zRange C q).card : ℝ) * (8 * W * G) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ q ∈ Spec.dyadic Q, 2 * C * (8 * W * G) :=
            Finset.sum_le_sum (fun q _ => mul_le_mul_of_nonneg_right (hzC q) (by positivity))
        _ = ((Spec.dyadic Q).card : ℝ) * (2 * C * (8 * W * G)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 2 * Q * (2 * C * (8 * W * G)) := mul_le_mul_of_nonneg_right hdyQ (by positivity)
        _ = 32 * Q * (C * W) * G := by ring
        _ ≤ 32 * N * N * (Gc * N ^ 2) := by
            rw [hCW, hGu]
            have : u ^ 2 ≤ N ^ 2 := pow_le_pow_left₀ (by positivity) hub 2
            have := mul_le_mul_of_nonneg_left this hGc0
            have hQNN : 32 * Q * N ≤ 32 * N * N := by
              have := mul_le_mul_of_nonneg_right hQN hN0.le; linarith
            exact mul_le_mul hQNN this (by positivity) (by positivity)
        _ = 32 * Gc * N ^ 4 := by ring
    have hN4 : N ^ 4 ≤ N1 ^ 4 := pow_le_pow_left₀ hN0.le hNN1 4
    have h1N : 1 ≤ N * vv ^ 6 := by
      rw [← hNc]; exact Real.one_le_rpow hN1 (by linarith)
    calc coreSum ψ A B C Q ξ θ v bq ≤ 32 * Gc * N ^ 4 := htriv
      _ ≤ 32 * Gc * N1 ^ 4 := mul_le_mul_of_nonneg_left hN4 (by positivity)
      _ ≤ K := hKs
      _ = K * 1 := (mul_one K).symm
      _ ≤ K * (N * vv ^ 6) := mul_le_mul_of_nonneg_left h1N (by linarith)

end DigitSums.H1
