import Mathlib
import DigitSums.H1.Defs
import DigitSums.H1.RecurrenceLinear
import DigitSums.H1.RecurrenceQuadratic
import DigitSums.H1.DiophantineMean
import DigitSums.H1.TwoFactorMean

open Finset
open scoped BigOperators
noncomputable section
namespace DigitSums.H1

namespace QuarterD3Aux
open TwoFactorMeanAux

lemma inner_split (J E ξ w : ℝ) (M : ℕ) (hJ : 0 < J) (hE : 0 < E) :
    (∑ h ∈ Finset.Icc 1 M, sawMin J (w * h * ξ)) ≤
      (((Finset.Icc 1 M).filter (fun h : ℕ => Spec.dnint (w * h * ξ) ≤ E)).card : ℝ)
        + M * (1 / (J * E)) := by
  have e : ∀ h : ℕ, w * h * ξ = (h : ℝ) * (w * ξ) := fun h => by ring
  simp only [e]
  exact DiophantineMeanAux.sum_le_split J E _ M hJ hE

lemma per_v (a K E ξ w : ℝ) (ha : 1 ≤ a) (hE : 0 ≤ E) (hK : 8 * a < K) (hTE : 96 * a * E ≤ 1)
    (hcard : K / (4 * a) ≤ (((Finset.Icc 1 ⌊K⌋₊).filter
        (fun h : ℕ => Spec.dnint (w * h * ξ) ≤ E)).card : ℝ)) :
    ∃ r : ℕ, 1 ≤ r ∧ (r : ℝ) ≤ 2 * (4 * a) ∧
      Spec.dnint (r * (w * ξ)) ≤ 24 * (4 * a) ^ 2 * E / K := by
  set F := (Finset.Icc 1 ⌊K⌋₊).filter (fun h : ℕ => Spec.dnint (w * h * ξ) ≤ E) with hF
  set S : Finset ℤ := F.map Nat.castEmbedding with hS
  have hScard : (S.card : ℝ) = F.card := by rw [hS, Finset.card_map]
  have hK0 : 0 ≤ K := by linarith
  have hmem : ∀ x ∈ S, (0:ℝ) ≤ (x : ℝ) ∧ (x : ℝ) ≤ 0 + K ∧
      Spec.dnint ((w * ξ) * x + 0) ≤ E := by
    intro x hx
    rw [hS, Finset.mem_map] at hx
    obtain ⟨j, hj, rfl⟩ := hx
    rw [hF, Finset.mem_filter, Finset.mem_Icc] at hj
    have hjc : ((Nat.castEmbedding j : ℤ) : ℝ) = (j : ℝ) := by simp
    rw [hjc]
    refine ⟨by positivity, ?_, ?_⟩
    · have h1 : (j : ℝ) ≤ ⌊K⌋₊ := by exact_mod_cast hj.1.2
      have h2 : (⌊K⌋₊ : ℝ) ≤ K := Nat.floor_le hK0
      linarith
    · have e : (w * ξ) * j + 0 = w * j * ξ := by ring
      rw [e]; exact hj.2
  exact RecurrenceQuadraticAux.lin_gen K E (4 * a) (w * ξ) 0 0 (by linarith) hE (by linarith)
    (by nlinarith) S hmem (by rw [hScard]; exact hcard)

lemma per_m (a K E0 ξ μ R : ℝ) (ha : 1 ≤ a) (hE0 : 0 ≤ E0) (hK : 8 * a < K)
    (hTE : 96 * a * E0 ≤ 1) (hR1 : 1 ≤ R) (hR : 32 * a ^ 2 < R)
    (hTE2 : 24 * (16 * a ^ 2) * (24 * (4 * a) ^ 2 * E0 / K) ≤ 1)
    (hsum : R * K / a ≤ ∑ v ∈ Spec.dyadic R, (((Finset.Icc 1 ⌊K⌋₊).filter
        (fun h : ℕ => Spec.dnint (μ * v * h * ξ) ≤ E0)).card : ℝ)) :
    ∃ j : ℕ, 1 ≤ j ∧ (j : ℝ) ≤ 256 * a ^ 3 ∧
      Spec.dnint (j * (μ * ξ)) ≤
        24 * (16 * a ^ 2) ^ 2 * (24 * (4 * a) ^ 2 * E0 / K) / R := by
  have ha0 : 0 < a := by linarith
  have hK0 : 0 < K := by nlinarith
  have hR0 : 0 < R := by linarith
  set D := Spec.dyadic R with hD
  set f : ℕ → ℝ := fun v => (((Finset.Icc 1 ⌊K⌋₊).filter
        (fun h : ℕ => Spec.dnint (μ * v * h * ξ) ≤ E0)).card : ℝ) with hfdef
  have hf : ∀ v ∈ D, f v ≤ K := by
    intro v _
    have h1 : f v ≤ ((Finset.Icc 1 ⌊K⌋₊).card : ℝ) := by
      simp only [hfdef]; exact_mod_cast Finset.card_filter_le _ _
    rw [Nat.card_Icc, Nat.add_sub_cancel] at h1
    exact le_trans h1 (Nat.floor_le hK0.le)
  have hDc := card_dyadic_le R hR1
  have hθ : (D.card : ℝ) * (K / (4 * a)) ≤ R * K / (2 * a) := by
    have : (D.card : ℝ) * (K / (4 * a)) ≤ (2 * R) * (K / (4 * a)) :=
      mul_le_mul_of_nonneg_right hDc (by positivity)
    have e : (2 * R) * (K / (4 * a)) = R * K / (2 * a) := by field_simp; ring
    linarith
  have hsum' : (D.card : ℝ) * (K / (4 * a)) + R * K / (2 * a) ≤ ∑ v ∈ D, f v := by
    have e : R * K / a = R * K / (2 * a) + R * K / (2 * a) := by field_simp; ring
    have : ∑ v ∈ D, f v = ∑ v ∈ Spec.dyadic R, (((Finset.Icc 1 ⌊K⌋₊).filter
        (fun h : ℕ => Spec.dnint (μ * v * h * ξ) ≤ E0)).card : ℝ) := rfl
    linarith
  have hgood := good_card D f K (K / (4 * a)) (R * K / (2 * a)) hf (by positivity) hsum'
  set G := D.filter (fun v => K / (4 * a) ≤ f v) with hGdef
  have hGc : R / (2 * a) ≤ (G.card : ℝ) := by
    have e : R * K / (2 * a) = (R / (2 * a)) * K := by field_simp
    rw [e] at hgood
    exact le_of_mul_le_mul_right hgood hK0
  set E1 : ℝ := 24 * (4 * a) ^ 2 * E0 / K with hE1
  have step1 : ∀ v : ℕ, ∃ r : ℕ, v ∈ G → (1 ≤ r ∧ (r : ℝ) ≤ 2 * (4 * a) ∧
      Spec.dnint (r * ((μ * v) * ξ)) ≤ E1) := by
    intro v
    by_cases hv : v ∈ G
    · have hv' := (Finset.mem_filter.mp hv).2
      obtain ⟨r, h1, h2, h3⟩ := per_v a K E0 ξ (μ * v) ha hE0 hK hTE hv'
      exact ⟨r, fun _ => ⟨h1, h2, h3⟩⟩
    · exact ⟨1, fun h' => absurd h' hv⟩
  choose r hr using step1
  set M : ℕ := ⌊2 * (4 * a)⌋₊ with hMdef
  have hM1 : 1 ≤ M := Nat.le_floor (by push_cast; linarith)
  have hMle : (M : ℝ) ≤ 2 * (4 * a) := Nat.floor_le (by positivity)
  have hmaps : ∀ v ∈ G, r v ∈ Finset.Icc 1 M := by
    intro v hv
    obtain ⟨h1, h2, _⟩ := hr v hv
    exact Finset.mem_Icc.mpr ⟨h1, Nat.le_floor h2⟩
  have hne : (Finset.Icc 1 M).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_refl _, hM1⟩⟩
  have hb : (Finset.Icc 1 M).card • (R / (16 * a ^ 2)) ≤ (G.card : ℝ) := by
    rw [nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
    have e : 2 * (4 * a) * (R / (16 * a ^ 2)) = R / (2 * a) := by field_simp; ring
    calc (M : ℝ) * (R / (16 * a ^ 2)) ≤ 2 * (4 * a) * (R / (16 * a ^ 2)) :=
          mul_le_mul_of_nonneg_right hMle (by positivity)
      _ = R / (2 * a) := e
      _ ≤ G.card := hGc
  obtain ⟨k, hkM, hkH⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to hmaps hne hb
  have hk := Finset.mem_Icc.mp hkM
  have hkR : (k : ℝ) ≤ 2 * (4 * a) := le_trans (by exact_mod_cast hk.2) hMle
  set H := G.filter (fun v => r v = k) with hHdef
  set S : Finset ℤ := H.map Nat.castEmbedding with hS
  have hScard : (S.card : ℝ) = H.card := by rw [hS, Finset.card_map]
  have hE1nn : 0 ≤ E1 := by rw [hE1]; positivity
  have hmem : ∀ x ∈ S, R ≤ (x : ℝ) ∧ (x : ℝ) ≤ R + R ∧
      Spec.dnint (((k : ℝ) * (μ * ξ)) * x + 0) ≤ E1 := by
    intro x hx
    rw [hS, Finset.mem_map] at hx
    obtain ⟨v, hv, rfl⟩ := hx
    have hvc : ((Nat.castEmbedding v : ℤ) : ℝ) = (v : ℝ) := by simp
    rw [hvc]
    have hv' := Finset.mem_filter.mp hv
    have hvD := (Finset.mem_filter.mp hv'.1).1
    obtain ⟨b1, b2⟩ := mem_dyadic_bounds R hR0.le v hvD
    refine ⟨b1, b2, ?_⟩
    obtain ⟨_, _, h3⟩ := hr v hv'.1
    rw [hv'.2] at h3
    have e : ((k : ℝ) * (μ * ξ)) * (v : ℝ) + 0 = (k : ℝ) * ((μ * v) * ξ) := by ring
    rw [e]; exact h3
  have hT1 : (1:ℝ) ≤ 16 * a ^ 2 := by nlinarith
  obtain ⟨r2, hr21, hr22, hr23⟩ := RecurrenceQuadraticAux.lin_gen R E1 (16 * a ^ 2)
    ((k : ℝ) * (μ * ξ)) 0 R hT1 hE1nn (by linarith) hTE2 S hmem (by rw [hScard]; exact hkH)
  refine ⟨r2 * k, Nat.mul_le_mul hr21 hk.1, ?_, ?_⟩
  · push_cast
    have h1 : (r2 : ℝ) * k ≤ (2 * (16 * a ^ 2)) * (2 * (4 * a)) :=
      mul_le_mul hr22 hkR (by positivity) (by positivity)
    nlinarith
  · have e : ((r2 * k : ℕ) : ℝ) * (μ * ξ) = (r2 : ℝ) * ((k : ℝ) * (μ * ξ)) := by push_cast; ring
    rw [e]; exact hr23

lemma bump (a c : ℝ) (n : ℕ) (hc : 0 ≤ c) (h : c ≤ a) : c * a ^ n ≤ a ^ (n + 1) := by
  have ha : 0 ≤ a := le_trans hc h
  calc c * a ^ n ≤ a * a ^ n := mul_le_mul_of_nonneg_right h (pow_nonneg ha n)
    _ = a ^ (n + 1) := by ring

set_option maxRecDepth 20000 in
lemma core (Cq Cq' : ℝ) (hCq : 0 < Cq) (hCq' : 0 < Cq')
    (hrec : ∀ (X E T β γ c x0 : ℝ), 2 ≤ T → 0 < E → Cq * T ^ 6 ≤ X → Cq * T ^ 6 ≤ E⁻¹ →
      ∀ S : Finset ℤ,
      (∀ x ∈ S, x0 ≤ (x : ℝ) ∧ (x : ℝ) ≤ x0 + X ∧ Spec.dnint (β * x ^ 2 + γ * x + c) ≤ E) →
      X / T ≤ (S.card : ℝ) →
      ∃ k : ℕ, 1 ≤ k ∧ (k : ℝ) ≤ Cq' * T ^ 6 ∧ Spec.dnint (k * β) ≤ Cq' * T ^ 12 * E / X ^ 2)
    (a N ξ L Q K C : ℝ) (ha : 2 ^ 120 * (1 + Cq) ^ 2 * (1 + Cq') ≤ a) (hN : 0 < N)
    (hH : Spec.heightAtLeast N ξ (a ^ 56)) (hL : 1 ≤ L) (hQ : L * a ^ 56 ≤ Q)
    (hC : L * a ^ 56 ≤ C) (hK : a ^ 56 ≤ K) (hNP : N ≤ C * K * Q) :
    (∑ m ∈ Spec.dyadic L, ∑ v ∈ Spec.dyadic (Q / L), (((Finset.Icc 1 ⌊K⌋₊).filter
        (fun h : ℕ => Spec.dnint ((m : ℝ) ^ 2 * v * h * ξ) ≤ a * L / C)).card : ℝ))
      < 4 * Q * K / a := by
  by_contra hcon
  push Not at hcon
  -- constants
  have hP1 : (1:ℝ) ≤ (1 + Cq) ^ 2 := by nlinarith
  have hPq : Cq ≤ (1 + Cq) ^ 2 := by nlinarith
  have hPq2 : Cq ^ 2 ≤ (1 + Cq) ^ 2 := by nlinarith
  have hP'1 : (1:ℝ) ≤ 1 + Cq' := by linarith
  have hA1 : ∀ x : ℝ, 0 ≤ x → x ≤ (1 + Cq) ^ 2 → 2 ^ 120 * x ≤ a := by
    intro x hx hxle
    have h1 : 2 ^ 120 * x ≤ 2 ^ 120 * (1 + Cq) ^ 2 := by linarith
    have h2 : 2 ^ 120 * (1 + Cq) ^ 2 * 1 ≤ 2 ^ 120 * (1 + Cq) ^ 2 * (1 + Cq') :=
      mul_le_mul_of_nonneg_left hP'1 (by positivity)
    linarith
  have haBig : (2:ℝ) ^ 120 ≤ a := by have := hA1 1 (by norm_num) hP1; linarith
  have haCq : 2 ^ 120 * Cq ≤ a := hA1 Cq hCq.le hPq
  have haCq2 : 2 ^ 120 * Cq ^ 2 ≤ a := hA1 (Cq ^ 2) (by positivity) hPq2
  have haCq' : 2 ^ 120 * Cq' ≤ a := by
    have h1 : 2 ^ 120 * Cq' ≤ 2 ^ 120 * (1 + Cq') := by linarith
    have h2 : 2 ^ 120 * 1 * (1 + Cq') ≤ 2 ^ 120 * (1 + Cq) ^ 2 * (1 + Cq') :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP1 (by positivity)) (by positivity)
    linarith
  have ha1 : 1 ≤ a := by linarith
  have ha0 : 0 < a := by linarith
  have pw : ∀ n m : ℕ, n ≤ m → a ^ n ≤ a ^ m := fun n m h => pow_le_pow_right₀ ha1 h
  have hL0 : 0 < L := by linarith
  have ha56 : 0 < a ^ 56 := by positivity
  have hQ0 : 0 < Q := lt_of_lt_of_le (by positivity) hQ
  have hC0 : 0 < C := lt_of_lt_of_le (by positivity) hC
  have hK0 : 0 < K := lt_of_lt_of_le ha56 hK
  have hR56 : a ^ 56 ≤ Q / L := by rw [le_div_iff₀ hL0]; linarith
  have hR1 : 1 ≤ Q / L := le_trans (one_le_pow₀ ha1) hR56
  -- per_m hypotheses
  have h8 : 8 * a < K := by
    have h1 : 8 * a < a ^ 2 := by rw [sq]; exact mul_lt_mul_of_pos_right (by linarith) ha0
    have h2 := pw 2 56 (by norm_num)
    linarith
  have hTE : 96 * a * (a * L / C) ≤ 1 := by
    rw [show 96 * a * (a * L / C) = (96 * a ^ 2 * L) / C by ring, div_le_one hC0]
    have h1 : 96 * a ^ 2 ≤ a ^ 3 := bump a 96 2 (by norm_num) (by linarith)
    have h2 := pw 3 56 (by norm_num)
    calc 96 * a ^ 2 * L ≤ a ^ 56 * L := mul_le_mul_of_nonneg_right (le_trans h1 h2) hL0.le
      _ ≤ C := by rw [mul_comm]; exact hC
  have hR32 : 32 * a ^ 2 < Q / L := by
    have h1 : 32 * a ^ 2 < a ^ 3 := by
      rw [show a ^ 3 = a * a ^ 2 by ring]
      exact mul_lt_mul_of_pos_right (by linarith) (by positivity)
    have h2 := pw 3 56 (by norm_num)
    linarith
  have hTE2 : 24 * (16 * a ^ 2) * (24 * (4 * a) ^ 2 * (a * L / C) / K) ≤ 1 := by
    rw [show 24 * (16 * a ^ 2) * (24 * (4 * a) ^ 2 * (a * L / C) / K)
      = (147456 * a ^ 5 * L) / (C * K) by field_simp; ring, div_le_one (by positivity)]
    have h1 : 147456 * a ^ 5 ≤ a ^ 6 := bump a 147456 5 (by norm_num) (by linarith)
    have h2 := pw 6 56 (by norm_num)
    have h3 : L * a ^ 56 * 1 ≤ C * K := mul_le_mul hC (le_trans (one_le_pow₀ ha1) hK)
      (by norm_num) hC0.le
    calc 147456 * a ^ 5 * L ≤ a ^ 56 * L := mul_le_mul_of_nonneg_right (le_trans h1 h2) hL0.le
      _ = L * a ^ 56 * 1 := by ring
      _ ≤ C * K := h3
  -- E2
  set E2 : ℝ := 24 * (16 * a ^ 2) ^ 2 * (24 * (4 * a) ^ 2 * (a * L / C) / K) / (Q / L) with hE2
  have hE2eq : E2 = 2359296 * a ^ 7 * L ^ 2 / (C * K * Q) := by
    rw [hE2]; field_simp; ring
  have hE2pos : 0 < E2 := by rw [hE2eq]; positivity
  have hNE2 : N * E2 ≤ 2359296 * a ^ 7 * L ^ 2 := by
    rw [hE2eq, mul_div_assoc', div_le_iff₀ (by positivity)]
    have : 0 ≤ 2359296 * a ^ 7 * L ^ 2 := by positivity
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left hNP this
  -- level 1: good m
  set D := Spec.dyadic L with hD
  set D2 := Spec.dyadic (Q / L) with hD2
  set g : ℕ → ℝ := fun m => ∑ v ∈ D2, (((Finset.Icc 1 ⌊K⌋₊).filter
        (fun h : ℕ => Spec.dnint ((m : ℝ) ^ 2 * v * h * ξ) ≤ a * L / C)).card : ℝ) with hgdef
  have hD2c := card_dyadic_le (Q / L) hR1
  have hDc := card_dyadic_le L hL
  have hg : ∀ m ∈ D, g m ≤ 2 * (Q / L) * K := by
    intro m _
    have h1 : g m ≤ D2.card • K := by
      apply Finset.sum_le_card_nsmul
      intro v _
      have h1 : (((Finset.Icc 1 ⌊K⌋₊).filter
          (fun h : ℕ => Spec.dnint ((m : ℝ) ^ 2 * v * h * ξ) ≤ a * L / C)).card : ℝ)
          ≤ ((Finset.Icc 1 ⌊K⌋₊).card : ℝ) := by exact_mod_cast Finset.card_filter_le _ _
      rw [Nat.card_Icc, Nat.add_sub_cancel] at h1
      exact le_trans h1 (Nat.floor_le hK0.le)
    rw [nsmul_eq_mul] at h1
    have h2 : (D2.card : ℝ) * K ≤ 2 * (Q / L) * K := mul_le_mul_of_nonneg_right hD2c hK0.le
    linarith
  have hsum1 : (D.card : ℝ) * (Q / L * K / a) + 2 * Q * K / a ≤ ∑ m ∈ D, g m := by
    have h1 : (D.card : ℝ) * (Q / L * K / a) ≤ (2 * L) * (Q / L * K / a) :=
      mul_le_mul_of_nonneg_right hDc (by positivity)
    have e : (2 * L) * (Q / L * K / a) = 2 * Q * K / a := by field_simp
    have e2 : 4 * Q * K / a = 2 * Q * K / a + 2 * Q * K / a := by ring
    have : ∑ m ∈ D, g m = ∑ m ∈ Spec.dyadic L, ∑ v ∈ Spec.dyadic (Q / L),
        (((Finset.Icc 1 ⌊K⌋₊).filter
        (fun h : ℕ => Spec.dnint ((m : ℝ) ^ 2 * v * h * ξ) ≤ a * L / C)).card : ℝ) := rfl
    linarith
  have hgood := good_card D g (2 * (Q / L) * K) (Q / L * K / a) (2 * Q * K / a) hg
    (by positivity) hsum1
  set G := D.filter (fun m => Q / L * K / a ≤ g m) with hGdef
  have hGc : L / a ≤ (G.card : ℝ) := by
    have e : 2 * Q * K / a = (L / a) * (2 * (Q / L) * K) := by field_simp
    rw [e] at hgood
    exact le_of_mul_le_mul_right hgood (by positivity)
  have step : ∀ m : ℕ, ∃ j : ℕ, m ∈ G → (1 ≤ j ∧ (j : ℝ) ≤ 256 * a ^ 3 ∧
      Spec.dnint (j * ((m : ℝ) ^ 2 * ξ)) ≤ E2) := by
    intro m
    by_cases hm : m ∈ G
    · have hm' := (Finset.mem_filter.mp hm).2
      obtain ⟨j, h1, h2, h3⟩ := per_m a K (a * L / C) ξ ((m : ℝ) ^ 2) (Q / L) ha1
        (by positivity) h8 hTE hR1 hR32 hTE2 hm'
      exact ⟨j, fun _ => ⟨h1, h2, h3⟩⟩
    · exact ⟨1, fun h' => absurd h' hm⟩
  choose j hj using step
  set M : ℕ := ⌊256 * a ^ 3⌋₊ with hMdef
  have hM1 : 1 ≤ M := Nat.le_floor (by have := one_le_pow₀ (n := 3) ha1; push_cast; linarith)
  have hMle : (M : ℝ) ≤ 256 * a ^ 3 := Nat.floor_le (by positivity)
  have hmaps : ∀ m ∈ G, j m ∈ Finset.Icc 1 M := by
    intro m hm
    obtain ⟨h1, h2, _⟩ := hj m hm
    exact Finset.mem_Icc.mpr ⟨h1, Nat.le_floor h2⟩
  have hne : (Finset.Icc 1 M).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_refl _, hM1⟩⟩
  have hb : (Finset.Icc 1 M).card • (L / (256 * a ^ 4)) ≤ (G.card : ℝ) := by
    rw [nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
    have e : 256 * a ^ 3 * (L / (256 * a ^ 4)) = L / a := by field_simp
    calc (M : ℝ) * (L / (256 * a ^ 4)) ≤ 256 * a ^ 3 * (L / (256 * a ^ 4)) :=
          mul_le_mul_of_nonneg_right hMle (by positivity)
      _ = L / a := e
      _ ≤ G.card := hGc
  obtain ⟨k, hkM, hkH⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to hmaps hne hb
  have hk := Finset.mem_Icc.mp hkM
  have hkR : (k : ℝ) ≤ 256 * a ^ 3 := le_trans (by exact_mod_cast hk.2) hMle
  set H := G.filter (fun m => j m = k) with hHdef
  have hHmem : ∀ m ∈ H, L ≤ (m : ℝ) ∧ (m : ℝ) ≤ L + L ∧
      Spec.dnint ((k : ℝ) * ((m : ℝ) ^ 2 * ξ)) ≤ E2 := by
    intro m hm
    have hm' := Finset.mem_filter.mp hm
    have hmD := (Finset.mem_filter.mp hm'.1).1
    obtain ⟨b1, b2⟩ := mem_dyadic_bounds L hL0.le m hmD
    obtain ⟨_, _, h3⟩ := hj m hm'.1
    rw [hm'.2] at h3
    exact ⟨b1, b2, h3⟩
  set T : ℝ := 256 * a ^ 4 with hT
  have eT6 : T ^ 6 = 2 ^ 48 * a ^ 24 := by rw [hT]; ring
  have eT12 : T ^ 12 = 2 ^ 96 * a ^ 48 := by rw [hT]; ring
  by_cases hsmall : Cq * T ^ 6 ≤ L
  · -- quadratic recurrence in m
    set S : Finset ℤ := H.map Nat.castEmbedding with hS
    have hScard : (S.card : ℝ) = H.card := by rw [hS, Finset.card_map]
    have hmem : ∀ x ∈ S, L ≤ (x : ℝ) ∧ (x : ℝ) ≤ L + L ∧
        Spec.dnint ((k : ℝ) * ξ * x ^ 2 + 0 * x + 0) ≤ E2 := by
      intro x hx
      rw [hS, Finset.mem_map] at hx
      obtain ⟨m, hm, rfl⟩ := hx
      have hmc : ((Nat.castEmbedding m : ℤ) : ℝ) = (m : ℝ) := by simp
      rw [hmc]
      obtain ⟨b1, b2, b3⟩ := hHmem m hm
      refine ⟨b1, b2, ?_⟩
      have e : (k : ℝ) * ξ * (m : ℝ) ^ 2 + 0 * (m : ℝ) + 0 = (k : ℝ) * ((m : ℝ) ^ 2 * ξ) := by
        ring
      rw [e]; exact b3
    have hT2 : (2 : ℝ) ≤ T := by
      have := one_le_pow₀ (n := 4) ha1; rw [hT]; linarith
    have hEinv : Cq * T ^ 6 ≤ E2⁻¹ := by
      rw [hE2eq, inv_div, le_div_iff₀ (by positivity), eT6]
      have e : Cq * (2 ^ 48 * a ^ 24) * (2359296 * a ^ 7 * L ^ 2)
          = (2 ^ 48 * 2359296 * Cq) * a ^ 31 * L ^ 2 := by ring
      rw [e]
      have h1 : (2 ^ 48 * 2359296 * Cq) * a ^ 31 ≤ a ^ 32 :=
        bump a _ 31 (by positivity) (by
          have : (2:ℝ) ^ 48 * 2359296 * Cq ≤ 2 ^ 120 * Cq :=
            mul_le_mul_of_nonneg_right (by norm_num) hCq.le
          linarith)
      have h2 := pw 32 168 (by norm_num)
      have h3 : L * a ^ 56 * a ^ 56 ≤ C * K := mul_le_mul hC hK (by positivity) hC0.le
      have h4 : L * a ^ 56 * a ^ 56 * (L * a ^ 56) ≤ C * K * Q :=
        mul_le_mul h3 hQ (by positivity) (by positivity)
      have e2 : L * a ^ 56 * a ^ 56 * (L * a ^ 56) = a ^ 168 * L ^ 2 := by ring
      have h5 : (2 ^ 48 * 2359296 * Cq) * a ^ 31 * L ^ 2 ≤ a ^ 168 * L ^ 2 :=
        mul_le_mul_of_nonneg_right (le_trans h1 h2) (by positivity)
      linarith
    obtain ⟨k', hk'1, hk'2, hk'3⟩ := hrec L E2 T ((k : ℝ) * ξ) 0 0 L hT2 hE2pos hsmall hEinv
      S hmem (by rw [hScard]; exact hkH)
    have hht := hH (k' * k) (Nat.mul_le_mul hk'1 hk.1)
    have hjR : ((k' * k : ℕ) : ℝ) ≤ 2 ^ 56 * Cq' * a ^ 27 := by
      push_cast
      rw [eT6] at hk'2
      have h1 : (k' : ℝ) * k ≤ (Cq' * (2 ^ 48 * a ^ 24)) * (256 * a ^ 3) :=
        mul_le_mul hk'2 hkR (by positivity) (by positivity)
      have e : (Cq' * (2 ^ 48 * a ^ 24)) * (256 * a ^ 3) = 2 ^ 56 * Cq' * a ^ 27 := by ring
      linarith
    have hdn : N * Spec.dnint (((k' * k : ℕ) : ℝ) * ξ) ≤ 2 ^ 96 * 2359296 * Cq' * a ^ 55 := by
      have e : ((k' * k : ℕ) : ℝ) * ξ = (k' : ℝ) * ((k : ℝ) * ξ) := by push_cast; ring
      rw [e]
      have h1 : N * Spec.dnint ((k' : ℝ) * ((k : ℝ) * ξ)) ≤ N * (Cq' * T ^ 12 * E2 / L ^ 2) :=
        mul_le_mul_of_nonneg_left hk'3 hN.le
      have e2 : N * (Cq' * T ^ 12 * E2 / L ^ 2) = Cq' * T ^ 12 * (N * E2) / L ^ 2 := by ring
      have h2 : Cq' * T ^ 12 * (N * E2) / L ^ 2 ≤ Cq' * T ^ 12 * (2359296 * a ^ 7 * L ^ 2) / L ^ 2 := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_left hNE2 (by positivity)
      have e3 : Cq' * T ^ 12 * (2359296 * a ^ 7 * L ^ 2) / L ^ 2
          = 2 ^ 96 * 2359296 * Cq' * a ^ 55 := by rw [eT12]; field_simp
      linarith
    have h27 := pw 27 55 (by norm_num)
    have hfin : (2 ^ 56 * Cq' + 2 ^ 96 * 2359296 * Cq') * a ^ 55 < a ^ 56 := by
      rw [show a ^ 56 = a * a ^ 55 by ring]
      have hc : (2 ^ 56 + 2 ^ 96 * 2359296 : ℝ) * Cq' < 2 ^ 120 * Cq' :=
        mul_lt_mul_of_pos_right (by norm_num) hCq'
      exact mul_lt_mul_of_pos_right (by linarith) (by positivity)
    have h3 : 2 ^ 56 * Cq' * a ^ 27 ≤ 2 ^ 56 * Cq' * a ^ 55 :=
      mul_le_mul_of_nonneg_left h27 (by positivity)
    linarith
  · -- small L: absorb m^2 into the multiplier
    push Not at hsmall
    have hHpos : 0 < H.card := by
      have : (0:ℝ) < L / (256 * a ^ 4) := by positivity
      exact_mod_cast lt_of_lt_of_le this hkH
    obtain ⟨m, hm⟩ := Finset.card_pos.mp hHpos
    obtain ⟨b1, b2, b3⟩ := hHmem m hm
    have hm1 : 1 ≤ m := by
      have : (1:ℝ) ≤ m := le_trans hL b1
      exact_mod_cast this
    have hht := hH (k * m ^ 2) (Nat.mul_le_mul hk.1 (Nat.one_le_pow _ _ hm1))
    have e : ((k * m ^ 2 : ℕ) : ℝ) * ξ = (k : ℝ) * ((m : ℝ) ^ 2 * ξ) := by push_cast; ring
    rw [e] at hht
    have hm2 : ((m : ℝ)) ^ 2 ≤ 4 * L ^ 2 := by
      calc ((m : ℝ)) ^ 2 ≤ (2 * L) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
        _ = 4 * L ^ 2 := by ring
    have hjR : ((k * m ^ 2 : ℕ) : ℝ) ≤ 256 * a ^ 3 * (4 * L ^ 2) := by
      push_cast
      exact mul_le_mul hkR hm2 (by positivity) (by positivity)
    have hdn : N * Spec.dnint ((k : ℝ) * ((m : ℝ) ^ 2 * ξ)) ≤ 2359296 * a ^ 7 * L ^ 2 :=
      le_trans (mul_le_mul_of_nonneg_left b3 hN.le) hNE2
    have hL2 : L ^ 2 ≤ Cq ^ 2 * (2 ^ 96 * a ^ 48) := by
      rw [← eT12, show Cq ^ 2 * T ^ 12 = (Cq * T ^ 6) ^ 2 by ring]
      exact pow_le_pow_left₀ hL0.le hsmall.le 2
    have h37 := pw 3 7 (by norm_num)
    have hsum : 256 * a ^ 3 * (4 * L ^ 2) + 2359296 * a ^ 7 * L ^ 2 ≤ 2 ^ 22 * a ^ 7 * L ^ 2 := by
      have : a ^ 3 * L ^ 2 ≤ a ^ 7 * L ^ 2 := mul_le_mul_of_nonneg_right h37 (by positivity)
      linarith
    have h2 : 2 ^ 22 * a ^ 7 * L ^ 2 ≤ 2 ^ 22 * a ^ 7 * (Cq ^ 2 * (2 ^ 96 * a ^ 48)) :=
      mul_le_mul_of_nonneg_left hL2 (by positivity)
    have e2 : 2 ^ 22 * a ^ 7 * (Cq ^ 2 * (2 ^ 96 * a ^ 48)) = (2 ^ 118 * Cq ^ 2) * a ^ 55 := by ring
    have hfin : (2 ^ 118 * Cq ^ 2) * a ^ 55 < a ^ 56 := by
      rw [show a ^ 56 = a * a ^ 55 by ring]
      have : 0 < Cq ^ 2 := by positivity
      exact mul_lt_mul_of_pos_right (by linarith) (by positivity)
    linarith

end QuarterD3Aux

set_option maxRecDepth 20000 in
open QuarterD3Aux TwoFactorMeanAux in
theorem quarter_d3 (σ κ : ℝ) (hσ : 0 < σ) (hκ : 0 < κ) :
    ∃ c : ℝ, 0 < c ∧ ∃ C0 : ℝ, ∀ (N ξ L Q K C : ℝ), 2 ≤ N → Spec.heightAtLeast N ξ (N ^ σ) →
      1 ≤ L → L * N ^ κ ≤ Q → L * N ^ κ ≤ C → N ^ κ ≤ K → N ≤ C * K * Q → C * K * Q ≤ 4 * N →
      (∑ m ∈ Spec.dyadic L, ∑ v ∈ Spec.dyadic (Q / L), ∑ h ∈ Finset.Icc 1 ⌊K⌋₊,
          sawMin (C / L) ((m : ℝ) ^ 2 * v * h * ξ)) ≤ C0 * N ^ (-c) * (Q * K) := by
  obtain ⟨Cq, Cq', hCq, hCq', hrec⟩ := rec_quadratic
  set A := 2 ^ 120 * (1 + Cq) ^ 2 * (1 + Cq') with hA
  set ρ := min σ κ / 56 with hρ
  have hρpos : 0 < ρ := by positivity
  refine ⟨ρ, hρpos, 8 * A, ?_⟩
  intro N ξ L Q K C hN hH hL hQ hC hK hNP _
  have hN0 : 0 < N := by linarith
  have hN1 : 1 ≤ N := by linarith
  set a := N ^ ρ with ha
  have ha0 : 0 < a := Real.rpow_pos_of_pos hN0 ρ
  have hneg : N ^ (-ρ) = a⁻¹ := Real.rpow_neg hN0.le ρ
  rw [hneg]
  have ha56 : a ^ (56:ℕ) = N ^ (min σ κ) := by
    rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul hN0.le, hρ]; norm_num
  have hσ56 : a ^ (56:ℕ) ≤ N ^ σ := by
    rw [ha56]; exact Real.rpow_le_rpow_of_exponent_le hN1 (min_le_left _ _)
  have hκ56 : a ^ (56:ℕ) ≤ N ^ κ := by
    rw [ha56]; exact Real.rpow_le_rpow_of_exponent_le hN1 (min_le_right _ _)
  have hNk1 : 1 ≤ N ^ κ := Real.one_le_rpow hN1 hκ.le
  have hL0 : 0 < L := by linarith
  have hQL : L ≤ Q := le_trans (by nlinarith) hQ
  have hQ0 : 0 < Q := by linarith
  have hK0 : 0 < K := by linarith
  have hC0 : 0 < C := lt_of_lt_of_le (by positivity) hC
  have hR1 : 1 ≤ Q / L := by
    rw [le_div_iff₀ hL0]; nlinarith
  have hA1 : 1 ≤ A := by
    have h1 : (1:ℝ) ≤ (1 + Cq) ^ 2 := by nlinarith
    have h2 : (1:ℝ) * 1 ≤ (1 + Cq) ^ 2 * (1 + Cq') := mul_le_mul h1 (by linarith) (by norm_num)
      (by positivity)
    have h3 : (1:ℝ) ≤ 2 ^ 120 := by norm_num
    rw [hA, mul_assoc]
    nlinarith
  -- total number of terms
  have hTT : ((Spec.dyadic L).card : ℝ) * (((Spec.dyadic (Q / L)).card : ℝ) * (⌊K⌋₊ : ℝ))
      ≤ 4 * Q * K := by
    have h1 := card_dyadic_le L hL
    have h2 := card_dyadic_le (Q / L) hR1
    have h3 : (⌊K⌋₊ : ℝ) ≤ K := Nat.floor_le hK0.le
    have h4 : ((Spec.dyadic (Q / L)).card : ℝ) * (⌊K⌋₊ : ℝ) ≤ (2 * (Q / L)) * K :=
      mul_le_mul h2 h3 (by positivity) (by positivity)
    have h5 : ((Spec.dyadic L).card : ℝ) * (((Spec.dyadic (Q / L)).card : ℝ) * (⌊K⌋₊ : ℝ))
        ≤ (2 * L) * ((2 * (Q / L)) * K) := mul_le_mul h1 h4 (by positivity) (by positivity)
    have e : (2 * L) * ((2 * (Q / L)) * K) = 4 * Q * K := by field_simp; ring
    linarith
  rcases lt_or_ge a A with hsmall | hbig
  · have hsum : (∑ m ∈ Spec.dyadic L, ∑ v ∈ Spec.dyadic (Q / L), ∑ h ∈ Finset.Icc 1 ⌊K⌋₊,
          sawMin (C / L) ((m : ℝ) ^ 2 * v * h * ξ)) ≤ 4 * Q * K := by
      calc (∑ m ∈ Spec.dyadic L, ∑ v ∈ Spec.dyadic (Q / L), ∑ h ∈ Finset.Icc 1 ⌊K⌋₊,
            sawMin (C / L) ((m : ℝ) ^ 2 * v * h * ξ))
          ≤ ∑ m ∈ Spec.dyadic L, ∑ v ∈ Spec.dyadic (Q / L), ∑ h ∈ Finset.Icc 1 ⌊K⌋₊, (1:ℝ) := by
            apply Finset.sum_le_sum; intro m _
            apply Finset.sum_le_sum; intro v _
            apply Finset.sum_le_sum; intro h _
            exact DiophantineMeanAux.sawMin_le_one _ _
        _ = ((Spec.dyadic L).card : ℝ) * (((Spec.dyadic (Q / L)).card : ℝ) * (⌊K⌋₊ : ℝ)) := by
            simp
        _ ≤ 4 * Q * K := hTT
    have h1 : 1 ≤ A * a⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ ha0]; linarith
    have h2 : 0 ≤ Q * K := by positivity
    have h3 : 8 * A * a⁻¹ * (Q * K) = 8 * (A * a⁻¹) * (Q * K) := by ring
    nlinarith
  · have hQa : L * a ^ 56 ≤ Q := le_trans (mul_le_mul_of_nonneg_left hκ56 hL0.le) hQ
    have hCa : L * a ^ 56 ≤ C := le_trans (mul_le_mul_of_nonneg_left hκ56 hL0.le) hC
    have hKa : a ^ 56 ≤ K := le_trans hκ56 hK
    have hHa : Spec.heightAtLeast N ξ (a ^ 56) := fun j hj => le_trans hσ56 (hH j hj)
    have hcore := core Cq Cq' hCq hCq' hrec a N ξ L Q K C hbig hN0 hHa hL hQa hCa hKa hNP
    have hJ : 0 < C / L := by positivity
    have hE : 0 < a * L / C := by positivity
    have hJE : 1 / (C / L * (a * L / C)) = a⁻¹ := by field_simp
    have hsplit : (∑ m ∈ Spec.dyadic L, ∑ v ∈ Spec.dyadic (Q / L), ∑ h ∈ Finset.Icc 1 ⌊K⌋₊,
          sawMin (C / L) ((m : ℝ) ^ 2 * v * h * ξ)) ≤
        (∑ m ∈ Spec.dyadic L, ∑ v ∈ Spec.dyadic (Q / L), (((Finset.Icc 1 ⌊K⌋₊).filter
          (fun h : ℕ => Spec.dnint ((m : ℝ) ^ 2 * v * h * ξ) ≤ a * L / C)).card : ℝ))
          + ((Spec.dyadic L).card : ℝ) * (((Spec.dyadic (Q / L)).card : ℝ) *
            ((⌊K⌋₊ : ℝ) * a⁻¹)) := by
      calc (∑ m ∈ Spec.dyadic L, ∑ v ∈ Spec.dyadic (Q / L), ∑ h ∈ Finset.Icc 1 ⌊K⌋₊,
            sawMin (C / L) ((m : ℝ) ^ 2 * v * h * ξ))
          ≤ ∑ m ∈ Spec.dyadic L, ∑ v ∈ Spec.dyadic (Q / L), ((((Finset.Icc 1 ⌊K⌋₊).filter
            (fun h : ℕ => Spec.dnint ((m : ℝ) ^ 2 * v * h * ξ) ≤ a * L / C)).card : ℝ)
              + (⌊K⌋₊ : ℝ) * (1 / (C / L * (a * L / C)))) :=
            Finset.sum_le_sum (fun m _ => Finset.sum_le_sum (fun v _ =>
              inner_split (C / L) (a * L / C) ξ ((m : ℝ) ^ 2 * v) _ hJ hE))
        _ = _ := by
            simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hJE]
    have h2 : ((Spec.dyadic L).card : ℝ) * (((Spec.dyadic (Q / L)).card : ℝ) *
        ((⌊K⌋₊ : ℝ) * a⁻¹)) ≤ 4 * Q * K * a⁻¹ := by
      have e : ((Spec.dyadic L).card : ℝ) * (((Spec.dyadic (Q / L)).card : ℝ) *
        ((⌊K⌋₊ : ℝ) * a⁻¹)) = ((Spec.dyadic L).card : ℝ) * (((Spec.dyadic (Q / L)).card : ℝ) *
        (⌊K⌋₊ : ℝ)) * a⁻¹ := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_right hTT (by positivity)
    have h3 : 4 * Q * K / a = 4 * Q * K * a⁻¹ := by rw [div_eq_mul_inv]
    have h4 : 8 * Q * K * a⁻¹ ≤ 8 * A * a⁻¹ * (Q * K) := by
      have : 0 ≤ Q * K * a⁻¹ := by positivity
      nlinarith
    linarith

end DigitSums.H1
