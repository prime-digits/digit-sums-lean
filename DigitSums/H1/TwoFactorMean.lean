import Mathlib
import DigitSums.H1.Defs
import DigitSums.H1.RecurrenceLinear
import DigitSums.H1.RecurrenceQuadratic
import DigitSums.H1.DiophantineMean

open Finset
open scoped BigOperators
noncomputable section
namespace DigitSums.H1

namespace TwoFactorMeanAux

lemma card_dyadic_le (Q : ℝ) (hQ : 1 ≤ Q) : ((Spec.dyadic Q).card : ℝ) ≤ 2 * Q := by
  unfold Spec.dyadic
  rw [Nat.card_Ioc]
  have h1 : (⌊2 * Q⌋₊ : ℝ) ≤ 2 * Q := Nat.floor_le (by linarith)
  have h2 : Q < (⌊Q⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one Q
  have h3 : ⌊Q⌋₊ ≤ ⌊2 * Q⌋₊ := Nat.floor_mono (by linarith)
  rw [Nat.cast_sub h3]
  linarith

lemma mem_dyadic_bounds (Q : ℝ) (hQ : 0 ≤ Q) (q : ℕ) (hq : q ∈ Spec.dyadic Q) :
    Q ≤ (q : ℝ) ∧ (q : ℝ) ≤ Q + Q := by
  unfold Spec.dyadic at hq
  rw [Finset.mem_Ioc] at hq
  have h1 : (⌊Q⌋₊ : ℝ) + 1 ≤ q := by exact_mod_cast Nat.succ_le_of_lt hq.1
  have h2 : (q : ℝ) ≤ ⌊2 * Q⌋₊ := by exact_mod_cast hq.2
  have h3 : (⌊2 * Q⌋₊ : ℝ) ≤ 2 * Q := Nat.floor_le (by linarith)
  have h4 : Q < (⌊Q⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one Q
  constructor <;> linarith

lemma inner_split (J E ξ : ℝ) (q M : ℕ) (hJ : 0 < J) (hE : 0 < E) :
    (∑ h ∈ Finset.Icc 1 M, sawMin J ((q : ℝ) ^ 2 * h * ξ)) ≤
      (((Finset.Icc 1 M).filter (fun h : ℕ => Spec.dnint ((q : ℝ) ^ 2 * h * ξ) ≤ E)).card : ℝ)
        + M * (1 / (J * E)) := by
  have e : ∀ h : ℕ, (q : ℝ) ^ 2 * h * ξ = (h : ℝ) * ((q : ℝ) ^ 2 * ξ) := fun h => by ring
  simp only [e]
  exact DiophantineMeanAux.sum_le_split J E _ M hJ hE

lemma good_card (D : Finset ℕ) (f : ℕ → ℝ) (B θ m : ℝ)
    (hf : ∀ q ∈ D, f q ≤ B) (hθ : 0 ≤ θ)
    (hsum : (D.card : ℝ) * θ + m ≤ ∑ q ∈ D, f q) :
    m ≤ ((D.filter (fun q => θ ≤ f q)).card : ℝ) * B := by
  rw [← Finset.sum_filter_add_sum_filter_not D (fun q => θ ≤ f q)] at hsum
  have h1 : ∑ q ∈ D.filter (fun q => θ ≤ f q), f q
      ≤ ((D.filter (fun q => θ ≤ f q)).card : ℝ) * B := by
    have := Finset.sum_le_card_nsmul (D.filter (fun q => θ ≤ f q)) f B
      (fun q hq => hf q (Finset.mem_filter.mp hq).1)
    rwa [nsmul_eq_mul] at this
  have h2 : ∑ q ∈ D.filter (fun q => ¬ θ ≤ f q), f q ≤ (D.card : ℝ) * θ := by
    have := Finset.sum_le_card_nsmul (D.filter (fun q => ¬ θ ≤ f q)) f θ
      (fun q hq => le_of_lt (not_le.mp (Finset.mem_filter.mp hq).2))
    have hc : ((D.filter (fun q => ¬ θ ≤ f q)).card : ℝ) ≤ D.card := by
      exact_mod_cast Finset.card_filter_le _ _
    rw [nsmul_eq_mul] at this
    nlinarith
  linarith

lemma per_q_lin (a Q U V ξ : ℝ) (q : ℕ) (ha : 3 ≤ a) (hQ : 0 < Q) (hV : 0 < V)
    (hUQ : a ^ 2 ≤ U / Q) (hVQ : 24 * a ^ 2 * Q ≤ V)
    (hcard : U / Q / a ≤ (((Finset.Icc 1 ⌊U / Q⌋₊).filter
        (fun h : ℕ => Spec.dnint ((q : ℝ) ^ 2 * h * ξ) ≤ a * Q / V)).card : ℝ)) :
    ∃ r : ℕ, 1 ≤ r ∧ (r : ℝ) ≤ 2 * a ∧
      Spec.dnint (r * ((q : ℝ) ^ 2 * ξ)) ≤ 24 * a ^ 2 * (a * Q / V) / (U / Q) := by
  set F := (Finset.Icc 1 ⌊U / Q⌋₊).filter
    (fun h : ℕ => Spec.dnint ((q : ℝ) ^ 2 * h * ξ) ≤ a * Q / V) with hF
  set S : Finset ℤ := F.map Nat.castEmbedding with hS
  have hScard : (S.card : ℝ) = F.card := by rw [hS, Finset.card_map]
  have hX : 0 ≤ U / Q := le_trans (by positivity) hUQ
  have hmem : ∀ x ∈ S, (0:ℝ) ≤ (x : ℝ) ∧ (x : ℝ) ≤ 0 + U / Q ∧
      Spec.dnint ((q : ℝ) ^ 2 * ξ * x + 0) ≤ a * Q / V := by
    intro x hx
    rw [hS, Finset.mem_map] at hx
    obtain ⟨j, hj, rfl⟩ := hx
    rw [hF, Finset.mem_filter, Finset.mem_Icc] at hj
    have hjc : ((Nat.castEmbedding j : ℤ) : ℝ) = (j : ℝ) := by simp
    rw [hjc]
    refine ⟨by positivity, ?_, ?_⟩
    · have h1 : (j : ℝ) ≤ ⌊U / Q⌋₊ := by exact_mod_cast hj.1.2
      have h2 : (⌊U / Q⌋₊ : ℝ) ≤ U / Q := Nat.floor_le hX
      linarith
    · have e : (q : ℝ) ^ 2 * ξ * j + 0 = (q : ℝ) ^ 2 * j * ξ := by ring
      rw [e]; exact hj.2
  have hT : (1:ℝ) ≤ a := by linarith
  have hE : 0 ≤ a * Q / V := by
    have : 0 ≤ a * Q := by nlinarith
    positivity
  have h2T : 2 * a < U / Q := by nlinarith
  have hTE : 24 * a * (a * Q / V) ≤ 1 := by
    rw [show 24 * a * (a * Q / V) = (24 * a ^ 2 * Q) / V by ring]
    exact (div_le_one hV).mpr hVQ
  exact RecurrenceQuadraticAux.lin_gen (U / Q) (a * Q / V) a ((q : ℝ) ^ 2 * ξ) 0 0 hT hE h2T
    hTE S hmem (by rw [hScard]; exact hcard)

lemma total_terms (Q U : ℝ) (hQ : 1 ≤ Q) (hU : 0 ≤ U) :
    ((Spec.dyadic Q).card : ℝ) * (⌊U / Q⌋₊ : ℝ) ≤ 2 * U := by
  have h1 := card_dyadic_le Q hQ
  have hQ0 : 0 < Q := by linarith
  have h2 : (⌊U / Q⌋₊ : ℝ) ≤ U / Q := Nat.floor_le (by positivity)
  have h3 : ((Spec.dyadic Q).card : ℝ) * (⌊U / Q⌋₊ : ℝ) ≤ (2 * Q) * (U / Q) :=
    mul_le_mul h1 h2 (by positivity) (by positivity)
  have h4 : (2 * Q) * (U / Q) = 2 * U := by field_simp
  linarith

lemma core (Cq Cq' : ℝ) (hCq : 0 < Cq) (hCq' : 0 < Cq')
    (hrec : ∀ (X E T β γ c x0 : ℝ), 2 ≤ T → 0 < E → Cq * T ^ 6 ≤ X → Cq * T ^ 6 ≤ E⁻¹ →
      ∀ S : Finset ℤ,
      (∀ x ∈ S, x0 ≤ (x : ℝ) ∧ (x : ℝ) ≤ x0 + X ∧ Spec.dnint (β * x ^ 2 + γ * x + c) ≤ E) →
      X / T ≤ (S.card : ℝ) →
      ∃ k : ℕ, 1 ≤ k ∧ (k : ℝ) ≤ Cq' * T ^ 6 ∧ Spec.dnint (k * β) ≤ Cq' * T ^ 12 * E / X ^ 2)
    (a N ξ Q U V : ℝ) (ha : 100 + 24 * Cq + 26 * Cq' ≤ a)
    (hN : 0 < N) (hH : Spec.heightAtLeast N ξ (a ^ 28))
    (hQ : a ^ 28 ≤ Q) (hU : Q * a ^ 28 ≤ U) (hV : Q * a ^ 28 ≤ V) (hNUV : N ≤ U * V) :
    (∑ q ∈ Spec.dyadic Q, (((Finset.Icc 1 ⌊U / Q⌋₊).filter
        (fun h : ℕ => Spec.dnint ((q : ℝ) ^ 2 * h * ξ) ≤ a * Q / V)).card : ℝ)) < 4 * U / a := by
  by_contra hcon
  push Not at hcon
  have ha1 : 1 ≤ a := by linarith
  have ha0 : 0 < a := by linarith
  have pw : ∀ n m : ℕ, n ≤ m → a ^ n ≤ a ^ m := fun n m h => pow_le_pow_right₀ ha1 h
  have p2 := pw 2 28 (by norm_num)
  have p3 := pw 3 28 (by norm_num)
  have p13 := pw 13 28 (by norm_num)
  have p13' := pw 13 27 (by norm_num)
  have p16 := pw 16 56 (by norm_num)
  have p0 := pw 0 28 (by norm_num)
  simp only [pow_zero] at p0
  have hQ1 : 1 ≤ Q := le_trans p0 hQ
  have hQ0 : 0 < Q := by linarith
  have hUQ28 : a ^ 28 ≤ U / Q := by rw [le_div_iff₀ hQ0]; linarith
  have hU0 : 0 < U := by nlinarith
  have hV0 : 0 < V := by nlinarith
  set D := Spec.dyadic Q with hD
  set f : ℕ → ℝ := fun q => (((Finset.Icc 1 ⌊U / Q⌋₊).filter
        (fun h : ℕ => Spec.dnint ((q : ℝ) ^ 2 * h * ξ) ≤ a * Q / V)).card : ℝ) with hfdef
  have hf : ∀ q ∈ D, f q ≤ U / Q := by
    intro q _
    have h1 : f q ≤ ((Finset.Icc 1 ⌊U / Q⌋₊).card : ℝ) := by
      simp only [hfdef]; exact_mod_cast Finset.card_filter_le _ _
    rw [Nat.card_Icc, Nat.add_sub_cancel] at h1
    exact le_trans h1 (Nat.floor_le (by positivity))
  have hDc := card_dyadic_le Q hQ1
  have hθ : (D.card : ℝ) * (U / Q / a) ≤ 2 * U / a := by
    have : (D.card : ℝ) * (U / Q / a) ≤ (2 * Q) * (U / Q / a) :=
      mul_le_mul_of_nonneg_right hDc (by positivity)
    have e : (2 * Q) * (U / Q / a) = 2 * U / a := by field_simp
    linarith
  have hsum : (D.card : ℝ) * (U / Q / a) + 2 * U / a ≤ ∑ q ∈ D, f q := by
    have e : 4 * U / a = 2 * U / a + 2 * U / a := by ring
    have : ∑ q ∈ D, f q = ∑ q ∈ Spec.dyadic Q, (((Finset.Icc 1 ⌊U / Q⌋₊).filter
        (fun h : ℕ => Spec.dnint ((q : ℝ) ^ 2 * h * ξ) ≤ a * Q / V)).card : ℝ) := rfl
    linarith
  have hgood := good_card D f (U / Q) (U / Q / a) (2 * U / a) hf (by positivity) hsum
  set G := D.filter (fun q => U / Q / a ≤ f q) with hGdef
  have hGc : 2 * Q / a ≤ (G.card : ℝ) := by
    have e : 2 * U / a = (2 * Q / a) * (U / Q) := by field_simp
    rw [e] at hgood
    exact le_of_mul_le_mul_right hgood (by positivity)
  -- step 1: linear lemma in h for each good q
  have hVQ : 24 * a ^ 2 * Q ≤ V := by
    have : 24 * a ^ 2 ≤ a ^ 28 := by
      have : 24 * a ^ 2 ≤ a ^ 3 := by
        rw [show a ^ 3 = a * a ^ 2 by ring]
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith
    nlinarith
  set E' : ℝ := 24 * a ^ 2 * (a * Q / V) / (U / Q) with hE'def
  have step1 : ∀ q : ℕ, ∃ r : ℕ, q ∈ G → (1 ≤ r ∧ (r : ℝ) ≤ 2 * a ∧
      Spec.dnint (r * ((q : ℝ) ^ 2 * ξ)) ≤ E') := by
    intro q
    by_cases hq : q ∈ G
    · have hq' := (Finset.mem_filter.mp hq).2
      obtain ⟨r, h1, h2, h3⟩ := per_q_lin a Q U V ξ q (by linarith) hQ0 hV0 (by linarith) hVQ hq'
      exact ⟨r, fun _ => ⟨h1, h2, h3⟩⟩
    · exact ⟨1, fun h' => absurd h' hq⟩
  choose r hr using step1
  -- step 2: pigeonhole
  set M : ℕ := ⌊2 * a⌋₊ with hMdef
  have hM1 : 1 ≤ M := Nat.le_floor (by push_cast; linarith)
  have hMle : (M : ℝ) ≤ 2 * a := Nat.floor_le (by positivity)
  have hmaps : ∀ q ∈ G, r q ∈ Finset.Icc 1 M := by
    intro q hq
    obtain ⟨h1, h2, _⟩ := hr q hq
    exact Finset.mem_Icc.mpr ⟨h1, Nat.le_floor h2⟩
  have hne : (Finset.Icc 1 M).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_refl _, hM1⟩⟩
  have hb : (Finset.Icc 1 M).card • (Q / a ^ 2) ≤ (G.card : ℝ) := by
    rw [nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
    have e : 2 * a * (Q / a ^ 2) = 2 * Q / a := by field_simp
    calc (M : ℝ) * (Q / a ^ 2) ≤ 2 * a * (Q / a ^ 2) :=
          mul_le_mul_of_nonneg_right hMle (by positivity)
      _ = 2 * Q / a := e
      _ ≤ G.card := hGc
  obtain ⟨k, hkM, hkH⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to hmaps hne hb
  have hk := Finset.mem_Icc.mp hkM
  have hkR : (k : ℝ) ≤ 2 * a := le_trans (by exact_mod_cast hk.2) hMle
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk.1
  -- step 3: quadratic lemma in q
  set H := G.filter (fun q => r q = k) with hHdef
  set S : Finset ℤ := H.map Nat.castEmbedding with hS
  have hScard : (S.card : ℝ) = H.card := by rw [hS, Finset.card_map]
  have hE'eq : E' = 24 * a ^ 3 * Q ^ 2 / (U * V) := by
    rw [hE'def]; field_simp
  have hE'pos : 0 < E' := by rw [hE'eq]; positivity
  have hmem : ∀ x ∈ S, Q ≤ (x : ℝ) ∧ (x : ℝ) ≤ Q + Q ∧
      Spec.dnint ((k : ℝ) * ξ * x ^ 2 + 0 * x + 0) ≤ E' := by
    intro x hx
    rw [hS, Finset.mem_map] at hx
    obtain ⟨q, hq, rfl⟩ := hx
    have hqc : ((Nat.castEmbedding q : ℤ) : ℝ) = (q : ℝ) := by simp
    rw [hqc]
    have hq' := Finset.mem_filter.mp hq
    have hqD := (Finset.mem_filter.mp hq'.1).1
    obtain ⟨b1, b2⟩ := mem_dyadic_bounds Q hQ0.le q hqD
    refine ⟨b1, b2, ?_⟩
    obtain ⟨_, _, h3⟩ := hr q hq'.1
    rw [hq'.2] at h3
    have e : (k : ℝ) * ξ * (q : ℝ) ^ 2 + 0 * (q : ℝ) + 0 = (k : ℝ) * ((q : ℝ) ^ 2 * ξ) := by ring
    rw [e]; exact h3
  have hT2 : (2 : ℝ) ≤ a ^ 2 := by nlinarith
  have hX : Cq * (a ^ 2) ^ 6 ≤ Q := by
    have e : (a ^ 2) ^ 6 = a ^ 12 := by ring
    rw [e]
    have : Cq * a ^ 12 ≤ a ^ 13 := by
      rw [show a ^ 13 = a * a ^ 12 by ring]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  have hEinv : Cq * (a ^ 2) ^ 6 ≤ E'⁻¹ := by
    rw [hE'eq, inv_div, le_div_iff₀ (by positivity)]
    have e : Cq * (a ^ 2) ^ 6 * (24 * a ^ 3 * Q ^ 2) = (24 * Cq * a ^ 15) * Q ^ 2 := by ring
    rw [e]
    have h1 : 24 * Cq * a ^ 15 ≤ a ^ 16 := by
      rw [show a ^ 16 = a * a ^ 15 by ring]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h2 : (24 * Cq * a ^ 15) * Q ^ 2 ≤ a ^ 56 * Q ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h3 : a ^ 56 * Q ^ 2 = (Q * a ^ 28) * (Q * a ^ 28) := by ring
    have h4 : (Q * a ^ 28) * (Q * a ^ 28) ≤ U * V :=
      mul_le_mul hU hV (by positivity) hU0.le
    linarith
  have hcardS : Q / a ^ 2 ≤ (S.card : ℝ) := by rw [hScard]; exact hkH
  obtain ⟨k', hk'1, hk'2, hk'3⟩ := hrec Q E' (a ^ 2) ((k : ℝ) * ξ) 0 0 Q hT2 hE'pos hX hEinv
    S hmem hcardS
  -- step 4: contradiction with the height
  have hj1 : 1 ≤ k' * k := Nat.mul_le_mul hk'1 hk.1
  have hht := hH (k' * k) hj1
  have hjR : ((k' * k : ℕ) : ℝ) ≤ 2 * Cq' * a ^ 27 := by
    push_cast
    have e : (a ^ 2) ^ 6 = a ^ 12 := by ring
    rw [e] at hk'2
    have h1 : (k' : ℝ) * k ≤ (Cq' * a ^ 12) * (2 * a) :=
      mul_le_mul hk'2 hkR (by positivity) (by positivity)
    have h2 : (Cq' * a ^ 12) * (2 * a) = 2 * Cq' * a ^ 13 := by ring
    have h3 : 2 * Cq' * a ^ 13 ≤ 2 * Cq' * a ^ 27 :=
      mul_le_mul_of_nonneg_left p13' (by positivity)
    linarith
  have hdn : N * Spec.dnint (((k' * k : ℕ) : ℝ) * ξ) ≤ 24 * Cq' * a ^ 27 := by
    have e : ((k' * k : ℕ) : ℝ) * ξ = (k' : ℝ) * ((k : ℝ) * ξ) := by push_cast; ring
    rw [e]
    have e2 : Cq' * (a ^ 2) ^ 12 * E' / Q ^ 2 = 24 * Cq' * a ^ 27 / (U * V) := by
      rw [hE'eq]; field_simp
    rw [e2] at hk'3
    have h1 : N * Spec.dnint ((k' : ℝ) * ((k : ℝ) * ξ)) ≤ N * (24 * Cq' * a ^ 27 / (U * V)) :=
      mul_le_mul_of_nonneg_left hk'3 hN.le
    have h2 : N * (24 * Cq' * a ^ 27 / (U * V)) = 24 * Cq' * a ^ 27 * (N / (U * V)) := by ring
    have h3 : N / (U * V) ≤ 1 := by rw [div_le_one (by positivity)]; exact hNUV
    have h4 : 24 * Cq' * a ^ 27 * (N / (U * V)) ≤ 24 * Cq' * a ^ 27 * 1 :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    linarith
  have hfin : 26 * Cq' * a ^ 27 < a ^ 28 := by
    rw [show a ^ 28 = a * a ^ 27 by ring]
    have : 26 * Cq' < a := by linarith
    nlinarith [pow_pos ha0 27]
  linarith

end TwoFactorMeanAux

open TwoFactorMeanAux in
theorem two_factor_mean (σ η κ : ℝ) (hσ : 0 < σ) (hη : 0 < η) (hκ : 0 < κ) :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∀ (N ξ Q U V : ℝ), 2 ≤ N → Spec.heightAtLeast N ξ (N ^ σ) →
      N ^ κ ≤ Q → Q * N ^ η ≤ U → Q * N ^ η ≤ V → N ≤ U * V → U * V ≤ 4 * N →
      (∑ q ∈ Spec.dyadic Q, ∑ h ∈ Finset.Icc 1 ⌊U / Q⌋₊,
          sawMin (V / Q) ((q : ℝ) ^ 2 * h * ξ)) ≤ C * N ^ (-c) * U := by
  obtain ⟨Cq, Cq', hCq, hCq', hrec⟩ := rec_quadratic
  set A := 100 + 24 * Cq + 26 * Cq' with hA
  set ρ := min σ (min η κ) / 28 with hρ
  have hρpos : 0 < ρ := by positivity
  refine ⟨ρ, hρpos, 6 * A, ?_⟩
  intro N ξ Q U V hN hH hQ hU hV hUV1 _
  have hN0 : 0 < N := by linarith
  have hN1 : 1 ≤ N := by linarith
  set a := N ^ ρ with ha
  have ha0 : 0 < a := Real.rpow_pos_of_pos hN0 ρ
  have hneg : N ^ (-ρ) = a⁻¹ := Real.rpow_neg hN0.le ρ
  rw [hneg]
  have ha28 : a ^ (28:ℕ) = N ^ (ρ * 28) := by
    rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; norm_num
  have hρ28 : ρ * 28 = min σ (min η κ) := by rw [hρ]; ring
  have hσ28 : a ^ (28:ℕ) ≤ N ^ σ := by
    rw [ha28]; apply Real.rpow_le_rpow_of_exponent_le hN1
    rw [hρ28]; exact min_le_left _ _
  have hη28 : a ^ (28:ℕ) ≤ N ^ η := by
    rw [ha28]; apply Real.rpow_le_rpow_of_exponent_le hN1
    rw [hρ28]; exact le_trans (min_le_right _ _) (min_le_left _ _)
  have hκ28 : a ^ (28:ℕ) ≤ N ^ κ := by
    rw [ha28]; apply Real.rpow_le_rpow_of_exponent_le hN1
    rw [hρ28]; exact le_trans (min_le_right _ _) (min_le_right _ _)
  have hNk1 : 1 ≤ N ^ κ := Real.one_le_rpow hN1 hκ.le
  have hQ1 : 1 ≤ Q := le_trans hNk1 hQ
  have hQ0 : 0 < Q := by linarith
  have hNη : 0 < N ^ η := Real.rpow_pos_of_pos hN0 η
  have hU0 : 0 < U := lt_of_lt_of_le (by positivity) hU
  have hV0 : 0 < V := lt_of_lt_of_le (by positivity) hV
  have hTT := total_terms Q U hQ1 hU0.le
  have hA1 : 1 ≤ A := by rw [hA]; linarith
  rcases lt_or_ge a A with hsmall | hbig
  · have hsum : (∑ q ∈ Spec.dyadic Q, ∑ h ∈ Finset.Icc 1 ⌊U / Q⌋₊,
          sawMin (V / Q) ((q : ℝ) ^ 2 * h * ξ)) ≤ 2 * U := by
      calc (∑ q ∈ Spec.dyadic Q, ∑ h ∈ Finset.Icc 1 ⌊U / Q⌋₊,
            sawMin (V / Q) ((q : ℝ) ^ 2 * h * ξ))
          ≤ ∑ q ∈ Spec.dyadic Q, ∑ h ∈ Finset.Icc 1 ⌊U / Q⌋₊, (1:ℝ) := by
            apply Finset.sum_le_sum; intro q _
            apply Finset.sum_le_sum; intro h _
            exact DiophantineMeanAux.sawMin_le_one _ _
        _ = ((Spec.dyadic Q).card : ℝ) * (⌊U / Q⌋₊ : ℝ) := by simp
        _ ≤ 2 * U := hTT
    have h1 : 1 ≤ A * a⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ ha0]; linarith
    nlinarith
  · have hQa : a ^ 28 ≤ Q := le_trans hκ28 hQ
    have hUa : Q * a ^ 28 ≤ U := le_trans (mul_le_mul_of_nonneg_left hη28 hQ0.le) hU
    have hVa : Q * a ^ 28 ≤ V := le_trans (mul_le_mul_of_nonneg_left hη28 hQ0.le) hV
    have hHa : Spec.heightAtLeast N ξ (a ^ 28) := fun j hj => le_trans hσ28 (hH j hj)
    have hcore := core Cq Cq' hCq hCq' hrec a N ξ Q U V hbig hN0 hHa hQa hUa hVa hUV1
    have hJ : 0 < V / Q := by positivity
    have hE : 0 < a * Q / V := by positivity
    have hJE : 1 / (V / Q * (a * Q / V)) = a⁻¹ := by field_simp
    have hsplit : (∑ q ∈ Spec.dyadic Q, ∑ h ∈ Finset.Icc 1 ⌊U / Q⌋₊,
          sawMin (V / Q) ((q : ℝ) ^ 2 * h * ξ)) ≤
        (∑ q ∈ Spec.dyadic Q, (((Finset.Icc 1 ⌊U / Q⌋₊).filter
          (fun h : ℕ => Spec.dnint ((q : ℝ) ^ 2 * h * ξ) ≤ a * Q / V)).card : ℝ))
          + ((Spec.dyadic Q).card : ℝ) * ((⌊U / Q⌋₊ : ℝ) * a⁻¹) := by
      calc (∑ q ∈ Spec.dyadic Q, ∑ h ∈ Finset.Icc 1 ⌊U / Q⌋₊,
            sawMin (V / Q) ((q : ℝ) ^ 2 * h * ξ))
          ≤ ∑ q ∈ Spec.dyadic Q, ((((Finset.Icc 1 ⌊U / Q⌋₊).filter
            (fun h : ℕ => Spec.dnint ((q : ℝ) ^ 2 * h * ξ) ≤ a * Q / V)).card : ℝ)
              + (⌊U / Q⌋₊ : ℝ) * (1 / (V / Q * (a * Q / V)))) :=
            Finset.sum_le_sum (fun q _ => inner_split (V / Q) (a * Q / V) ξ q _ hJ hE)
        _ = _ := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hJE]
    have h2 : ((Spec.dyadic Q).card : ℝ) * ((⌊U / Q⌋₊ : ℝ) * a⁻¹) ≤ 2 * U * a⁻¹ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hTT (by positivity)
    have h3 : 4 * U / a = 4 * U * a⁻¹ := by rw [div_eq_mul_inv]
    have h4 : 6 * U * a⁻¹ ≤ 6 * A * a⁻¹ * U := by
      have : 0 ≤ U * a⁻¹ := by positivity
      nlinarith
    linarith

end DigitSums.H1
