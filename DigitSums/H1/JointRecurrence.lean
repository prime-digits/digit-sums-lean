import Mathlib
import DigitSums.H1.Defs
import DigitSums.H1.RecurrenceLinear
import DigitSums.H1.RecurrenceQuadratic

open Finset
open scoped BigOperators
noncomputable section
namespace DigitSums.H1

namespace JointRecurrenceAux

open RecurrenceLinearAux RecurrenceQuadraticAux

lemma card_dy_le (R : ℝ) (hR : 0 ≤ R) : ((Spec.dy R).card : ℝ) ≤ 2 * R := by
  have hsub : Spec.dy R ⊆ Icc 1 ⌊2 * R⌋₊ := by
    intro x hx
    simp only [Spec.dy, mem_filter, mem_range] at hx
    rw [mem_Icc]
    constructor
    · have h1 : (0:ℝ) < x := lt_of_le_of_lt hR hx.2
      have h2 : 0 < x := by exact_mod_cast h1
      omega
    · omega
  have := card_le_card hsub
  rw [Nat.card_Icc, Nat.add_sub_cancel] at this
  calc ((Spec.dy R).card : ℝ) ≤ (⌊2 * R⌋₊ : ℝ) := by exact_mod_cast this
    _ ≤ 2 * R := Nat.floor_le (by linarith)

lemma mem_dy {R : ℝ} (hR : 0 ≤ R) {x : ℕ} (hx : x ∈ Spec.dy R) :
    R < (x:ℝ) ∧ (x:ℝ) ≤ 2 * R := by
  simp only [Spec.dy, mem_filter, mem_range] at hx
  refine ⟨hx.2, ?_⟩
  have h1 : x ≤ ⌊2 * R⌋₊ := by omega
  exact (Nat.le_floor_iff (by linarith)).mp h1

lemma card_int_interval (Y : Finset ℤ) (a H : ℝ) (hH : 0 ≤ H)
    (hY : ∀ y ∈ Y, a ≤ (y:ℝ) ∧ (y:ℝ) ≤ a + H) : (Y.card : ℝ) ≤ H + 1 := by
  have hsub : Y ⊆ Icc ⌈a⌉ (⌈a⌉ + ⌊H⌋) := by
    intro y hy
    obtain ⟨h1, h2⟩ := hY y hy
    rw [mem_Icc]
    constructor
    · exact Int.ceil_le.mpr h1
    · have : y - ⌈a⌉ ≤ ⌊H⌋ := by
        apply Int.le_floor.mpr
        push_cast
        have := Int.le_ceil a
        linarith
      linarith
  have h := card_le_card hsub
  rw [Int.card_Icc] at h
  have e : (⌈a⌉ + ⌊H⌋ + 1 - ⌈a⌉).toNat = (⌊H⌋ + 1).toNat := by congr 1; ring
  rw [e] at h
  have h0 : 0 ≤ ⌊H⌋ := Int.floor_nonneg.mpr hH
  have e2 : (((⌊H⌋ + 1).toNat : ℕ) : ℤ) = ⌊H⌋ + 1 := Int.toNat_of_nonneg (by linarith)
  have h3 : (Y.card : ℤ) ≤ ⌊H⌋ + 1 := by rw [← e2]; exact_mod_cast h
  have h4 : ((Y.card : ℤ) : ℝ) ≤ ((⌊H⌋ + 1 : ℤ) : ℝ) := by exact_mod_cast h3
  push_cast at h4
  linarith [Int.floor_le H]

/-- Fibre-richness plus multiplier pigeonhole. -/
lemma peel {ι α : Type*} [DecidableEq α] (A : Finset ι) (p : ι → α) (P : Finset α)
    (hp : ∀ i ∈ A, p i ∈ P) (M F N K : ℝ) (hM : (P.card : ℝ) ≤ M) (hMpos : 0 < M)
    (hF : ∀ a ∈ P, ((A.filter (fun i => p i = a)).card : ℝ) ≤ F) (hFpos : 0 < F)
    (hNpos : 0 < N) (hN : N ≤ (A.card : ℝ)) (hK : 1 ≤ K) (Q : α → ℕ → Prop)
    (hloc : ∀ a ∈ P, N / (2 * M) ≤ ((A.filter (fun i => p i = a)).card : ℝ) →
      ∃ r : ℕ, 1 ≤ r ∧ (r : ℝ) ≤ K ∧ Q a r) :
    ∃ k : ℕ, 1 ≤ k ∧ (k : ℝ) ≤ K ∧ ∃ B ⊆ P, N / (2 * F * K) ≤ (B.card : ℝ) ∧
      ∀ a ∈ B, Q a k := by
  have hKpos : 0 < K := by linarith
  set f : α → ℝ := fun a => ((A.filter (fun i => p i = a)).card : ℝ) with hf
  set G := P.filter (fun a => N / (2 * M) ≤ f a) with hG
  have hsum : (A.card : ℝ) = ∑ a ∈ P, f a := by
    have := card_eq_sum_card_fiberwise (f := p) (s := A) (t := P) (fun i hi => hp i hi)
    simp only [hf]; exact_mod_cast this
  rw [← sum_filter_add_sum_filter_not P (fun a => N / (2 * M) ≤ f a)] at hsum
  have h1 : ∑ a ∈ G, f a ≤ (G.card : ℝ) * F := by
    have := sum_le_card_nsmul G f F (fun a ha => hF a (mem_filter.mp ha).1)
    simpa using this
  have h2 : ∑ a ∈ P.filter (fun a => ¬ N / (2 * M) ≤ f a), f a ≤ N / 2 := by
    calc _ ≤ ((P.filter (fun a => ¬ N / (2 * M) ≤ f a)).card : ℝ) * (N / (2 * M)) := by
          have := sum_le_card_nsmul (P.filter (fun a => ¬ N / (2 * M) ≤ f a)) f (N / (2 * M))
            (fun a ha => (not_le.mp (mem_filter.mp ha).2).le)
          simpa using this
      _ ≤ M * (N / (2 * M)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have : ((P.filter (fun a => ¬ N / (2 * M) ≤ f a)).card : ℝ) ≤ P.card := by
            exact_mod_cast card_filter_le _ _
          linarith
      _ = N / 2 := by field_simp
  have hGc : N / (2 * F) ≤ (G.card : ℝ) := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have step : ∀ a : α, ∃ r : ℕ, a ∈ G → (1 ≤ r ∧ (r : ℝ) ≤ K ∧ Q a r) := by
    intro a
    by_cases ha : a ∈ G
    · obtain ⟨r, hr⟩ := hloc a (mem_filter.mp ha).1 (mem_filter.mp ha).2
      exact ⟨r, fun _ => hr⟩
    · exact ⟨1, fun h => absurd h ha⟩
  choose r hr using step
  set L : ℕ := ⌊K⌋₊ with hL
  have hL1 : 1 ≤ L := Nat.le_floor (by push_cast; linarith)
  have hLK : (L : ℝ) ≤ K := Nat.floor_le (by linarith)
  have hmaps : ∀ a ∈ G, r a ∈ Icc 1 L := by
    intro a ha
    obtain ⟨h1, h2, _⟩ := hr a ha
    exact mem_Icc.mpr ⟨h1, Nat.le_floor h2⟩
  have hne : (Icc 1 L).Nonempty := ⟨1, mem_Icc.mpr ⟨le_refl _, hL1⟩⟩
  have hb : (Icc 1 L).card • (N / (2 * F * K)) ≤ (G.card : ℝ) := by
    rw [nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
    calc (L : ℝ) * (N / (2 * F * K)) ≤ K * (N / (2 * F * K)) :=
          mul_le_mul_of_nonneg_right hLK (by positivity)
      _ = N / (2 * F) := by field_simp
      _ ≤ G.card := hGc
  obtain ⟨k, hkM, hkH⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to hmaps hne hb
  have hk := mem_Icc.mp hkM
  refine ⟨k, hk.1, le_trans (by exact_mod_cast hk.2) hLK, G.filter (fun a => r a = k),
    fun a ha => (mem_filter.mp (mem_filter.mp ha).1).1, hkH, ?_⟩
  intro a ha
  have ha' := mem_filter.mp ha
  have := (hr a ha'.1).2.2
  rwa [ha'.2] at this

/-- One homogeneous linear step in a dyadic variable (recurrence, or absorption if short). -/
lemma onevarN (Y : Finset ℕ) (R T ε γ : ℝ) (hR : 1 ≤ R) (hT : 1 ≤ T) (hε : 0 ≤ ε)
    (hTε : 24 * T * ε ≤ 1)
    (hY : ∀ y ∈ Y, R < (y:ℝ) ∧ (y:ℝ) ≤ 2 * R ∧ Spec.dnint (γ * y) ≤ ε)
    (hc : R / T ≤ (Y.card : ℝ)) :
    ∃ r : ℕ, 1 ≤ r ∧ (r : ℝ) ≤ 4 * T ∧ Spec.dnint (r * γ) ≤ 24 * T ^ 2 * ε / R := by
  by_cases hRT : 2 * T < R
  · have hcard : (((Y.image (fun y : ℕ => (y : ℤ))).card : ℕ) : ℝ) = Y.card := by
      rw [card_image_of_injective _ Nat.cast_injective]
    obtain ⟨r, h1, h2, h3⟩ := lin_gen R ε T γ 0 R hT hε hRT hTε (Y.image (fun y : ℕ => (y : ℤ)))
      (by
        intro z hz
        obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
        obtain ⟨a, b, c⟩ := hY y hy
        refine ⟨by push_cast; linarith, by push_cast; linarith, ?_⟩
        simpa using c)
      (by rw [hcard]; exact hc)
    exact ⟨r, h1, by linarith, h3⟩
  · push_neg at hRT
    have hpos : 0 < Y.card := by
      have : (0:ℝ) < Y.card := lt_of_lt_of_le (div_pos (by linarith) (by linarith)) hc
      exact_mod_cast this
    obtain ⟨y, hy⟩ := card_pos.mp hpos
    obtain ⟨h1, h2, h3⟩ := hY y hy
    refine ⟨y, ?_, by linarith, ?_⟩
    · have : (1:ℝ) < y := by linarith
      have : 1 < y := by exact_mod_cast this
      omega
    · have e : (y:ℝ) * γ = γ * y := mul_comm _ _
      rw [e]
      refine le_trans h3 ?_
      rw [le_div_iff₀ (by linarith)]
      have hh : R ≤ 24 * T ^ 2 := by nlinarith
      have := mul_le_mul_of_nonneg_left hh hε
      linarith

/-- One homogeneous quadratic step in a dyadic variable (recurrence, or absorption if short). -/
lemma onevarQN (C C' : ℝ) (hC : 0 < C) (hC' : 0 < C')
    (hrec : ∀ (X E T β γ c x0 : ℝ), 2 ≤ T → 0 < E → C * T ^ 6 ≤ X → C * T ^ 6 ≤ E⁻¹ →
      ∀ S : Finset ℤ,
      (∀ x ∈ S, x0 ≤ (x : ℝ) ∧ (x : ℝ) ≤ x0 + X ∧ Spec.dnint (β * x ^ 2 + γ * x + c) ≤ E) →
      X / T ≤ (S.card : ℝ) →
      ∃ k : ℕ, 1 ≤ k ∧ (k : ℝ) ≤ C' * T ^ 6 ∧ Spec.dnint (k * β) ≤ C' * T ^ 12 * E / X ^ 2)
    (Y : Finset ℕ) (D T ε γ : ℝ) (hD : 1 ≤ D) (hT : 2 ≤ T) (hε : 0 < ε)
    (hCε : C * T ^ 6 ≤ ε⁻¹)
    (hY : ∀ y ∈ Y, D < (y:ℝ) ∧ (y:ℝ) ≤ 2 * D ∧ Spec.dnint (γ * (y:ℝ) ^ 2) ≤ ε)
    (hc : D / T ≤ (Y.card : ℝ)) :
    ∃ k : ℕ, 1 ≤ k ∧ (k : ℝ) ≤ (C' + 4 * C ^ 2) * T ^ 12 ∧
      Spec.dnint (k * γ) ≤ (C' + 4 * C ^ 2) * T ^ 12 * ε / D ^ 2 := by
  have hT1 : 1 ≤ T := by linarith
  have hT612 : T ^ 6 ≤ T ^ 12 := pow_le_pow_right₀ hT1 (by norm_num)
  have hT6 : 0 < T ^ 6 := by positivity
  have hT12 : 0 < T ^ 12 := by positivity
  have hDpos : 0 < D := by linarith
  have hC2 : 0 ≤ 4 * C ^ 2 * T ^ 12 := by positivity
  by_cases hDT : C * T ^ 6 ≤ D
  · have hcard : (((Y.image (fun y : ℕ => (y : ℤ))).card : ℕ) : ℝ) = Y.card := by
      rw [card_image_of_injective _ Nat.cast_injective]
    obtain ⟨k, h1, h2, h3⟩ := hrec D ε T γ 0 0 D hT hε hDT hCε (Y.image (fun y : ℕ => (y : ℤ)))
      (by
        intro z hz
        obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
        obtain ⟨a, b, c⟩ := hY y hy
        refine ⟨by push_cast; linarith, by push_cast; linarith, ?_⟩
        simpa using c)
      (by rw [hcard]; exact hc)
    refine ⟨k, h1, ?_, ?_⟩
    · have : C' * T ^ 6 ≤ C' * T ^ 12 := mul_le_mul_of_nonneg_left hT612 hC'.le
      nlinarith
    · refine le_trans h3 ?_
      apply div_le_div_of_nonneg_right _ (by positivity)
      have : 0 ≤ 4 * C ^ 2 * T ^ 12 * ε := by positivity
      nlinarith
  · push_neg at hDT
    have hpos : 0 < Y.card := by
      have : (0:ℝ) < Y.card := lt_of_lt_of_le (div_pos hDpos (by linarith)) hc
      exact_mod_cast this
    obtain ⟨y, hy⟩ := card_pos.mp hpos
    obtain ⟨h1, h2, h3⟩ := hY y hy
    have hy1 : (1:ℝ) < y := by linarith
    refine ⟨y ^ 2, ?_, ?_, ?_⟩
    · have : 1 < y := by exact_mod_cast hy1
      exact Nat.one_le_pow _ _ (by omega)
    · push_cast
      have hy2 : (y:ℝ) ≤ 2 * (C * T ^ 6) := by linarith
      have h4 : (y:ℝ) ^ 2 ≤ (2 * (C * T ^ 6)) ^ 2 := pow_le_pow_left₀ (by linarith) hy2 2
      have e : (2 * (C * T ^ 6)) ^ 2 = 4 * C ^ 2 * T ^ 12 := by ring
      have : 0 ≤ C' * T ^ 12 := by positivity
      nlinarith
    · push_cast
      have e : (y:ℝ) ^ 2 * γ = γ * (y:ℝ) ^ 2 := mul_comm _ _
      rw [e]
      refine le_trans h3 ?_
      rw [le_div_iff₀ (by positivity)]
      have hD2 : D ^ 2 ≤ (C * T ^ 6) ^ 2 := pow_le_pow_left₀ hDpos.le hDT.le 2
      have e : (C * T ^ 6) ^ 2 = C ^ 2 * T ^ 12 := by ring
      have : 0 ≤ C' * T ^ 12 := by positivity
      have hh : D ^ 2 ≤ (C' + 4 * C ^ 2) * T ^ 12 := by nlinarith
      have := mul_le_mul_of_nonneg_left hh hε.le
      linarith

/-- Smallness: `c T^a η ≤ 1` when `c ≤ T`, `a < 80`, `η T^80 ≤ 1`. -/
lemma small (T η c : ℝ) (a : ℕ) (hT : 1 ≤ T) (hc : c ≤ T) (hη0 : 0 ≤ η)
    (hη : η * T ^ 80 ≤ 1) (ha : a + 1 ≤ 80) : c * T ^ a * η ≤ 1 := by
  have h1 : c * T ^ a ≤ T ^ (a + 1) := by
    have : 0 ≤ T ^ a := by positivity
    rw [pow_succ, mul_comm (T ^ a) T]
    exact mul_le_mul_of_nonneg_right hc this
  have h2 : T ^ (a + 1) ≤ T ^ 80 := pow_le_pow_right₀ hT ha
  have h3 : c * T ^ a * η ≤ T ^ 80 * η := mul_le_mul_of_nonneg_right (by linarith) hη0
  linarith

lemma prelim (T H E B : ℝ) (hB : 2 ^ 16 ≤ B) (hT : B ≤ T) (hH : T ^ 200 ≤ H) (hE : 0 < E)
    (hEinv : T ^ 200 ≤ E⁻¹) :
    64 * T ≤ H ∧ 384 * T * E ≤ 1 ∧ 1 ≤ H ∧ 0 < H ∧ E / H * T ^ 80 ≤ 1 := by
  have hT1 : 1 ≤ T := by linarith [show (1:ℝ) ≤ 2 ^ 16 by norm_num]
  have hTpos : 0 < T := by linarith
  have pw : ∀ n m : ℕ, n ≤ m → T ^ n ≤ T ^ m := fun n m h => pow_le_pow_right₀ hT1 h
  have hET : T ^ 200 * E ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hEinv hE.le
    rwa [inv_mul_cancel₀ hE.ne'] at this
  have hE40 : T ^ 40 * E ≤ 1 := by
    have := mul_le_mul_of_nonneg_right (pw 40 200 (by norm_num)) hE.le
    linarith
  have hH40 : T ^ 40 ≤ H := by
    have := pw 40 200 (by norm_num)
    linarith
  have hT2 : 2 ^ 16 * T ≤ T ^ 2 := by
    rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith) hTpos.le
  have hT240 := pw 2 40 (by norm_num)
  have hHpos : 0 < H := by linarith
  refine ⟨by linarith, ?_, by linarith, hHpos, ?_⟩
  · have h1 : 384 * T ≤ T ^ 40 := by linarith
    have := mul_le_mul_of_nonneg_right h1 hE.le
    linarith
  · have e : E / H * T ^ 80 = (T ^ 40 * E) * (T ^ 40 / H) := by ring
    rw [e]
    have h1 : T ^ 40 / H ≤ 1 := (div_le_one hHpos).mpr hH40
    have h2 : 0 ≤ T ^ 40 / H := by positivity
    calc (T ^ 40 * E) * (T ^ 40 / H) ≤ 1 * (T ^ 40 / H) := mul_le_mul_of_nonneg_right hE40 h2
      _ ≤ 1 := by linarith

lemma absorb (T : ℝ) (hT : 2 ^ 48 ≤ T) :
    1024 * T ^ 2 ≤ T ^ 3 ∧ 8388608 * T ^ 4 ≤ T ^ 5 ∧ 2 ^ 48 * T ^ 8 ≤ T ^ 9 := by
  have hTpos : 0 < T := lt_of_lt_of_le (by norm_num) hT
  refine ⟨?_, ?_, ?_⟩
  · rw [show T ^ 3 = T * T ^ 2 by ring]
    exact mul_le_mul_of_nonneg_right (le_trans (by norm_num) hT) (by positivity)
  · rw [show T ^ 5 = T * T ^ 4 by ring]
    exact mul_le_mul_of_nonneg_right (le_trans (by norm_num) hT) (by positivity)
  · rw [show T ^ 9 = T * T ^ 8 by ring]
    exact mul_le_mul_of_nonneg_right hT (by positivity)

lemma smalls (T E H R C : ℝ) (hT1 : 1 ≤ T) (hc0 : 24 * 6144 ≤ T) (hc1 : 24 * 24 * 6144 ≤ T)
    (hc2 : C * (24 * 24 * 6144) ≤ T) (hC : 0 < C)
    (hE : 0 < E) (hH : 0 < H) (hR : 1 ≤ R) (hη : E / H * T ^ 80 ≤ 1)
    (a1 a2 a3 E1 E2 E3 : ℝ) (ha1 : 0 ≤ a1) (ha1T : a1 ≤ T ^ 3) (ha2 : 0 ≤ a2) (ha2T : a2 ≤ T ^ 5)
    (ha3 : 0 ≤ a3) (ha3T : a3 ≤ T ^ 9)
    (hE1 : E1 = 6144 * T ^ 2 * E / H) (hE2 : E2 = 24 * a1 ^ 2 * E1 / R)
    (hE3 : E3 = 24 * a2 ^ 2 * E2 / R) :
    24 * a1 * E1 ≤ 1 ∧ 24 * a2 * E2 ≤ 1 ∧ C * a3 ^ 6 * E3 ≤ 1 := by
  have hη0 : 0 ≤ E / H := by positivity
  have hE1p : 0 ≤ E1 := by rw [hE1]; positivity
  have hE2p : 0 ≤ E2 := by rw [hE2]; positivity
  have hE2le : E2 ≤ 24 * a1 ^ 2 * E1 := by rw [hE2]; exact div_le_self (by positivity) hR
  have hE3le : E3 ≤ 24 * a2 ^ 2 * E2 := by rw [hE3]; exact div_le_self (by positivity) hR
  refine ⟨?_, ?_, ?_⟩
  · have h1 : 24 * a1 * E1 ≤ 24 * T ^ 3 * E1 := by gcongr
    have e : 24 * T ^ 3 * E1 = (24 * 6144) * T ^ 5 * (E / H) := by rw [hE1]; ring
    have := small T (E / H) (24 * 6144) 5 hT1 hc0 hη0 hη (by norm_num)
    linarith
  · have h1 : 24 * a2 * E2 ≤ 24 * T ^ 5 * (24 * (T ^ 3) ^ 2 * E1) := by
      calc 24 * a2 * E2 ≤ 24 * a2 * (24 * a1 ^ 2 * E1) := by gcongr
        _ ≤ 24 * T ^ 5 * (24 * (T ^ 3) ^ 2 * E1) := by gcongr
    have e : 24 * T ^ 5 * (24 * (T ^ 3) ^ 2 * E1) = (24 * 24 * 6144) * T ^ 13 * (E / H) := by
      rw [hE1]; ring
    have := small T (E / H) (24 * 24 * 6144) 13 hT1 hc1 hη0 hη (by norm_num)
    linarith
  · have h1 : C * a3 ^ 6 * E3 ≤ C * (T ^ 9) ^ 6 * (24 * (T ^ 5) ^ 2 * (24 * (T ^ 3) ^ 2 * E1)) := by
      calc C * a3 ^ 6 * E3 ≤ C * a3 ^ 6 * (24 * a2 ^ 2 * E2) := by gcongr
        _ ≤ C * a3 ^ 6 * (24 * a2 ^ 2 * (24 * a1 ^ 2 * E1)) := by gcongr
        _ ≤ C * (T ^ 9) ^ 6 * (24 * (T ^ 5) ^ 2 * (24 * (T ^ 3) ^ 2 * E1)) := by gcongr
    have e : C * (T ^ 9) ^ 6 * (24 * (T ^ 5) ^ 2 * (24 * (T ^ 3) ^ 2 * E1))
        = (C * (24 * 24 * 6144)) * T ^ 72 * (E / H) := by
      rw [hE1]; ring
    have := small T (E / H) _ 72 hT1 hc2 hη0 hη (by norm_num)
    linarith

lemma final_k (T Cq : ℝ) (k1 k2 k3 k4 g : ℕ) (hT1 : 1 ≤ T) (hCq : 0 < Cq)
    (hc : Cq * 512 ≤ T) (hg : (g:ℝ) ≤ T) (a1 a2 a3 : ℝ) (ha1 : 0 ≤ a1) (ha1T : a1 ≤ T ^ 3)
    (ha2 : 0 ≤ a2) (ha2T : a2 ≤ T ^ 5) (ha3 : 0 ≤ a3) (ha3T : a3 ≤ T ^ 9)
    (h1 : (k1:ℝ) ≤ 32 * T) (h2 : (k2:ℝ) ≤ 4 * a1)
    (h3 : (k3:ℝ) ≤ 4 * a2) (h4 : (k4:ℝ) ≤ Cq * a3 ^ 12) :
    ((k4 * (k3 * (k2 * (k1 * g ^ 2))) : ℕ) : ℝ) ≤ T ^ 160 := by
  have hTpos : 0 < T := by linarith
  push_cast
  have hg2 : (g:ℝ) ^ 2 ≤ T ^ 2 := by gcongr
  have hb : (k4:ℝ) * ((k3:ℝ) * ((k2:ℝ) * ((k1:ℝ) * (g:ℝ) ^ 2)))
      ≤ (Cq * a3 ^ 12) * ((4 * a2) * ((4 * a1) * ((32 * T) * T ^ 2))) := by
    gcongr
  have hb2 : (Cq * a3 ^ 12) * ((4 * a2) * ((4 * a1) * ((32 * T) * T ^ 2)))
      ≤ (Cq * (T ^ 9) ^ 12) * ((4 * T ^ 5) * ((4 * T ^ 3) * ((32 * T) * T ^ 2))) := by
    gcongr
  have e : (Cq * (T ^ 9) ^ 12) * ((4 * T ^ 5) * ((4 * T ^ 3) * ((32 * T) * T ^ 2)))
      = (Cq * 512) * T ^ 119 := by ring
  have h105 : 0 ≤ T ^ 119 := by positivity
  have h5 := mul_le_mul_of_nonneg_right hc h105
  have h6 : T * T ^ 119 ≤ T ^ 160 := by
    rw [← pow_succ']; exact pow_le_pow_right₀ hT1 (by norm_num)
  linarith

lemma final_err (T Cq E H D R : ℝ) (hT1 : 1 ≤ T) (hCq : 0 < Cq)
    (hc : Cq * (24 * 24 * 6144) ≤ T) (hE : 0 < E) (hH : 0 < H) (hD : 1 ≤ D) (hR : 1 ≤ R)
    (a1 a2 a3 E1 E2 E3 : ℝ) (ha1 : 0 ≤ a1) (ha1T : a1 ≤ T ^ 3) (ha2 : 0 ≤ a2) (ha2T : a2 ≤ T ^ 5)
    (ha3 : 0 ≤ a3) (ha3T : a3 ≤ T ^ 9)
    (hE1 : E1 = 6144 * T ^ 2 * E / H) (hE2 : E2 = 24 * a1 ^ 2 * E1 / R)
    (hE3 : E3 = 24 * a2 ^ 2 * E2 / R) :
    Cq * a3 ^ 12 * E3 / D ^ 2 ≤ T ^ 160 * E / (H * D ^ 2 * R ^ 2) := by
  have hTpos : 0 < T := by linarith
  have hDpos : 0 < D := by linarith
  have hRpos : 0 < R := by linarith
  have hE1p : 0 ≤ E1 := by rw [hE1]; positivity
  have e : Cq * a3 ^ 12 * E3 / D ^ 2
      = Cq * a3 ^ 12 * (24 * a2 ^ 2 * (24 * a1 ^ 2 * E1)) * (1 / (R ^ 2 * D ^ 2)) := by
    rw [hE3, hE2]; field_simp
  have hb : Cq * a3 ^ 12 * (24 * a2 ^ 2 * (24 * a1 ^ 2 * E1)) * (1 / (R ^ 2 * D ^ 2))
      ≤ Cq * (T ^ 9) ^ 12 * (24 * (T ^ 5) ^ 2 * (24 * (T ^ 3) ^ 2 * E1))
        * (1 / (R ^ 2 * D ^ 2)) := by gcongr
  have e2 : Cq * (T ^ 9) ^ 12 * (24 * (T ^ 5) ^ 2 * (24 * (T ^ 3) ^ 2 * E1))
        * (1 / (R ^ 2 * D ^ 2))
      = (Cq * (24 * 24 * 6144)) * T ^ 126 * (E / (H * D ^ 2 * R ^ 2)) := by
    rw [hE1]; field_simp
  rw [e]
  refine le_trans hb ?_
  rw [e2]
  have h110 : 0 ≤ T ^ 126 := by positivity
  have h1 := mul_le_mul_of_nonneg_right hc h110
  have h2 : T * T ^ 126 ≤ T ^ 160 := by
    rw [← pow_succ']; exact pow_le_pow_right₀ hT1 (by norm_num)
  have hq : 0 ≤ E / (H * D ^ 2 * R ^ 2) := by positivity
  have h3 : (Cq * (24 * 24 * 6144)) * T ^ 126 ≤ T ^ 160 := by linarith
  calc _ ≤ T ^ 160 * (E / (H * D ^ 2 * R ^ 2)) := mul_le_mul_of_nonneg_right h3 hq
    _ = T ^ 160 * E / (H * D ^ 2 * R ^ 2) := by ring

/-- Step in `h`: rich fibres, linear recurrence in `h`, common multiplier. -/
lemma stepH (T H E D R β : ℝ) (g : ℕ) (x h0 : ℕ → ℕ → ℕ → ℝ) (S : Finset (ℕ × ℕ × ℕ × ℤ))
    (hT1 : 1 ≤ T) (h64 : 64 * T ≤ H) (h384 : 384 * T * E ≤ 1) (h1H : 1 ≤ H) (hE : 0 < E)
    (hD : 1 ≤ D) (hR : 1 ≤ R)
    (hS : ∀ t ∈ S, t.1 ∈ Spec.dy D ∧ t.2.1 ∈ Spec.dy R ∧ t.2.2.1 ∈ Spec.dy R ∧
        h0 t.1 t.2.1 t.2.2.1 ≤ (t.2.2.2 : ℝ) ∧ (t.2.2.2 : ℝ) ≤ h0 t.1 t.2.1 t.2.2.1 + H ∧
        Spec.dnint (x t.1 t.2.1 t.2.2.1 +
          (t.2.2.2 : ℝ) * (t.1 : ℝ) ^ 2 * (g : ℝ) ^ 2 * t.2.1 * t.2.2.1 * β) ≤ E)
    (hcard : D * R ^ 2 * H / T ≤ (S.card : ℝ)) :
    ∃ k1 : ℕ, 1 ≤ k1 ∧ (k1 : ℝ) ≤ 32 * T ∧ ∃ B1 ⊆ Spec.dy D ×ˢ (Spec.dy R ×ˢ Spec.dy R),
      D * R ^ 2 / (128 * T ^ 2) ≤ (B1.card : ℝ) ∧
      ∀ a ∈ B1, Spec.dnint (k1 * ((a.1:ℝ) ^ 2 * (g:ℝ) ^ 2 * a.2.1 * a.2.2 * β))
        ≤ 6144 * T ^ 2 * E / H := by
  have hTpos : 0 < T := by linarith
  have hDpos : 0 < D := by linarith
  have hRpos : 0 < R := by linarith
  have hHpos : 0 < H := by linarith
  have hcardD := card_dy_le D (by linarith)
  have hcardR := card_dy_le R (by linarith)
  set P1 : Finset (ℕ × ℕ × ℕ) := Spec.dy D ×ˢ (Spec.dy R ×ˢ Spec.dy R) with hP1
  have hP1c : (P1.card : ℝ) ≤ 8 * D * R ^ 2 := by
    rw [hP1, card_product, card_product]; push_cast
    calc ((Spec.dy D).card : ℝ) * ((Spec.dy R).card * (Spec.dy R).card)
        ≤ (2 * D) * ((2 * R) * (2 * R)) :=
          mul_le_mul hcardD (mul_le_mul hcardR hcardR (Nat.cast_nonneg _) (by linarith))
            (by positivity) (by linarith)
      _ = 8 * D * R ^ 2 := by ring
  have inj1 : ∀ d e e' : ℕ, Set.InjOn (fun t : ℕ × ℕ × ℕ × ℤ => t.2.2.2)
      ((S.filter (fun t : ℕ × ℕ × ℕ × ℤ => (t.1, t.2.1, t.2.2.1) = (d, e, e'))) : Set _) := by
    intro d e e' t ht u hu htu
    have ht' := (mem_filter.mp (mem_coe.mp ht)).2
    have hu' := (mem_filter.mp (mem_coe.mp hu)).2
    simp only [Prod.mk.injEq] at ht' hu'
    exact Prod.ext (by rw [ht'.1, hu'.1]) (Prod.ext (by rw [ht'.2.1, hu'.2.1])
      (Prod.ext (by rw [ht'.2.2, hu'.2.2]) htu))
  have hF1 : ∀ a ∈ P1, ((S.filter (fun t : ℕ × ℕ × ℕ × ℤ => (t.1, t.2.1, t.2.2.1) = a)).card : ℝ)
      ≤ 2 * H := by
    rintro ⟨d, e, e'⟩ _
    rw [← card_image_of_injOn (inj1 d e e')]
    have := card_int_interval ((S.filter (fun t : ℕ × ℕ × ℕ × ℤ =>
      (t.1, t.2.1, t.2.2.1) = (d, e, e'))).image (fun t => t.2.2.2)) (h0 d e e') H (by linarith)
      (by
        intro y hy
        obtain ⟨t, ht, rfl⟩ := mem_image.mp hy
        have ht' := mem_filter.mp ht
        have hq := ht'.2
        simp only [Prod.mk.injEq] at hq
        obtain ⟨_, _, _, b1, b2, _⟩ := hS t ht'.1
        rw [hq.1, hq.2.1, hq.2.2] at b1 b2
        exact ⟨b1, b2⟩)
    linarith
  have hL1 : ∀ a ∈ P1, D * R ^ 2 * H / T / (2 * (8 * D * R ^ 2)) ≤
      ((S.filter (fun t : ℕ × ℕ × ℕ × ℤ => (t.1, t.2.1, t.2.2.1) = a)).card : ℝ) →
      ∃ r : ℕ, 1 ≤ r ∧ (r : ℝ) ≤ 32 * T ∧
        Spec.dnint (r * ((a.1:ℝ) ^ 2 * (g:ℝ) ^ 2 * a.2.1 * a.2.2 * β))
          ≤ 6144 * T ^ 2 * E / H := by
    rintro ⟨d, e, e'⟩ _ hrich
    have hthr : D * R ^ 2 * H / T / (2 * (8 * D * R ^ 2)) = H / (16 * T) := by
      field_simp; ring
    have hc : H / (16 * T) ≤ (((S.filter (fun t : ℕ × ℕ × ℕ × ℤ =>
        (t.1, t.2.1, t.2.2.1) = (d, e, e'))).image (fun t => t.2.2.2)).card : ℝ) := by
      rw [card_image_of_injOn (inj1 d e e'), ← hthr]; exact hrich
    obtain ⟨r, h1, h2, h3⟩ := lin_gen H E (16 * T) ((d:ℝ) ^ 2 * (g:ℝ) ^ 2 * e * e' * β)
      (x d e e') (h0 d e e') (by linarith) hE.le (by linarith) (by linarith) _
      (by
        intro y hy
        obtain ⟨t, ht, rfl⟩ := mem_image.mp hy
        have ht' := mem_filter.mp ht
        have hq := ht'.2
        simp only [Prod.mk.injEq] at hq
        obtain ⟨_, _, _, b1, b2, b3⟩ := hS t ht'.1
        rw [hq.1, hq.2.1, hq.2.2] at b1 b2 b3
        refine ⟨b1, b2, ?_⟩
        have e1 : (d:ℝ) ^ 2 * (g:ℝ) ^ 2 * e * e' * β * (t.2.2.2 : ℝ) + x d e e'
            = x d e e' + (t.2.2.2 : ℝ) * (d:ℝ) ^ 2 * (g:ℝ) ^ 2 * e * e' * β := by ring
        rw [e1]; exact b3) hc
    refine ⟨r, h1, by linarith, ?_⟩
    have e1 : 24 * (16 * T) ^ 2 * E / H = 6144 * T ^ 2 * E / H := by ring
    rw [← e1]; exact h3
  obtain ⟨k1, hk1, hk1T, B1, hB1P, hB1c, hB1Q⟩ := peel S
    (fun t : ℕ × ℕ × ℕ × ℤ => (t.1, t.2.1, t.2.2.1)) P1
    (fun t ht => by
      obtain ⟨a1, a2, a3, -⟩ := hS t ht
      exact mem_product.mpr ⟨a1, mem_product.mpr ⟨a2, a3⟩⟩)
    (8 * D * R ^ 2) (2 * H) (D * R ^ 2 * H / T) (32 * T) hP1c
    (by positivity) hF1 (by linarith) (by positivity) hcard (by linarith)
    (fun a r => Spec.dnint (r * ((a.1:ℝ) ^ 2 * (g:ℝ) ^ 2 * a.2.1 * a.2.2 * β))
      ≤ 6144 * T ^ 2 * E / H) hL1
  refine ⟨k1, hk1, hk1T, B1, hB1P, ?_, hB1Q⟩
  have e : D * R ^ 2 * H / T / (2 * (2 * H) * (32 * T)) = D * R ^ 2 / (128 * T ^ 2) := by
    field_simp; ring
  rw [← e]; exact hB1c

/-- Step in `e'`: triples to pairs. -/
lemma stepE2 (τ ε D R : ℝ) (γ : ℕ → ℕ → ℝ) (B1 : Finset (ℕ × ℕ × ℕ))
    (hτ : 1 ≤ τ) (hε : 0 ≤ ε) (hsm : 24 * (8 * τ) * ε ≤ 1) (hD : 1 ≤ D) (hR : 1 ≤ R)
    (hB1P : B1 ⊆ Spec.dy D ×ˢ (Spec.dy R ×ˢ Spec.dy R))
    (hB1c : D * R ^ 2 / τ ≤ (B1.card : ℝ))
    (hB1Q : ∀ a ∈ B1, Spec.dnint (γ a.1 a.2.1 * a.2.2) ≤ ε) :
    ∃ k : ℕ, 1 ≤ k ∧ (k : ℝ) ≤ 4 * (8 * τ) ∧ ∃ B2 ⊆ Spec.dy D ×ˢ Spec.dy R,
      D * R / (128 * τ ^ 2) ≤ (B2.card : ℝ) ∧
      ∀ b ∈ B2, Spec.dnint (k * γ b.1 b.2) ≤ 24 * (8 * τ) ^ 2 * ε / R := by
  have hτpos : 0 < τ := by linarith
  have hDpos : 0 < D := by linarith
  have hRpos : 0 < R := by linarith
  have hcardD := card_dy_le D (by linarith)
  have hcardR := card_dy_le R (by linarith)
  set P2 : Finset (ℕ × ℕ) := Spec.dy D ×ˢ Spec.dy R with hP2
  have hP2c : (P2.card : ℝ) ≤ 4 * D * R := by
    rw [hP2, card_product]; push_cast
    calc ((Spec.dy D).card : ℝ) * (Spec.dy R).card ≤ (2 * D) * (2 * R) :=
          mul_le_mul hcardD hcardR (Nat.cast_nonneg _) (by linarith)
      _ = 4 * D * R := by ring
  have inj2 : ∀ d e : ℕ, Set.InjOn (fun a : ℕ × ℕ × ℕ => a.2.2)
      ((B1.filter (fun a : ℕ × ℕ × ℕ => (a.1, a.2.1) = (d, e))) : Set _) := by
    intro d e a ha a' ha' haa
    have h1 := (mem_filter.mp (mem_coe.mp ha)).2
    have h2 := (mem_filter.mp (mem_coe.mp ha')).2
    simp only [Prod.mk.injEq] at h1 h2
    exact Prod.ext (by rw [h1.1, h2.1]) (Prod.ext (by rw [h1.2, h2.2]) haa)
  have hF2 : ∀ b ∈ P2, ((B1.filter (fun a : ℕ × ℕ × ℕ => (a.1, a.2.1) = b)).card : ℝ)
      ≤ 2 * R := by
    rintro ⟨d, e⟩ _
    have h := card_le_card_of_injOn (fun a : ℕ × ℕ × ℕ => a.2.2) (t := Spec.dy R)
      (fun a ha => by
        have := hB1P (mem_filter.mp ha).1
        exact (mem_product.mp (mem_product.mp this).2).2) (inj2 d e)
    calc _ ≤ ((Spec.dy R).card : ℝ) := by exact_mod_cast h
      _ ≤ 2 * R := hcardR
  have hL2 : ∀ b ∈ P2, D * R ^ 2 / τ / (2 * (4 * D * R)) ≤
      ((B1.filter (fun a : ℕ × ℕ × ℕ => (a.1, a.2.1) = b)).card : ℝ) →
      ∃ r : ℕ, 1 ≤ r ∧ (r : ℝ) ≤ 4 * (8 * τ) ∧
        Spec.dnint (r * γ b.1 b.2) ≤ 24 * (8 * τ) ^ 2 * ε / R := by
    rintro ⟨d, e⟩ _ hrich
    have hthr : D * R ^ 2 / τ / (2 * (4 * D * R)) = R / (8 * τ) := by
      field_simp; ring
    have hY : ∀ y : ℕ, y ∈ (B1.filter (fun a : ℕ × ℕ × ℕ => (a.1, a.2.1) = (d, e))).image
        (fun a : ℕ × ℕ × ℕ => a.2.2) → R < (y:ℝ) ∧ (y:ℝ) ≤ 2 * R ∧ Spec.dnint (γ d e * y) ≤ ε := by
      intro y hy
      obtain ⟨a, ha, hay⟩ := mem_image.mp hy
      have ha' := mem_filter.mp ha
      have hq := ha'.2
      simp only [Prod.mk.injEq] at hq
      have hmem := hB1P ha'.1
      have hy3 := mem_dy hRpos.le (mem_product.mp (mem_product.mp hmem).2).2
      have hQ := hB1Q a ha'.1
      rw [hq.1, hq.2] at hQ
      rw [← hay]
      exact ⟨hy3.1, hy3.2, hQ⟩
    have hc : R / (8 * τ) ≤ (((B1.filter (fun a : ℕ × ℕ × ℕ => (a.1, a.2.1) = (d, e))).image
        (fun a : ℕ × ℕ × ℕ => a.2.2)).card : ℝ) := by
      rw [card_image_of_injOn (inj2 d e), ← hthr]; exact hrich
    obtain ⟨r, h1, h2, h3⟩ := onevarN _ R (8 * τ) ε (γ d e) hR (by linarith) hε hsm hY hc
    exact ⟨r, h1, h2, h3⟩
  obtain ⟨k, hk, hkT, B2, hB2P, hB2c, hB2Q⟩ := peel B1
    (fun a : ℕ × ℕ × ℕ => (a.1, a.2.1)) P2
    (fun a ha => by
      have := hB1P ha
      exact mem_product.mpr ⟨(mem_product.mp this).1, (mem_product.mp (mem_product.mp this).2).1⟩)
    (4 * D * R) (2 * R) (D * R ^ 2 / τ) (4 * (8 * τ)) hP2c
    (by positivity) hF2 (by linarith) (by positivity) hB1c (by linarith)
    (fun b r => Spec.dnint (r * γ b.1 b.2) ≤ 24 * (8 * τ) ^ 2 * ε / R) hL2
  refine ⟨k, hk, hkT, B2, hB2P, ?_, hB2Q⟩
  have e : D * R ^ 2 / τ / (2 * (2 * R) * (4 * (8 * τ))) = D * R / (128 * τ ^ 2) := by
    field_simp; ring
  rw [← e]; exact hB2c

/-- Step in `e`: pairs to singles. -/
lemma stepE1 (τ ε D R : ℝ) (γ : ℕ → ℝ) (B2 : Finset (ℕ × ℕ))
    (hτ : 1 ≤ τ) (hε : 0 ≤ ε) (hsm : 24 * (4 * τ) * ε ≤ 1) (hD : 1 ≤ D) (hR : 1 ≤ R)
    (hB2P : B2 ⊆ Spec.dy D ×ˢ Spec.dy R)
    (hB2c : D * R / τ ≤ (B2.card : ℝ))
    (hB2Q : ∀ b ∈ B2, Spec.dnint (γ b.1 * b.2) ≤ ε) :
    ∃ k : ℕ, 1 ≤ k ∧ (k : ℝ) ≤ 4 * (4 * τ) ∧ ∃ B3 ⊆ Spec.dy D,
      D / (64 * τ ^ 2) ≤ (B3.card : ℝ) ∧
      ∀ d ∈ B3, Spec.dnint (k * γ d) ≤ 24 * (4 * τ) ^ 2 * ε / R := by
  have hτpos : 0 < τ := by linarith
  have hDpos : 0 < D := by linarith
  have hRpos : 0 < R := by linarith
  have hcardD := card_dy_le D (by linarith)
  have hcardR := card_dy_le R (by linarith)
  have inj3 : ∀ d : ℕ, Set.InjOn (fun b : ℕ × ℕ => b.2)
      ((B2.filter (fun b : ℕ × ℕ => b.1 = d)) : Set _) := by
    intro d a ha a' ha' haa
    have h1 := (mem_filter.mp (mem_coe.mp ha)).2
    have h2 := (mem_filter.mp (mem_coe.mp ha')).2
    exact Prod.ext (by rw [h1, h2]) haa
  have hF3 : ∀ d ∈ Spec.dy D, ((B2.filter (fun b : ℕ × ℕ => b.1 = d)).card : ℝ) ≤ 2 * R := by
    intro d _
    have h := card_le_card_of_injOn (fun b : ℕ × ℕ => b.2) (t := Spec.dy R)
      (fun a ha => by
        have := hB2P (mem_filter.mp ha).1
        exact (mem_product.mp this).2) (inj3 d)
    calc _ ≤ ((Spec.dy R).card : ℝ) := by exact_mod_cast h
      _ ≤ 2 * R := hcardR
  have hL3 : ∀ d ∈ Spec.dy D, D * R / τ / (2 * (2 * D)) ≤
      ((B2.filter (fun b : ℕ × ℕ => b.1 = d)).card : ℝ) →
      ∃ r : ℕ, 1 ≤ r ∧ (r : ℝ) ≤ 4 * (4 * τ) ∧
        Spec.dnint (r * γ d) ≤ 24 * (4 * τ) ^ 2 * ε / R := by
    intro d _ hrich
    have hthr : D * R / τ / (2 * (2 * D)) = R / (4 * τ) := by
      field_simp; ring
    have hY : ∀ y : ℕ, y ∈ (B2.filter (fun b : ℕ × ℕ => b.1 = d)).image
        (fun b : ℕ × ℕ => b.2) → R < (y:ℝ) ∧ (y:ℝ) ≤ 2 * R ∧ Spec.dnint (γ d * y) ≤ ε := by
      intro y hy
      obtain ⟨a, ha, hay⟩ := mem_image.mp hy
      have ha' := mem_filter.mp ha
      have hq : a.1 = d := ha'.2
      have hmem := hB2P ha'.1
      have hy2 := mem_dy hRpos.le (mem_product.mp hmem).2
      have hQ := hB2Q a ha'.1
      rw [hq] at hQ
      rw [← hay]
      exact ⟨hy2.1, hy2.2, hQ⟩
    have hc : R / (4 * τ) ≤ (((B2.filter (fun b : ℕ × ℕ => b.1 = d)).image
        (fun b : ℕ × ℕ => b.2)).card : ℝ) := by
      rw [card_image_of_injOn (inj3 d), ← hthr]; exact hrich
    obtain ⟨r, h1, h2, h3⟩ := onevarN _ R (4 * τ) ε (γ d) hR (by linarith) hε hsm hY hc
    exact ⟨r, h1, h2, h3⟩
  obtain ⟨k, hk, hkT, B3, hB3P, hB3c, hB3Q⟩ := peel B2 (fun b : ℕ × ℕ => b.1) (Spec.dy D)
    (fun b hb => (mem_product.mp (hB2P hb)).1)
    (2 * D) (2 * R) (D * R / τ) (4 * (4 * τ)) (by linarith) (by linarith) hF3 (by linarith)
    (by positivity) hB2c (by linarith)
    (fun d r => Spec.dnint (r * γ d) ≤ 24 * (4 * τ) ^ 2 * ε / R) hL3
  refine ⟨k, hk, hkT, B3, hB3P, ?_, hB3Q⟩
  have e : D * R / τ / (2 * (2 * R) * (4 * (4 * τ))) = D / (64 * τ ^ 2) := by
    field_simp; ring
  rw [← e]; exact hB3c

end JointRecurrenceAux

open RecurrenceLinearAux RecurrenceQuadraticAux JointRecurrenceAux in
theorem joint_recurrence : ∃ T0 : ℝ, ∀ T : ℝ, T0 ≤ T → ∀ g : ℕ, 1 ≤ g → (g : ℝ) ≤ T →
    ∀ (H E D R β : ℝ), T ^ 200 ≤ H → 0 < E → T ^ 200 ≤ E⁻¹ → 1 ≤ D → 1 ≤ R →
    ∀ (x : ℕ → ℕ → ℕ → ℝ) (h0 : ℕ → ℕ → ℕ → ℝ) (S : Finset (ℕ × ℕ × ℕ × ℤ)),
      (∀ t ∈ S, t.1 ∈ Spec.dy D ∧ t.2.1 ∈ Spec.dy R ∧ t.2.2.1 ∈ Spec.dy R ∧
        h0 t.1 t.2.1 t.2.2.1 ≤ (t.2.2.2 : ℝ) ∧ (t.2.2.2 : ℝ) ≤ h0 t.1 t.2.1 t.2.2.1 + H ∧
        Spec.dnint (x t.1 t.2.1 t.2.2.1 +
          (t.2.2.2 : ℝ) * (t.1 : ℝ) ^ 2 * (g : ℝ) ^ 2 * t.2.1 * t.2.2.1 * β) ≤ E) →
      D * R ^ 2 * H / T ≤ (S.card : ℝ) →
      ∃ k : ℕ, 1 ≤ k ∧ (k : ℝ) ≤ T ^ 160 ∧
        Spec.dnint (k * β) ≤ T ^ 160 * E / (H * D ^ 2 * R ^ 2) := by
  obtain ⟨C, C', hC, hC', hrec⟩ := rec_quadratic
  obtain ⟨B, hBd⟩ : ∃ B : ℝ, B = 2 ^ 64 := ⟨_, rfl⟩
  have hB0 : (0:ℝ) ≤ B := by rw [hBd]; norm_num
  refine ⟨(C' + 4 * C ^ 2 + C + 1) * B, ?_⟩
  intro T hT0 g hg1 hgT H E D R β hH hE hEinv hD hR x h0 S hS hcard
  have hC2 : 0 ≤ 4 * C ^ 2 := by positivity
  have hCq0 : 0 < C' + 4 * C ^ 2 := by linarith
  have h700 : B ≤ T := by
    have := mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ C' + 4 * C ^ 2 + C + 1 by linarith) hB0
    linarith
  have hCT : C * B ≤ T := by
    have := mul_le_mul_of_nonneg_right (show C ≤ C' + 4 * C ^ 2 + C + 1 by linarith) hB0
    linarith
  have hCqT : (C' + 4 * C ^ 2) * B ≤ T := by
    have := mul_le_mul_of_nonneg_right
      (show C' + 4 * C ^ 2 ≤ C' + 4 * C ^ 2 + C + 1 by linarith) hB0
    linarith
  have hbig : ∀ c : ℝ, c ≤ B → c ≤ T := fun c hc => le_trans hc h700
  have hT1 : 1 ≤ T := hbig _ (by rw [hBd]; norm_num)
  have hTpos : 0 < T := by linarith
  obtain ⟨h64, h384, h1H, hHpos, hη⟩ :=
    prelim T H E B (by rw [hBd]; norm_num) h700 hH hE hEinv
  clear hH hEinv
  obtain ⟨ab1, ab2, ab3⟩ := absorb T (hbig _ (by rw [hBd]; norm_num))
  -- step h
  obtain ⟨k1, hk1, hk1T, B1, hB1P, hB1c, hB1Q⟩ :=
    stepH T H E D R β g x h0 S hT1 h64 h384 h1H hE hD hR hS hcard
  -- parameters
  obtain ⟨τ1, hτ1⟩ : ∃ v : ℝ, v = 128 * T ^ 2 := ⟨_, rfl⟩
  obtain ⟨τ2, hτ2⟩ : ∃ v : ℝ, v = 128 * τ1 ^ 2 := ⟨_, rfl⟩
  obtain ⟨τ3, hτ3⟩ : ∃ v : ℝ, v = 64 * τ2 ^ 2 := ⟨_, rfl⟩
  have hτ1T : 8 * τ1 ≤ T ^ 3 := by rw [hτ1]; linarith
  have hτ2T : 4 * τ2 ≤ T ^ 5 := by
    have e : 4 * (128 * (128 * T ^ 2) ^ 2) = 8388608 * T ^ 4 := by ring
    rw [hτ2, hτ1, e]; exact ab2
  have hτ3T : τ3 ≤ T ^ 9 := by
    have e : 64 * (128 * (128 * T ^ 2) ^ 2) ^ 2 = 2 ^ 48 * T ^ 8 := by ring
    rw [hτ3, hτ2, hτ1, e]; exact ab3
  have hτ1one : 1 ≤ τ1 := by
    have := one_le_pow₀ (n := 2) hT1
    rw [hτ1]; linarith
  have hτ2one : 1 ≤ τ2 := by
    have := one_le_pow₀ (n := 2) hτ1one
    rw [hτ2]; linarith
  have hτ3two : 2 ≤ τ3 := by
    have := one_le_pow₀ (n := 2) hτ2one
    rw [hτ3]; linarith
  have hτ1pos : 0 < τ1 := by linarith
  have hτ2pos : 0 < τ2 := by linarith
  have hτ3pos : 0 < τ3 := by linarith
  obtain ⟨E1, hE1⟩ : ∃ v : ℝ, v = 6144 * T ^ 2 * E / H := ⟨_, rfl⟩
  obtain ⟨E2, hE2⟩ : ∃ v : ℝ, v = 24 * (8 * τ1) ^ 2 * E1 / R := ⟨_, rfl⟩
  obtain ⟨E3, hE3⟩ : ∃ v : ℝ, v = 24 * (4 * τ2) ^ 2 * E2 / R := ⟨_, rfl⟩
  have hRpos : 0 < R := by linarith
  have hE1pos : 0 < E1 := by rw [hE1]; positivity
  have hE2pos : 0 < E2 := by rw [hE2]; positivity
  have hE3pos : 0 < E3 := by rw [hE3]; positivity
  have hc2 : C * (24 * 24 * 6144) ≤ T :=
    le_trans (mul_le_mul_of_nonneg_left (by rw [hBd]; norm_num) hC.le) hCT
  obtain ⟨sm1, sm2, sm3⟩ := smalls T E H R C hT1 (hbig _ (by rw [hBd]; norm_num))
    (hbig _ (by rw [hBd]; norm_num)) hc2 hC hE hHpos hR hη (8 * τ1) (4 * τ2) τ3 E1 E2 E3
    (by positivity) hτ1T (by positivity) hτ2T hτ3pos.le hτ3T hE1 hE2 hE3
  -- step e'
  obtain ⟨k2, hk2, hk2T, B2, hB2P, hB2c, hB2Q⟩ := stepE2 τ1 E1 D R
    (fun d e => (k1:ℝ) * ((d:ℝ) ^ 2 * (g:ℝ) ^ 2 * e * β)) B1 hτ1one hE1pos.le sm1 hD hR hB1P
    (by rw [hτ1]; exact hB1c)
    (by
      intro a ha
      have hQ := hB1Q a ha
      have e1 : (k1:ℝ) * ((a.1:ℝ) ^ 2 * (g:ℝ) ^ 2 * a.2.1 * β) * (a.2.2:ℝ)
          = (k1:ℝ) * ((a.1:ℝ) ^ 2 * (g:ℝ) ^ 2 * a.2.1 * a.2.2 * β) := by ring
      show Spec.dnint ((k1:ℝ) * ((a.1:ℝ) ^ 2 * (g:ℝ) ^ 2 * a.2.1 * β) * (a.2.2:ℝ)) ≤ E1
      rw [e1, hE1]; exact hQ)
  -- step e
  obtain ⟨k3, hk3, hk3T, B3, hB3P, hB3c, hB3Q⟩ := stepE1 τ2 E2 D R
    (fun d => (k2:ℝ) * ((k1:ℝ) * ((d:ℝ) ^ 2 * (g:ℝ) ^ 2 * β))) B2 hτ2one hE2pos.le sm2 hD hR
    hB2P
    (by
      have e : D * R / (128 * τ1 ^ 2) = D * R / τ2 := by rw [hτ2]
      rw [← e]; exact hB2c)
    (by
      intro b hb
      have hQ := hB2Q b hb
      have e1 : (k2:ℝ) * ((k1:ℝ) * ((b.1:ℝ) ^ 2 * (g:ℝ) ^ 2 * β)) * (b.2:ℝ)
          = (k2:ℝ) * ((k1:ℝ) * ((b.1:ℝ) ^ 2 * (g:ℝ) ^ 2 * b.2 * β)) := by ring
      show Spec.dnint ((k2:ℝ) * ((k1:ℝ) * ((b.1:ℝ) ^ 2 * (g:ℝ) ^ 2 * β)) * (b.2:ℝ)) ≤ E2
      rw [e1, hE2]; exact hQ)
  -- step d
  have hCE3 : C * τ3 ^ 6 ≤ E3⁻¹ := by
    calc C * τ3 ^ 6 = C * τ3 ^ 6 * E3 * E3⁻¹ := (mul_inv_cancel_right₀ hE3pos.ne' _).symm
      _ ≤ 1 * E3⁻¹ := mul_le_mul_of_nonneg_right sm3 (inv_nonneg.mpr hE3pos.le)
      _ = E3⁻¹ := one_mul _
  obtain ⟨k4, hk4, hk4T, hk4E⟩ := onevarQN C C' hC hC' hrec B3 D τ3 E3
    ((k3:ℝ) * ((k2:ℝ) * ((k1:ℝ) * ((g:ℝ) ^ 2 * β)))) hD hτ3two hE3pos hCE3
    (by
      intro y hy
      have hy1 := mem_dy (by linarith) (hB3P hy)
      have hQ := hB3Q y hy
      refine ⟨hy1.1, hy1.2, ?_⟩
      have e1 : (k3:ℝ) * ((k2:ℝ) * ((k1:ℝ) * ((g:ℝ) ^ 2 * β))) * (y:ℝ) ^ 2
          = (k3:ℝ) * ((k2:ℝ) * ((k1:ℝ) * ((y:ℝ) ^ 2 * (g:ℝ) ^ 2 * β))) := by ring
      rw [e1, hE3]; exact hQ)
    (by
      have e : D / (64 * τ2 ^ 2) = D / τ3 := by rw [hτ3]
      rw [← e]; exact hB3c)
  -- conclusion
  refine ⟨k4 * (k3 * (k2 * (k1 * g ^ 2))), ?_, ?_, ?_⟩
  · exact Nat.succ_le_of_lt (Nat.mul_pos (by omega) (Nat.mul_pos (by omega)
      (Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (pow_pos (by omega) 2)))))
  · have hc : (C' + 4 * C ^ 2) * 512 ≤ T :=
      le_trans (mul_le_mul_of_nonneg_left (by rw [hBd]; norm_num) hCq0.le) hCqT
    exact final_k T (C' + 4 * C ^ 2) k1 k2 k3 k4 g hT1 hCq0 hc hgT (8 * τ1) (4 * τ2) τ3
      (by positivity) hτ1T (by positivity) hτ2T hτ3pos.le hτ3T hk1T hk2T hk3T hk4T
  · have e0 : (((k4 * (k3 * (k2 * (k1 * g ^ 2))) : ℕ) : ℝ) * β)
        = (k4:ℝ) * ((k3:ℝ) * ((k2:ℝ) * ((k1:ℝ) * ((g:ℝ) ^ 2 * β)))) := by
      push_cast; ring
    rw [e0]
    refine le_trans hk4E ?_
    have hc : (C' + 4 * C ^ 2) * (24 * 24 * 6144) ≤ T :=
      le_trans (mul_le_mul_of_nonneg_left (by rw [hBd]; norm_num) hCq0.le) hCqT
    exact final_err T (C' + 4 * C ^ 2) E H D R hT1 hCq0 hc hE hHpos hD hR (8 * τ1) (4 * τ2) τ3
      E1 E2 E3 (by positivity) hτ1T (by positivity) hτ2T hτ3pos.le hτ3T hE1 hE2 hE3

end DigitSums.H1
