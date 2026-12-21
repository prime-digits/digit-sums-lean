import DigitSums.H4P.SpecD5.SublatCarryDef
import DigitSums.H4P.SpecD5.SublatFourier

/-! Q13048 (fork C): Fourier step for the `K_S` sum against `|ĝ_{W0}|²`
(proof of `cor:shifted-sublattice-contraction`, App. M): shifted Parseval, Fejér pair counting,
Dirichlet-kernel majorant. -/

open Finset
open scoped BigOperators

namespace H4P.SpecD5
open H4P.SpecHL

/-- shifting the summation variable cyclically -/
theorem sum_range_shift {M : Type*} [AddCommMonoid M] (N a : ℕ) (hN : 0 < N) (f : ℕ → M) :
    ∑ j ∈ range N, f ((a + j) % N) = ∑ d ∈ range N, f d := by
  have hinj : Set.InjOn (fun j => (a + j) % N) (range N : Set ℕ) := by
    intro j hj j' hj' h
    simp only [coe_range, Set.mem_Iio] at hj hj'
    have h1 : a + j ≡ a + j' [MOD N] := h
    have h2 : j ≡ j' [MOD N] := Nat.ModEq.add_left_cancel' a h1
    exact Nat.ModEq.eq_of_lt_of_lt h2 hj hj'
  have hsub : (range N).image (fun j => (a + j) % N) ⊆ range N := by
    intro x hx
    simp only [mem_image, mem_range] at hx ⊢
    obtain ⟨j, _, rfl⟩ := hx
    exact Nat.mod_lt _ hN
  have hcard : ((range N).image (fun j => (a + j) % N)).card = (range N).card := by
    rw [card_image_of_injOn hinj]
  have heq : (range N).image (fun j => (a + j) % N) = range N :=
    eq_of_subset_of_card_le hsub (by rw [hcard])
  calc ∑ j ∈ range N, f ((a + j) % N)
      = ∑ d ∈ (range N).image (fun j => (a + j) % N), f d := (sum_image hinj).symm
    _ = _ := by rw [heq]

/-- Fejér pair counting: each difference occurs at most twice. -/
theorem pair_count (S : ℕ) (F : ℕ → ℝ) (hF : ∀ v, 0 ≤ F v) :
    ∑ s ∈ range S, ∑ s' ∈ range S, F (((s : ℤ) - s').natAbs) ≤ 2 * S * ∑ v ∈ range S, F v := by
  have key : ∀ s' ∈ range S, ∑ s ∈ range S, F (((s : ℤ) - s').natAbs) ≤ 2 * ∑ v ∈ range S, F v := by
    intro s' hs'
    have hs'S : s' < S := mem_range.mp hs'
    have hsplit : ∑ s ∈ range S, F (((s : ℤ) - s').natAbs)
        = ∑ s ∈ (range S).filter (fun s => s' ≤ s), F (s - s')
          + ∑ s ∈ (range S).filter (fun s => ¬ s' ≤ s), F (s' - s) := by
      rw [← sum_filter_add_sum_filter_not (range S) (fun s => s' ≤ s)]
      congr 1
      · refine sum_congr rfl (fun s hs => ?_)
        simp only [mem_filter] at hs
        congr 1; omega
      · refine sum_congr rfl (fun s hs => ?_)
        simp only [mem_filter] at hs
        congr 1; omega
    have h1 : ∑ s ∈ (range S).filter (fun s => s' ≤ s), F (s - s') ≤ ∑ v ∈ range S, F v := by
      have : ∑ s ∈ (range S).filter (fun s => s' ≤ s), F (s - s')
          = ∑ v ∈ ((range S).filter (fun s => s' ≤ s)).image (fun s => s - s'), F v := by
        rw [sum_image]
        intro x hx y hy hxy
        simp only [coe_filter, mem_range, Set.mem_setOf_eq] at hx hy
        simp only at hxy
        omega
      rw [this]
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => hF i)
      intro v hv
      simp only [mem_image, mem_filter, mem_range] at hv ⊢
      obtain ⟨s, ⟨hs, _⟩, rfl⟩ := hv
      omega
    have h2 : ∑ s ∈ (range S).filter (fun s => ¬ s' ≤ s), F (s' - s) ≤ ∑ v ∈ range S, F v := by
      have : ∑ s ∈ (range S).filter (fun s => ¬ s' ≤ s), F (s' - s)
          = ∑ v ∈ ((range S).filter (fun s => ¬ s' ≤ s)).image (fun s => s' - s), F v := by
        rw [sum_image]
        intro x hx y hy hxy
        simp only [coe_filter, mem_range, Set.mem_setOf_eq] at hx hy
        simp only at hxy
        omega
      rw [this]
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => hF i)
      intro v hv
      simp only [mem_image, mem_filter, mem_range] at hv ⊢
      obtain ⟨s, ⟨hs, _⟩, rfl⟩ := hv
      omega
    rw [hsplit]; linarith
  calc ∑ s ∈ range S, ∑ s' ∈ range S, F (((s : ℤ) - s').natAbs)
      = ∑ s' ∈ range S, ∑ s ∈ range S, F (((s : ℤ) - s').natAbs) := sum_comm
    _ ≤ ∑ s' ∈ range S, 2 * ∑ v ∈ range S, F v := sum_le_sum key
    _ = 2 * S * ∑ v ∈ range S, F v := by simp [sum_const]; ring

theorem Kd_neg (M : ℕ) (x : ℝ) : Kd M (-x) = Kd M x := by
  unfold Kd
  have : ∑ r ∈ range M, e (-x * (r : ℝ)) = (starRingEnd ℂ) (∑ r ∈ range M, e (x * (r : ℝ))) := by
    rw [map_sum]
    refine sum_congr rfl (fun r _ => ?_)
    rw [neg_mul, e_neg]
  rw [this, norm_mul, norm_mul, Complex.norm_conj]

theorem Dm_nonneg (M k : ℕ) (hk : k < M) : 0 ≤ Dm M k := by
  unfold Dm
  split_ifs with h
  · exact zero_le_one
  · have h2 : (2 : ℝ) ≤ k := by exact_mod_cast (by omega : 2 ≤ k)
    have h3 : (k : ℝ) + 1 ≤ M := by exact_mod_cast hk
    have : 0 ≤ 1 / (2 * ((k : ℝ) - 1)) := by apply div_nonneg <;> linarith
    have : 0 ≤ 1 / (2 * ((M : ℝ) - k)) := by apply div_nonneg <;> linarith
    positivity



/-- generic shifted Parseval at a real frequency -/
theorem parseval_gen (N : ℕ) (hN : 0 < N) (g : ℕ → ℂ) (β : ℝ) :
    ∑ u ∈ range N, ((‖(1 / (N : ℂ)) * ∑ r ∈ range N, g r * e (-((r : ℝ) * (u : ℝ) / (N : ℝ)))‖ ^ 2 : ℝ) : ℂ)
        * e (β * (u : ℝ) / (N : ℝ))
      = ∑ d ∈ range N, ((1 / (N : ℂ)) * ∑ x ∈ range N, g ((x + d) % N) * (starRingEnd ℂ) (g x)) *
          ((1 / (N : ℂ)) * ∑ u ∈ range N, e (((β - (d : ℝ)) / (N : ℝ)) * (u : ℝ))) := by
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hc : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * (starRingEnd ℂ) z := by
    intro z; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  -- Step A
  have hA : ∀ u ∈ range N, ((‖(1 / (N : ℂ)) * ∑ r ∈ range N, g r * e (-((r : ℝ) * (u : ℝ) / (N : ℝ)))‖ ^ 2 : ℝ) : ℂ)
        * e (β * (u : ℝ) / (N : ℝ))
      = (1 / (N : ℂ)) ^ 2 * ∑ r ∈ range N, ∑ r' ∈ range N,
          g r * (starRingEnd ℂ) (g r') * e (((β + (r' : ℝ) - (r : ℝ)) / (N : ℝ)) * (u : ℝ)) := by
    intro u _
    rw [hc]
    simp only [map_mul, map_sum, map_div₀, map_one, map_natCast]
    have hconj : ∀ r : ℕ, (starRingEnd ℂ) (e (-((r : ℝ) * (u : ℝ) / (N : ℝ)))) = e ((r : ℝ) * (u : ℝ) / (N : ℝ)) := by
      intro r; rw [e_neg, Complex.conj_conj]
    simp_rw [hconj]
    rw [mul_mul_mul_comm, ← sq]
    rw [mul_assoc]
    refine congrArg (fun z => (1 / (N : ℂ)) ^ 2 * z) ?_
    rw [Finset.sum_mul_sum, Finset.sum_mul]
    refine sum_congr rfl (fun r _ => ?_)
    rw [Finset.sum_mul]
    refine sum_congr rfl (fun r' _ => ?_)
    have : ((β + (r' : ℝ) - (r : ℝ)) / (N : ℝ)) * (u : ℝ)
        = β * (u : ℝ) / (N : ℝ) + ((r' : ℝ) * (u : ℝ) / (N : ℝ)) + -((r : ℝ) * (u : ℝ) / (N : ℝ)) := by
      field_simp
      ring
    rw [this, e_add, e_add]
    ring
  rw [Finset.sum_congr rfl hA]
  have hL : ∑ u ∈ range N, (1 / (N : ℂ)) ^ 2 * ∑ r ∈ range N, ∑ r' ∈ range N,
          g r * (starRingEnd ℂ) (g r') * e (((β + (r' : ℝ) - (r : ℝ)) / (N : ℝ)) * (u : ℝ))
      = (1 / (N : ℂ)) ^ 2 * ∑ r ∈ range N, ∑ r' ∈ range N,
          g r * (starRingEnd ℂ) (g r') * ∑ u ∈ range N, e (((β + (r' : ℝ) - (r : ℝ)) / (N : ℝ)) * (u : ℝ)) := by
    rw [← Finset.mul_sum]
    refine congrArg (fun z => (1 / (N : ℂ)) ^ 2 * z) ?_
    rw [Finset.sum_comm]
    refine sum_congr rfl (fun r _ => ?_)
    rw [Finset.sum_comm]
    refine sum_congr rfl (fun r' _ => ?_)
    rw [Finset.mul_sum]
  rw [hL]
  -- RHS
  have hR : ∑ d ∈ range N, ((1 / (N : ℂ)) * ∑ x ∈ range N, g ((x + d) % N) * (starRingEnd ℂ) (g x)) *
          ((1 / (N : ℂ)) * ∑ u ∈ range N, e (((β - (d : ℝ)) / (N : ℝ)) * (u : ℝ)))
      = (1 / (N : ℂ)) ^ 2 * ∑ x ∈ range N, ∑ d ∈ range N, g ((x + d) % N) * (starRingEnd ℂ) (g x) *
          ∑ u ∈ range N, e (((β - (d : ℝ)) / (N : ℝ)) * (u : ℝ)) := by
    have h : ∀ d ∈ range N, ((1 / (N : ℂ)) * ∑ x ∈ range N, g ((x + d) % N) * (starRingEnd ℂ) (g x)) *
          ((1 / (N : ℂ)) * ∑ u ∈ range N, e (((β - (d : ℝ)) / (N : ℝ)) * (u : ℝ)))
        = (1 / (N : ℂ)) ^ 2 * ∑ x ∈ range N, g ((x + d) % N) * (starRingEnd ℂ) (g x) *
          ∑ u ∈ range N, e (((β - (d : ℝ)) / (N : ℝ)) * (u : ℝ)) := by
      intro d _
      rw [mul_mul_mul_comm, ← sq, Finset.sum_mul]
    rw [sum_congr rfl h, ← Finset.mul_sum, Finset.sum_comm]
  rw [hR]
  refine congrArg (fun z => (1 / (N : ℂ)) ^ 2 * z) ?_
  have hshift : ∀ x ∈ range N, ∑ d ∈ range N, g ((x + d) % N) * (starRingEnd ℂ) (g x) *
          ∑ u ∈ range N, e (((β - (d : ℝ)) / (N : ℝ)) * (u : ℝ))
      = ∑ r ∈ range N, g r * (starRingEnd ℂ) (g x) *
          ∑ u ∈ range N, e (((β + (x : ℝ) - (r : ℝ)) / (N : ℝ)) * (u : ℝ)) := by
    intro x _
    rw [← sum_range_shift N x hN (fun r => g r * (starRingEnd ℂ) (g x) *
          ∑ u ∈ range N, e (((β + (x : ℝ) - (r : ℝ)) / (N : ℝ)) * (u : ℝ)))]
    refine sum_congr rfl (fun d _ => ?_)
    beta_reduce
    refine congrArg (fun z => g ((x + d) % N) * (starRingEnd ℂ) (g x) * z) ?_
    refine sum_congr rfl (fun u _ => ?_)
    have hq := Nat.div_add_mod (x + d) N
    have hqr : (x : ℝ) + d = N * (((x + d) / N : ℕ) : ℝ) + (((x + d) % N : ℕ) : ℝ) := by
      exact_mod_cast hq.symm
    have h1 : β + (x : ℝ) - (((x + d) % N : ℕ) : ℝ) = (β - (d : ℝ)) + (N : ℝ) * (((x + d) / N : ℕ) : ℝ) := by
      linarith
    generalize ((x + d) / N) = q at h1
    have h2 : ((β + (x : ℝ) - (((x + d) % N : ℕ) : ℝ)) / (N : ℝ)) * (u : ℝ)
        = ((β - (d : ℝ)) / (N : ℝ)) * (u : ℝ) + (((q : ℤ) * (u : ℤ) : ℤ) : ℝ) := by
      rw [h1]; push_cast; field_simp
    rw [h2, e_add, e_int, mul_one]
  rw [Finset.sum_congr rfl hshift, Finset.sum_comm]



noncomputable def ggf (b : ℕ) (γ : ℝ) (W : ℕ) (r : ℕ) : ℂ :=
  e (γ * (sb b ((r % b ^ W : ℕ) : ℤ) : ℝ))

theorem ghat_eq (b : ℕ) (γ : ℝ) (W u : ℕ) :
    ghat b γ W (u : ℤ) = (1 / ((b ^ W : ℕ) : ℂ)) * ∑ r ∈ range (b ^ W),
      ggf b γ W r * e (-((r : ℝ) * (u : ℝ) / ((b ^ W : ℕ) : ℝ))) := by
  unfold ghat ggf
  push_cast
  rfl

theorem autoA_eq (b : ℕ) (γ : ℝ) (W d : ℕ) :
    autoA b γ W d = (1 / ((b ^ W : ℕ) : ℂ)) * ∑ x ∈ range (b ^ W),
      ggf b γ W ((x + d) % b ^ W) * (starRingEnd ℂ) (ggf b γ W x) := by
  unfold autoA
  have : ((b ^ W : ℕ) : ℂ) = (b : ℂ) ^ W := by push_cast; rfl
  rw [this]
  refine congrArg (fun z => (1 / (b : ℂ) ^ W) * z) ?_
  refine sum_congr rfl (fun x hx => ?_)
  have hx' : x % b ^ W = x := Nat.mod_eq_of_lt (mem_range.mp hx)
  unfold ggf
  rw [Nat.mod_mod, hx', ← e_neg, ← e_add]
  congr 1
  ring

theorem T_eq (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (W : ℕ) (β : ℝ) :
    ∑ u ∈ range (b ^ W), ((‖ghat b γ W (u : ℤ)‖ ^ 2 : ℝ) : ℂ) * e (β * (u : ℝ) / ((b ^ W : ℕ) : ℝ))
      = ∑ d ∈ range (b ^ W), autoA b γ W d *
          ((1 / ((b ^ W : ℕ) : ℂ)) * ∑ u ∈ range (b ^ W),
            e (((β - (d : ℝ)) / ((b ^ W : ℕ) : ℝ)) * (u : ℝ))) := by
  have hN : 0 < b ^ W := pow_pos (by omega) W
  have := parseval_gen (b ^ W) hN (ggf b γ W) β
  simp_rw [ghat_eq, autoA_eq]
  exact this



noncomputable def Tz (b : ℕ) (γ : ℝ) (W : ℕ) (α : ℝ) (δ : ℤ) : ℂ :=
  ∑ u ∈ range (b ^ W), ((‖ghat b γ W (u : ℤ)‖ ^ 2 : ℝ) : ℂ) *
    e ((δ : ℝ) * α * (u : ℝ) / ((b ^ W : ℕ) : ℝ))

theorem Tz_neg (b : ℕ) (γ : ℝ) (W : ℕ) (α : ℝ) (δ : ℤ) :
    Tz b γ W α (-δ) = (starRingEnd ℂ) (Tz b γ W α δ) := by
  unfold Tz
  rw [map_sum]
  refine sum_congr rfl (fun u _ => ?_)
  rw [map_mul, Complex.conj_ofReal, ← e_neg]
  congr 2
  push_cast; ring

theorem Tz_norm_natAbs (b : ℕ) (γ : ℝ) (W : ℕ) (α : ℝ) (δ : ℤ) :
    ‖Tz b γ W α δ‖ = ‖Tz b γ W α (δ.natAbs : ℤ)‖ := by
  rcases Int.natAbs_eq δ with h | h
  · rw [← h]
  · conv_lhs => rw [h]
    rw [Tz_neg, Complex.norm_conj]

theorem Tz_le (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (W r1 K : ℕ) (v : ℕ) :
    ‖Tz b γ W ((K : ℝ) / (b : ℝ) ^ r1) (v : ℤ)‖ ≤
      ∑ j ∈ range (b ^ W), Dm (b ^ W) j * ‖autoA b γ W ((K * v / b ^ r1 + j) % b ^ W)‖ := by
  have hN : 0 < b ^ W := pow_pos (by omega) W
  have hr : 0 < b ^ r1 := pow_pos (by omega) r1
  set N := b ^ W with hNdef
  set h := K * v / b ^ r1 with hh
  set m := K * v % b ^ r1 with hm
  have hKv : b ^ r1 * h + m = K * v := Nat.div_add_mod (K * v) (b ^ r1)
  have hmlt : m < b ^ r1 := Nat.mod_lt _ hr
  have hrR : (0 : ℝ) < ((b ^ r1 : ℕ) : ℝ) := by exact_mod_cast hr
  set θ : ℝ := (m : ℝ) / ((b ^ r1 : ℕ) : ℝ) with hθ
  have hθ0 : 0 ≤ θ := by positivity
  have hθ1 : θ < 1 := by
    rw [hθ, div_lt_one hrR]; exact_mod_cast hmlt
  set β : ℝ := (v : ℝ) * ((K : ℝ) / (b : ℝ) ^ r1) with hβ
  have hβe : β = (h : ℝ) + θ := by
    have hc : (b : ℝ) ^ r1 * (h : ℝ) + (m : ℝ) = (K : ℝ) * (v : ℝ) := by
      exact_mod_cast hKv
    rw [hβ, hθ]; push_cast
    field_simp
    linarith
  have h1 : Tz b γ W ((K : ℝ) / (b : ℝ) ^ r1) (v : ℤ) =
      ∑ d ∈ range N, autoA b γ W d *
        ((1 / ((N : ℕ) : ℂ)) * ∑ u ∈ range N, e (((β - (d : ℝ)) / ((N : ℕ) : ℝ)) * (u : ℝ))) := by
    rw [← T_eq b hb γ W β]
    unfold Tz
    refine sum_congr rfl (fun u _ => ?_)
    congr 2
  rw [h1]
  refine (norm_sum_le _ _).trans ?_
  have h2 : ∀ d ∈ range N, ‖autoA b γ W d *
        ((1 / ((N : ℕ) : ℂ)) * ∑ u ∈ range N, e (((β - (d : ℝ)) / ((N : ℕ) : ℝ)) * (u : ℝ)))‖
      = ‖autoA b γ W d‖ * Kd N ((β - (d : ℝ)) / (N : ℝ)) := by
    intro d _
    rw [norm_mul]; rfl
  rw [sum_congr rfl h2]
  rw [← sum_range_shift N h hN]
  refine sum_le_sum (fun j hj => ?_)
  have hjN : j < N := mem_range.mp hj
  have hq := Nat.div_add_mod (h + j) N
  have hqr : (h : ℝ) + j = (N : ℝ) * (((h + j) / N : ℕ) : ℝ) + (((h + j) % N : ℕ) : ℝ) := by
    exact_mod_cast hq.symm
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have key : Kd N ((β - (((h + j) % N : ℕ) : ℝ)) / (N : ℝ)) ≤ Dm N j := by
    generalize ((h + j) / N) = q at hqr
    have : (β - (((h + j) % N : ℕ) : ℝ)) / (N : ℝ)
        = -((((j : ℝ) - θ) / (N : ℝ)) + ((-(q : ℤ) : ℤ) : ℝ)) := by
      rw [hβe]; push_cast
      field_simp
      linarith
    rw [this, Kd_neg]
    exact Kd_le_Dm N hN j hjN θ hθ0 hθ1 _
  have hn : 0 ≤ ‖autoA b γ W ((h + j) % N)‖ := norm_nonneg _
  calc ‖autoA b γ W ((h + j) % N)‖ * Kd N ((β - (((h + j) % N : ℕ) : ℝ)) / (N : ℝ))
      ≤ ‖autoA b γ W ((h + j) % N)‖ * Dm N j := mul_le_mul_of_nonneg_left key hn
    _ = _ := mul_comm _ _



theorem KS_expand (S : ℕ) (θ : ℝ) :
    ((KS S θ : ℝ) : ℂ) = (1 / (S : ℂ)) ^ 2 * ∑ s ∈ range S, ∑ s' ∈ range S,
      e (((s : ℝ) - (s' : ℝ)) * θ) := by
  unfold KS
  rw [Complex.ofReal_pow]
  have hc0 : ∀ z : ℂ, ((‖z‖ : ℝ) : ℂ) ^ 2 = z * (starRingEnd ℂ) z := by
    intro z; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
  have hc := hc0 ((1 / (S : ℂ)) * ∑ s ∈ range S, e ((s : ℝ) * θ))
  rw [hc]
  simp only [map_mul, map_sum, map_div₀, map_one, map_natCast]
  have hconj : ∀ s : ℕ, (starRingEnd ℂ) (e ((s : ℝ) * θ)) = e (-((s : ℝ) * θ)) := by
    intro s; rw [e_neg]
  simp_rw [hconj]
  rw [mul_mul_mul_comm, ← sq, Finset.sum_mul_sum]
  refine congrArg (fun z => (1 / (S : ℂ)) ^ 2 * z) ?_
  refine sum_congr rfl (fun s _ => sum_congr rfl (fun s' _ => ?_))
  rw [← e_add]
  congr 1
  ring

theorem KS_sum_le (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (W0 r1 K S : ℕ) (hW0 : 1 ≤ W0) (hS : 1 ≤ S)
    (φ B : ℝ)
    (hB : ∀ j < b ^ W0, (1 / (S : ℝ)) * ∑ v ∈ range S,
        ‖autoA b γ W0 ((K * v / b ^ r1 + j) % b ^ W0)‖ ≤ B) :
    ∑ u ∈ range (b ^ W0), ‖ghat b γ W0 (u : ℤ)‖ ^ 2 *
        KS S ((K : ℝ) * (u : ℝ) / (b : ℝ) ^ (W0 + r1) - φ)
      ≤ 2 * B * (3 + (W0 : ℝ) * Real.log b) := by
  have hN : 0 < b ^ W0 := pow_pos (by omega) W0
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hSC : (S : ℂ) ≠ 0 := by exact_mod_cast (by omega : S ≠ 0)
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  set α : ℝ := (K : ℝ) / (b : ℝ) ^ r1 with hα
  set Z : ℝ := ∑ u ∈ range (b ^ W0), ‖ghat b γ W0 (u : ℤ)‖ ^ 2 *
        KS S ((K : ℝ) * (u : ℝ) / (b : ℝ) ^ (W0 + r1) - φ) with hZ
  have hB0 : 0 ≤ B := by
    have := hB 0 hN
    exact le_trans (by positivity) this
  -- the complex form
  have hθ : ∀ u : ℕ, (K : ℝ) * (u : ℝ) / (b : ℝ) ^ (W0 + r1)
      = α * (u : ℝ) / ((b ^ W0 : ℕ) : ℝ) := by
    intro u
    rw [hα]; push_cast; rw [pow_add]
    field_simp
  have hZc : (Z : ℂ) = (1 / (S : ℂ)) ^ 2 * ∑ s ∈ range S, ∑ s' ∈ range S,
      (e (-((((s : ℤ) - (s' : ℤ) : ℤ) : ℝ) * φ)) * Tz b γ W0 α ((s : ℤ) - (s' : ℤ))) := by
    rw [hZ, Complex.ofReal_sum]
    have h1 : ∀ u ∈ range (b ^ W0), (((‖ghat b γ W0 (u : ℤ)‖ ^ 2 *
        KS S ((K : ℝ) * (u : ℝ) / (b : ℝ) ^ (W0 + r1) - φ) : ℝ)) : ℂ)
        = (1 / (S : ℂ)) ^ 2 * ∑ s ∈ range S, ∑ s' ∈ range S,
          (((‖ghat b γ W0 (u : ℤ)‖ ^ 2 : ℝ) : ℂ) *
            (e (-((((s : ℤ) - (s' : ℤ) : ℤ) : ℝ) * φ)) *
              e ((((s : ℤ) - (s' : ℤ) : ℤ) : ℝ) * α * (u : ℝ) / ((b ^ W0 : ℕ) : ℝ)))) := by
      intro u _
      rw [Complex.ofReal_mul, KS_expand, hθ u]
      rw [mul_comm, mul_assoc]
      refine congrArg (fun z => (1 / (S : ℂ)) ^ 2 * z) ?_
      rw [mul_comm, Finset.mul_sum]
      refine sum_congr rfl (fun s _ => ?_)
      rw [Finset.mul_sum]
      refine sum_congr rfl (fun s' _ => ?_)
      rw [← e_add]
      congr 2
      push_cast; ring
    rw [sum_congr rfl h1, ← Finset.mul_sum, Finset.sum_comm]
    refine congrArg (fun z => (1 / (S : ℂ)) ^ 2 * z) ?_
    refine sum_congr rfl (fun s _ => ?_)
    rw [Finset.sum_comm]
    refine sum_congr rfl (fun s' _ => ?_)
    unfold Tz
    rw [Finset.mul_sum]
    refine sum_congr rfl (fun u _ => ?_)
    ring
  -- norm bound
  have hZle : Z ≤ (1 / (S : ℝ)) ^ 2 * ∑ s ∈ range S, ∑ s' ∈ range S,
      ‖Tz b γ W0 α (((s : ℤ) - (s' : ℤ)).natAbs : ℤ)‖ := by
    have h0 : Z ≤ ‖(Z : ℂ)‖ := by
      rw [Complex.norm_real]; exact le_trans (le_abs_self Z) (by simp [Real.norm_eq_abs])
    refine h0.trans ?_
    rw [hZc, norm_mul, norm_pow, norm_div, norm_one, Complex.norm_natCast]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (norm_sum_le _ _).trans (sum_le_sum (fun s _ => ?_))
    refine (norm_sum_le _ _).trans (sum_le_sum (fun s' _ => ?_))
    rw [norm_mul, norm_e, one_mul, Tz_norm_natAbs]
  set F : ℕ → ℝ := fun v => ‖Tz b γ W0 α (v : ℤ)‖ with hF
  have hF0 : ∀ v, 0 ≤ F v := fun v => norm_nonneg _
  have hpc := pair_count S F hF0
  have hFle : ∀ v, F v ≤ ∑ j ∈ range (b ^ W0), Dm (b ^ W0) j *
      ‖autoA b γ W0 ((K * v / b ^ r1 + j) % b ^ W0)‖ := fun v => Tz_le b hb γ W0 r1 K v
  have hsumF : ∑ v ∈ range S, F v ≤ (S : ℝ) * B * (3 + (W0 : ℝ) * Real.log b) := by
    have e1 : ∑ v ∈ range S, F v ≤ ∑ v ∈ range S, ∑ j ∈ range (b ^ W0), Dm (b ^ W0) j *
        ‖autoA b γ W0 ((K * v / b ^ r1 + j) % b ^ W0)‖ := sum_le_sum (fun v _ => hFle v)
    refine e1.trans ?_
    rw [Finset.sum_comm]
    have e2 : ∀ j ∈ range (b ^ W0), ∑ v ∈ range S, Dm (b ^ W0) j *
        ‖autoA b γ W0 ((K * v / b ^ r1 + j) % b ^ W0)‖ ≤ Dm (b ^ W0) j * ((S : ℝ) * B) := by
      intro j hj
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (Dm_nonneg _ _ (mem_range.mp hj))
      have := hB j (mem_range.mp hj)
      rw [one_div, inv_mul_le_iff₀ hSR] at this
      exact this
    refine (sum_le_sum e2).trans ?_
    rw [← Finset.sum_mul]
    have e3 := Dm_sum (b ^ W0) hN
    have e4 : Real.log ((b ^ W0 : ℕ) : ℝ) = (W0 : ℝ) * Real.log b := by
      push_cast; rw [Real.log_pow]
    rw [e4] at e3
    have hSB : 0 ≤ (S : ℝ) * B := by positivity
    calc (∑ j ∈ range (b ^ W0), Dm (b ^ W0) j) * ((S : ℝ) * B)
        ≤ (3 + (W0 : ℝ) * Real.log b) * ((S : ℝ) * B) := mul_le_mul_of_nonneg_right e3 hSB
      _ = _ := by ring
  calc Z ≤ (1 / (S : ℝ)) ^ 2 * ∑ s ∈ range S, ∑ s' ∈ range S, F (((s : ℤ) - s').natAbs) := hZle
    _ ≤ (1 / (S : ℝ)) ^ 2 * (2 * S * ∑ v ∈ range S, F v) :=
        mul_le_mul_of_nonneg_left hpc (by positivity)
    _ ≤ (1 / (S : ℝ)) ^ 2 * (2 * S * ((S : ℝ) * B * (3 + (W0 : ℝ) * Real.log b))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsumF (by positivity)) (by positivity)
    _ = 2 * B * (3 + (W0 : ℝ) * Real.log b) := by field_simp


end H4P.SpecD5

#print axioms H4P.SpecD5.KS_sum_le
