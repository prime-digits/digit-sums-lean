import Mathlib
import DigitSums.H4.IntQuadSkeleton

open Finset Polynomial
open scoped Classical
open H4.Int

namespace H4.IntQ

theorem bands_exist_proof (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : P.natDegree = 2) (pr : Prm)
    (hE : HaightOK P.natDegree pr.m pr.E) (ha1 : lam P.natDegree ≤ pr.a0)
    (ha2 : pr.a0 ≤ 2 * lam P.natDegree) (hk : 1 ≤ pr.k) :
    ∃ ν1 : ℕ, ∃ bands : ℕ → Bands, ∀ ν, ν1 ≤ ν → BandsOK P pr ν (bands ν) := by
  have hm : 1 ≤ pr.m := hE.1
  have hmR : (1 : ℝ) ≤ pr.m := by exact_mod_cast hm
  have hmk1 : (1 : ℝ) ≤ (pr.m : ℝ) ^ pr.k := one_le_pow₀ hmR
  have hmk : (0 : ℝ) < (pr.m : ℝ) ^ pr.k := by linarith
  have hdR : (2 : ℝ) ≤ P.natDegree := by rw [hd]; norm_num
  have hlam : lam P.natDegree = 1 / (1000 * (P.natDegree : ℝ)) := rfl
  have hlam0 : 0 < lam P.natDegree := by rw [hlam]; positivity
  have hlam1 : lam P.natDegree ≤ 1 / 2000 := by
    rw [hlam, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hΔ : Dl P.natDegree pr = 2 * lam P.natDegree / (pr.m : ℝ) ^ pr.k := rfl
  have hΔ0 : 0 < Dl P.natDegree pr := by rw [hΔ]; positivity
  have hΔ1 : Dl P.natDegree pr ≤ 1 / 1000 := by
    rw [hΔ, div_le_iff₀ hmk]; nlinarith
  have hrep : ∀ i : ℕ, ∃ l : ℤ, ∃ e e' : ℕ,
      ((i : ℝ) * Dl P.natDegree pr ≤ P.natDegree + 1 →
        0 ≤ l ∧ l ≤ lmax P.natDegree ∧ e ∈ digitSet pr.m pr.E pr.k ∧ e' ∈ digitSet pr.m pr.E pr.k ∧
          (l : ℝ) * (pr.m : ℝ) ^ pr.k + e - e' = i) := by
    intro i
    by_cases hi : (i : ℝ) * Dl P.natDegree pr ≤ P.natDegree + 1
    · obtain ⟨l, hl0, hl1, e, he, e', he', h⟩ :=
        claim_bands_exist_rep P.natDegree pr.m pr.E hE pr.k hlam0 i hi
      exact ⟨l, e, e', fun _ => ⟨hl0, hl1, he, he', h⟩⟩
    · exact ⟨0, 0, 0, fun h => absurd h hi⟩
  choose L E1 E2 hr using hrep
  let pv : ℕ → ℕ → ℕ := fun ν i =>
    ⌈2 * lam P.natDegree * (((L i : ℤ) : ℝ) + (((E1 i : ℕ) : ℝ) - ((E2 i : ℕ) : ℝ)) / (pr.m : ℝ) ^ pr.k) * ν⌉₊
  let av : ℕ → ℕ → ℕ := fun ν i =>
    ⌊(pr.a0 + lam P.natDegree * ((E1 i : ℕ) : ℝ) / (pr.m : ℝ) ^ pr.k) * ν⌋₊
  let ν1 : ℕ := ⌈8 / Dl P.natDegree pr⌉₊ + 2 * pr.CP + 1
  have key : ∀ ν : ℕ, ∃ i0 n : ℕ, ν1 ≤ ν → (1 ≤ n ∧
      (∀ h, h ≤ n → ((cbIdx i0 n h : ℕ) : ℝ) * (Dl P.natDegree pr * ν) ≤
          ((P.natDegree * ν + pr.CP : ℕ) : ℝ) + 3 * (Dl P.natDegree pr * ν) / 2) ∧
      ∀ h, h ≤ n →
        (Dl P.natDegree pr * ν) / 4 ≤ (cbB (2 * Aex ν) (P.natDegree * ν + pr.CP) i0 n (pv ν) (h + 1) : ℝ)
            - cbB (2 * Aex ν) (P.natDegree * ν + pr.CP) i0 n (pv ν) h ∧
        (cbB (2 * Aex ν) (P.natDegree * ν + pr.CP) i0 n (pv ν) (h + 1) : ℝ)
            - cbB (2 * Aex ν) (P.natDegree * ν + pr.CP) i0 n (pv ν) h ≤ 3 * (Dl P.natDegree pr * ν) ∧
        cbB (2 * Aex ν) (P.natDegree * ν + pr.CP) i0 n (pv ν) (h + 1) ≤ pv ν (cbIdx i0 n h) ∧
        (pv ν (cbIdx i0 n h) : ℝ) ≤ cbB (2 * Aex ν) (P.natDegree * ν + pr.CP) i0 n (pv ν) h
            + 4 * (Dl P.natDegree pr * ν)) := by
    intro ν
    by_cases hν : ν1 ≤ ν
    · have hνR : (ν : ℝ) ≥ 8 / Dl P.natDegree pr := by
        have : 8 / Dl P.natDegree pr ≤ ⌈8 / Dl P.natDegree pr⌉₊ := Nat.le_ceil _
        have h2 : ⌈8 / Dl P.natDegree pr⌉₊ ≤ ν := by omega
        have : ((⌈8 / Dl P.natDegree pr⌉₊ : ℕ) : ℝ) ≤ ν := by exact_mod_cast h2
        linarith [Nat.le_ceil (8 / Dl P.natDegree pr)]
      have hCP : 2 * pr.CP + 1 ≤ ν := by omega
      have hCPR : 2 * (pr.CP : ℝ) + 1 ≤ ν := by exact_mod_cast hCP
      have hν0 : (0 : ℝ) < ν := by linarith [(Nat.cast_nonneg pr.CP : (0:ℝ) ≤ pr.CP)]
      have hw : 8 ≤ Dl P.natDegree pr * ν := by
        have := (div_le_iff₀ hΔ0).1 hνR
        linarith
      have hA : ((2 * Aex ν : ℕ) : ℝ) ≤ 9 / 5 * ν := by
        have : ((Aex ν : ℕ) : ℝ) ≤ 0.9 * ν := Nat.floor_le (by positivity)
        push_cast at this ⊢; linarith
      have hT : ((2 * Aex ν : ℕ) : ℝ) + 3 * (Dl P.natDegree pr * ν) ≤ ((P.natDegree * ν + pr.CP : ℕ) : ℝ) := by
        push_cast at hA ⊢
        have : (2 : ℝ) * ν ≤ P.natDegree * ν := by nlinarith
        have h5 : Dl P.natDegree pr * ν ≤ ν / 1000 := by nlinarith
        nlinarith [(Nat.cast_nonneg pr.CP : (0:ℝ) ≤ pr.CP)]
      have hpvb : ∀ i : ℕ, (i : ℝ) * (Dl P.natDegree pr * ν) ≤ ((P.natDegree * ν + pr.CP : ℕ) : ℝ) +
          3 * (Dl P.natDegree pr * ν) / 2 →
          (i : ℝ) * (Dl P.natDegree pr * ν) ≤ pv ν i ∧ (pv ν i : ℝ) < i * (Dl P.natDegree pr * ν) + 1 := by
        intro i hi
        have hcond : (i : ℝ) * Dl P.natDegree pr ≤ P.natDegree + 1 := by
          have : (i : ℝ) * Dl P.natDegree pr * ν ≤ (P.natDegree + 1) * ν := by
            push_cast at hi
            nlinarith
          exact le_of_mul_le_mul_right this hν0
        obtain ⟨-, -, -, -, hrr⟩ := hr i hcond
        have hx : 2 * lam P.natDegree * (((L i : ℤ) : ℝ) + (((E1 i : ℕ) : ℝ) - ((E2 i : ℕ) : ℝ)) /
            (pr.m : ℝ) ^ pr.k) * ν = (i : ℝ) * (Dl P.natDegree pr * ν) := by
          rw [hΔ]
          have : ((L i : ℤ) : ℝ) + (((E1 i : ℕ) : ℝ) - ((E2 i : ℕ) : ℝ)) / (pr.m : ℝ) ^ pr.k
              = i / (pr.m : ℝ) ^ pr.k := by
            field_simp; linarith
          rw [this]; field_simp
        have hnn : (0 : ℝ) ≤ (i : ℝ) * (Dl P.natDegree pr * ν) := by positivity
        have hpe : pv ν i = ⌈(i : ℝ) * (Dl P.natDegree pr * ν)⌉₊ := by
          show ⌈_⌉₊ = _
          rw [hx]
        rw [hpe]
        exact ⟨Nat.le_ceil _, Nat.ceil_lt_add_one hnn⟩
      obtain ⟨i0, n, h1, h2, h3⟩ := claim_bands_exist_core (Dl P.natDegree pr * ν) hw (2 * Aex ν)
        (P.natDegree * ν + pr.CP) hT (pv ν) hpvb
      exact ⟨i0, n, fun _ => ⟨h1, h2, h3⟩⟩
    · exact ⟨0, 0, fun h => absurd h hν⟩
  choose i0 n hprop using key
  refine ⟨ν1, fun ν => ⟨n ν + 1,
    fun h => cbB (2 * Aex ν) (P.natDegree * ν + pr.CP) (i0 ν) (n ν) (pv ν) h,
    fun h => cbB (2 * Aex ν) (P.natDegree * ν + pr.CP) (i0 ν) (n ν) (pv ν) (h + 1),
    fun h => pv ν (cbIdx (i0 ν) (n ν) h),
    fun h => av ν (cbIdx (i0 ν) (n ν) h)⟩, ?_⟩
  intro ν hν
  obtain ⟨hn1, hidx, hbd⟩ := hprop ν hν
  have hν0 : 0 < ν := by omega
  have hw : 8 ≤ Dl P.natDegree pr * ν := by
    have hνR : ((⌈8 / Dl P.natDegree pr⌉₊ : ℕ) : ℝ) ≤ ν := by
      have : ⌈8 / Dl P.natDegree pr⌉₊ ≤ ν := by omega
      exact_mod_cast this
    have := (div_le_iff₀ hΔ0).1 (le_trans (Nat.le_ceil _) hνR)
    linarith
  refine ⟨by simp, by simp [cbB_zero, Bands.bot], ?_, fun h hh => rfl, ?_⟩
  · exact cbB_last (2 * Aex ν) (P.natDegree * ν + pr.CP) (i0 ν) (n ν) (pv ν) (n ν + 1) (by omega)
  · intro h hh
    have hh' : h ≤ n ν := by simp at hh; omega
    obtain ⟨b1, b2, b3, b4⟩ := hbd h hh'
    -- grid condition for the index
    have hν0R : (0 : ℝ) < ν := by exact_mod_cast hν0
    have hνR : 2 * (pr.CP : ℝ) + 1 ≤ ν := by
      have : 2 * pr.CP + 1 ≤ ν := by omega
      exact_mod_cast this
    have hcond : ((cbIdx (i0 ν) (n ν) h : ℕ) : ℝ) * Dl P.natDegree pr ≤ P.natDegree + 1 := by
      have hi := hidx h hh'
      have : ((cbIdx (i0 ν) (n ν) h : ℕ) : ℝ) * Dl P.natDegree pr * ν ≤ (P.natDegree + 1) * ν := by
        push_cast at hi
        nlinarith [(Nat.cast_nonneg pr.CP : (0:ℝ) ≤ pr.CP)]
      exact le_of_mul_le_mul_right this hν0R
    obtain ⟨hl0, hl1, he, he', hrr⟩ := hr _ hcond
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact b1
    · beta_reduce; linarith [b2]
    · exact b3
    · beta_reduce; linarith [b4]
    · exact ⟨L _, hl0, hl1, E1 _, he, E2 _, he', rfl, rfl⟩


theorem claimQ_bands_exist_holds : claimQ_bands_exist := by
  intro b hb P hd pr hE h1 h2 hk
  exact bands_exist_proof b hb P hd pr hE h1 h2 hk

end H4.IntQ
