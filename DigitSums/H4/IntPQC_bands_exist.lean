import Mathlib
import DigitSums.H4.IntPairQuadSkeleton
import DigitSums.H4.IntPC_bands_exist

open Finset Polynomial
open scoped Classical
open H4 H4.Int

namespace H4.IntPQ
open H4.IntP

theorem claimPQ_bands_exist_main (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : P.natDegree = 2) (u : ℝ)
    (hu : 0 < u) (pp : PPrm) (hE : HaightOK P.natDegree pp.m pp.E)
    (ha : ∀ s : ℝ, 0 ≤ s → s ≤ 2 → lam P.natDegree ≤ pp.a0 s ∧ pp.a0 s ≤ 2 * lam P.natDegree)
    (hk : 1 ≤ pp.k) :
    ∃ ν1 : ℕ, ∃ bands : ℕ → ℕ → Bands, ∀ ν, ν1 ≤ ν → ∀ K, Kok b u ν K →
      BandsOKP P (pp.at b ν K) ν (tv b ν K) (bands ν K) := by
  have hm : 1 ≤ pp.m := hE.1
  have hmR : (1 : ℝ) ≤ pp.m := by exact_mod_cast hm
  have hmk1 : (1 : ℝ) ≤ (pp.m : ℝ) ^ pp.k := one_le_pow₀ hmR
  have hmk : (0 : ℝ) < (pp.m : ℝ) ^ pp.k := by linarith
  have hdR : (2 : ℝ) ≤ P.natDegree := by rw [hd]; norm_num
  have hlam : lam P.natDegree = 1 / (1000 * (P.natDegree : ℝ)) := rfl
  have hlam0 : 0 < lam P.natDegree := by rw [hlam]; positivity
  have hlam1 : lam P.natDegree ≤ 1 / 2000 := by
    rw [hlam, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  set Δ : ℝ := 2 * lam P.natDegree / (pp.m : ℝ) ^ pp.k with hΔ
  have hΔr : ∀ ν K : ℕ, Dl P.natDegree (pp.at b ν K) = Δ := fun _ _ => rfl
  have hΔ0 : 0 < Δ := by rw [hΔ]; positivity
  have hΔ1 : Δ ≤ 1 / 1000 := by
    rw [hΔ, div_le_iff₀ hmk]; nlinarith
  have hrep : ∀ i : ℕ, ∃ l : ℤ, ∃ e e' : ℕ,
      ((i : ℝ) * Δ ≤ 3 * P.natDegree + 1 →
        0 ≤ l ∧ l ≤ lmaxP P.natDegree ∧ e ∈ digitSet pp.m pp.E pp.k ∧ e' ∈ digitSet pp.m pp.E pp.k ∧
          (l : ℝ) * (pp.m : ℝ) ^ pp.k + e - e' = i) := by
    intro i
    by_cases hi : (i : ℝ) * Δ ≤ 3 * P.natDegree + 1
    · obtain ⟨l, hl0, hl1, e, he, e', he', h⟩ :=
        claimP_bands_exist_rep P.natDegree pp.m pp.E hE pp.k hlam0 i hi
      exact ⟨l, e, e', fun _ => ⟨hl0, hl1, he, he', h⟩⟩
    · exact ⟨0, 0, 0, fun h => absurd h hi⟩
  choose L E1 E2 hr using hrep
  let pv : ℕ → ℕ → ℕ := fun ν i =>
    ⌈2 * lam P.natDegree * (((L i : ℤ) : ℝ) + (((E1 i : ℕ) : ℝ) - ((E2 i : ℕ) : ℝ)) / (pp.m : ℝ) ^ pp.k) * ν⌉₊
  let av : ℕ → ℕ → ℕ → ℕ := fun ν K i =>
    ⌊(pp.a0 (tv b ν K) + lam P.natDegree * ((E1 i : ℕ) : ℝ) / (pp.m : ℝ) ^ pp.k) * ν⌋₊
  let ν1 : ℕ := ⌈8 / Δ⌉₊ + 2 * pp.CP + 1
  have key : ∀ ν K : ℕ, ∃ i0 n : ℕ, ν1 ≤ ν → Kok b u ν K → (1 ≤ n ∧
      (∀ h, h ≤ n → ((cbIdx i0 n h : ℕ) : ℝ) * (Δ * ν) ≤
          ((topP P.natDegree ν (tv b ν K) pp.CP : ℕ) : ℝ) + 3 * (Δ * ν) / 2) ∧
      ∀ h, h ≤ n →
        (Δ * ν) / 4 ≤ (cbB (2 * Aex ν) (topP P.natDegree ν (tv b ν K) pp.CP) i0 n (pv ν) (h + 1) : ℝ)
            - cbB (2 * Aex ν) (topP P.natDegree ν (tv b ν K) pp.CP) i0 n (pv ν) h ∧
        (cbB (2 * Aex ν) (topP P.natDegree ν (tv b ν K) pp.CP) i0 n (pv ν) (h + 1) : ℝ)
            - cbB (2 * Aex ν) (topP P.natDegree ν (tv b ν K) pp.CP) i0 n (pv ν) h ≤ 3 * (Δ * ν) ∧
        cbB (2 * Aex ν) (topP P.natDegree ν (tv b ν K) pp.CP) i0 n (pv ν) (h + 1) ≤ pv ν (cbIdx i0 n h) ∧
        (pv ν (cbIdx i0 n h) : ℝ) ≤ cbB (2 * Aex ν) (topP P.natDegree ν (tv b ν K) pp.CP) i0 n (pv ν) h
            + 4 * (Δ * ν)) := by
    intro ν K
    by_cases hν : ν1 ≤ ν ∧ Kok b u ν K
    · obtain ⟨hν, hK⟩ := hν
      have hνR : (ν : ℝ) ≥ 8 / Δ := by
        have : 8 / Δ ≤ ⌈8 / Δ⌉₊ := Nat.le_ceil _
        have h2 : ⌈8 / Δ⌉₊ ≤ ν := by omega
        have : ((⌈8 / Δ⌉₊ : ℕ) : ℝ) ≤ ν := by exact_mod_cast h2
        linarith [Nat.le_ceil (8 / Δ)]
      have hCP : 2 * pp.CP + 1 ≤ ν := by omega
      have hCPR : 2 * (pp.CP : ℝ) + 1 ≤ ν := by exact_mod_cast hCP
      have hν0 : (0 : ℝ) < ν := by linarith [(Nat.cast_nonneg pp.CP : (0:ℝ) ≤ pp.CP)]
      have hw : 8 ≤ Δ * ν := by
        have := (div_le_iff₀ hΔ0).1 hνR
        linarith
      obtain ⟨ht0, ht2⟩ := tv_bounds hb (by omega) (Kok_one_le hb hu hK) hK.2
      set t : ℝ := tv b ν K with ht
      have hceil0 : (0 : ℝ) ≤ (P.natDegree : ℝ) * (1 + t) * ν := by positivity
      have hc1 : (P.natDegree : ℝ) * (1 + t) * ν ≤ ⌈(P.natDegree : ℝ) * (1 + t) * ν⌉₊ :=
        Nat.le_ceil _
      have hc2 : (⌈(P.natDegree : ℝ) * (1 + t) * ν⌉₊ : ℝ) < (P.natDegree : ℝ) * (1 + t) * ν + 1 :=
        Nat.ceil_lt_add_one hceil0
      have hTR : ((topP P.natDegree ν t pp.CP : ℕ) : ℝ)
          = (⌈(P.natDegree : ℝ) * (1 + t) * ν⌉₊ : ℝ) + pp.CP := by
        unfold topP; push_cast; rfl
      have hA : ((2 * Aex ν : ℕ) : ℝ) ≤ 9 / 5 * ν := by
        have : ((Aex ν : ℕ) : ℝ) ≤ 0.9 * ν := Nat.floor_le (by positivity)
        push_cast at this ⊢; linarith
      have hdν : (2 : ℝ) * ν ≤ P.natDegree * ν := by nlinarith
      have hdtν : 0 ≤ (P.natDegree : ℝ) * t * ν := by positivity
      have hdtν2 : (P.natDegree : ℝ) * t * ν ≤ P.natDegree * 2 * ν := by
        have : (P.natDegree : ℝ) * t * ν ≤ P.natDegree * 2 * ν := by
          have h1 : (0 : ℝ) ≤ P.natDegree * ν := by positivity
          nlinarith
        exact this
      have h5 : Δ * ν ≤ ν / 1000 := by nlinarith
      have hT : ((2 * Aex ν : ℕ) : ℝ) + 3 * (Δ * ν) ≤ ((topP P.natDegree ν t pp.CP : ℕ) : ℝ) := by
        rw [hTR]
        nlinarith [(Nat.cast_nonneg pp.CP : (0:ℝ) ≤ pp.CP)]
      have hTup : ((topP P.natDegree ν t pp.CP : ℕ) : ℝ) ≤ 3 * P.natDegree * ν + 1 + pp.CP := by
        rw [hTR]
        nlinarith
      have hpvb : ∀ i : ℕ, (i : ℝ) * (Δ * ν) ≤ ((topP P.natDegree ν t pp.CP : ℕ) : ℝ) +
          3 * (Δ * ν) / 2 →
          (i : ℝ) * (Δ * ν) ≤ pv ν i ∧ (pv ν i : ℝ) < i * (Δ * ν) + 1 := by
        intro i hi
        have hcond : (i : ℝ) * Δ ≤ 3 * P.natDegree + 1 := by
          have : (i : ℝ) * Δ * ν ≤ (3 * P.natDegree + 1) * ν := by
            nlinarith
          exact le_of_mul_le_mul_right this hν0
        obtain ⟨-, -, -, -, hrr⟩ := hr i hcond
        have hx : 2 * lam P.natDegree * (((L i : ℤ) : ℝ) + (((E1 i : ℕ) : ℝ) - ((E2 i : ℕ) : ℝ)) /
            (pp.m : ℝ) ^ pp.k) * ν = (i : ℝ) * (Δ * ν) := by
          rw [hΔ]
          have : ((L i : ℤ) : ℝ) + (((E1 i : ℕ) : ℝ) - ((E2 i : ℕ) : ℝ)) / (pp.m : ℝ) ^ pp.k
              = i / (pp.m : ℝ) ^ pp.k := by
            field_simp; linarith
          rw [this]; field_simp
        have hnn : (0 : ℝ) ≤ (i : ℝ) * (Δ * ν) := by positivity
        have hpe : pv ν i = ⌈(i : ℝ) * (Δ * ν)⌉₊ := by
          show ⌈_⌉₊ = _
          rw [hx]
        rw [hpe]
        exact ⟨Nat.le_ceil _, Nat.ceil_lt_add_one hnn⟩
      obtain ⟨i0, n, h1, h2, h3⟩ := claim_bands_exist_core (Δ * ν) hw (2 * Aex ν)
        (topP P.natDegree ν t pp.CP) hT (pv ν) hpvb
      exact ⟨i0, n, fun _ _ => ⟨h1, h2, h3⟩⟩
    · exact ⟨0, 0, fun h hK => absurd ⟨h, hK⟩ hν⟩
  choose i0 n hprop using key
  refine ⟨ν1, fun ν K => ⟨n ν K + 1,
    fun h => cbB (2 * Aex ν) (topP P.natDegree ν (tv b ν K) pp.CP) (i0 ν K) (n ν K) (pv ν) h,
    fun h => cbB (2 * Aex ν) (topP P.natDegree ν (tv b ν K) pp.CP) (i0 ν K) (n ν K) (pv ν) (h + 1),
    fun h => pv ν (cbIdx (i0 ν K) (n ν K) h),
    fun h => av ν K (cbIdx (i0 ν K) (n ν K) h)⟩, ?_⟩
  intro ν hν K hK
  obtain ⟨hn1, hidx, hbd⟩ := hprop ν K hν hK
  have hν0 : 0 < ν := by omega
  have hw : 8 ≤ Δ * ν := by
    have hνR : ((⌈8 / Δ⌉₊ : ℕ) : ℝ) ≤ ν := by
      have : ⌈8 / Δ⌉₊ ≤ ν := by omega
      exact_mod_cast this
    have := (div_le_iff₀ hΔ0).1 (le_trans (Nat.le_ceil _) hνR)
    linarith
  obtain ⟨ht0, ht2⟩ := tv_bounds hb (by omega) (Kok_one_le hb hu hK) hK.2
  set t : ℝ := tv b ν K with ht
  refine ⟨by simp, by simp [cbB_zero, Bands.bot], ?_, fun h hh => rfl, ?_⟩
  · exact cbB_last (2 * Aex ν) (topP P.natDegree ν t pp.CP) (i0 ν K) (n ν K) (pv ν) (n ν K + 1)
      (by omega)
  · intro h hh
    have hh' : h ≤ n ν K := by simp at hh; omega
    obtain ⟨b1, b2, b3, b4⟩ := hbd h hh'
    have hν0R : (0 : ℝ) < ν := by exact_mod_cast hν0
    have hνR : 2 * (pp.CP : ℝ) + 1 ≤ ν := by
      have : 2 * pp.CP + 1 ≤ ν := by omega
      exact_mod_cast this
    have hνR8 : 8 / Δ ≤ ν := by
      have hνR : ((⌈8 / Δ⌉₊ : ℕ) : ℝ) ≤ ν := by
        have : ⌈8 / Δ⌉₊ ≤ ν := by omega
        exact_mod_cast this
      exact le_trans (Nat.le_ceil _) hνR
    have h5 : Δ * ν ≤ ν / 1000 := by nlinarith
    have hceil0 : (0 : ℝ) ≤ (P.natDegree : ℝ) * (1 + t) * ν := by positivity
    have hc2 : (⌈(P.natDegree : ℝ) * (1 + t) * ν⌉₊ : ℝ) < (P.natDegree : ℝ) * (1 + t) * ν + 1 :=
      Nat.ceil_lt_add_one hceil0
    have hTR : ((topP P.natDegree ν t pp.CP : ℕ) : ℝ)
        = (⌈(P.natDegree : ℝ) * (1 + t) * ν⌉₊ : ℝ) + pp.CP := by
      unfold topP; push_cast; rfl
    have hdtν2 : (P.natDegree : ℝ) * t * ν ≤ P.natDegree * 2 * ν := by
      have h1 : (0 : ℝ) ≤ P.natDegree * ν := by positivity
      nlinarith
    have hTup : ((topP P.natDegree ν t pp.CP : ℕ) : ℝ) ≤ 3 * P.natDegree * ν + 1 + pp.CP := by
      have e : (P.natDegree : ℝ) * (1 + t) * ν = P.natDegree * ν + P.natDegree * t * ν := by ring
      have e2 : (P.natDegree : ℝ) * 2 * ν = 2 * P.natDegree * ν := by ring
      rw [hTR]
      linarith
    have hcond : ((cbIdx (i0 ν K) (n ν K) h : ℕ) : ℝ) * Δ ≤ 3 * P.natDegree + 1 := by
      have hi := hidx h hh'
      have hbig : (8000 : ℝ) ≤ ν := by
        have : (8000 : ℝ) ≤ 8 / Δ := by
          rw [le_div_iff₀ hΔ0]; linarith
        linarith
      have hmul : ((cbIdx (i0 ν K) (n ν K) h : ℕ) : ℝ) * Δ * ν
          = ((cbIdx (i0 ν K) (n ν K) h : ℕ) : ℝ) * (Δ * ν) := by ring
      have hrhs : (3 * (P.natDegree : ℝ) + 1) * ν = 3 * P.natDegree * ν + ν := by ring
      have : ((cbIdx (i0 ν K) (n ν K) h : ℕ) : ℝ) * Δ * ν ≤ (3 * P.natDegree + 1) * ν := by
        rw [hmul, hrhs]
        linarith [(Nat.cast_nonneg pp.CP : (0:ℝ) ≤ pp.CP)]
      exact le_of_mul_le_mul_right this hν0R
    obtain ⟨hl0, hl1, he, he', hrr⟩ := hr _ hcond
    have hD : Dl P.natDegree (pp.at b ν K) = Δ := rfl
    rw [hD]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact b1
    · beta_reduce; linarith [b2]
    · exact b3
    · beta_reduce; linarith [b4]
    · exact ⟨L _, hl0, hl1, E1 _, he, E2 _, he', rfl, rfl⟩

theorem claimPQ_bands_exist_holds : claimPQ_bands_exist := by
  intro b hb P hd u hu pp hE ha hk
  exact claimPQ_bands_exist_main b hb P hd u hu pp hE ha hk

end H4.IntPQ
