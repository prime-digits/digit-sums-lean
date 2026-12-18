import Mathlib
import DigitSums.H4.IntSkeleton
import DigitSums.H4.DigitDiffCover
open Finset Polynomial
namespace H4.Int

/-- digit sets are bounded by `m^k`. -/
theorem claim_bands_exist_sum_lt (m k : ℕ) (c : Fin k → ℕ) (hc : ∀ i, c i < m) :
    ∑ i : Fin k, c i * m ^ (i : ℕ) < m ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    have h1 := ih (fun i => c (Fin.castSucc i)) (fun i => hc _)
    have h2 := hc (Fin.last k)
    simp only [Fin.coe_castSucc, Fin.val_last]
    have h3 : c (Fin.last k) ≤ m - 1 := by omega
    have hm : 1 ≤ m := by omega
    calc _ < m ^ k + c (Fin.last k) * m ^ k := by omega
      _ ≤ m ^ k + (m - 1) * m ^ k := by
          have := Nat.mul_le_mul_right (m ^ k) h3; omega
      _ = m ^ (k + 1) := by
          obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
          simp [pow_succ]; ring

theorem claim_bands_exist_mem_lt (m : ℕ) (E : Finset ℕ) (hE : ∀ x ∈ E, x < m) (k e : ℕ)
    (he : e ∈ digitSet m E k) : e < m ^ k := by
  unfold digitSet at he
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 he
  exact claim_bands_exist_sum_lt m k c fun i => hE _ (Fintype.mem_piFinset.1 hc i)

theorem claim_bands_exist_rep (d m : ℕ) (E : Finset ℕ) (hE : HaightOK d m E) (k : ℕ) (hlam : 0 < lam d)
    (i : ℕ) (hi : (i : ℝ) * (2 * lam d / (m : ℝ) ^ k) ≤ d + 1) :
    ∃ l : ℤ, 0 ≤ l ∧ l ≤ lmax d ∧ ∃ e ∈ digitSet m E k, ∃ e' ∈ digitSet m E k,
      (l : ℝ) * (m : ℝ) ^ k + e - e' = i := by
  obtain ⟨hm, hlt, h0, hcov, -⟩ := hE
  obtain ⟨u, hu, v, hv, huv⟩ := H4.digitSet_diff_cover m hm E hcov k (i : ℤ)
  have hu' := claim_bands_exist_mem_lt m E hlt k u hu
  have hv' := claim_bands_exist_mem_lt m E hlt k v hv
  obtain ⟨c, hc⟩ := (Int.modEq_iff_dvd.mp huv)
  have hmk : (0 : ℝ) < (m : ℝ) ^ k := by
    have : (0 : ℝ) < m := by exact_mod_cast hm
    positivity
  have hc' : (c : ℝ) * (m : ℝ) ^ k = i - u + v := by
    have : ((((m ^ k : ℕ) : ℤ) * c : ℤ) : ℝ) = ((i : ℤ) - ((u : ℤ) - v) : ℤ) := by
      rw [← hc]
    push_cast at this
    linarith
  have hu'' : (u : ℝ) < (m : ℝ) ^ k := by exact_mod_cast hu'
  have hv'' : (v : ℝ) < (m : ℝ) ^ k := by exact_mod_cast hv'
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
  have hv0 : (0 : ℝ) ≤ v := Nat.cast_nonneg _
  have hcpos : (0 : ℤ) ≤ c := by
    by_contra hneg
    have : c ≤ -1 := by omega
    have : (c : ℝ) ≤ -1 := by exact_mod_cast this
    nlinarith
  refine ⟨c, hcpos, ?_, u, hu, v, hv, by linarith⟩
  unfold lmax
  set Cc : ℤ := ⌈((d : ℝ) + 1) / (2 * lam d)⌉ with hCc
  have hCc1 : ((d : ℝ) + 1) / (2 * lam d) ≤ Cc := Int.le_ceil _
  have hl2 : (0 : ℝ) < 2 * lam d := by linarith
  have hi2 : (i : ℝ) ≤ ((d : ℝ) + 1) / (2 * lam d) * (m : ℝ) ^ k := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hl2]
    have : (i : ℝ) * (2 * lam d / (m : ℝ) ^ k) * (m : ℝ) ^ k = i * (2 * lam d) := by
      field_simp
    nlinarith
  by_contra hgt
  have : Cc + 2 ≤ c := by omega
  have : (Cc : ℝ) + 2 ≤ c := by exact_mod_cast this
  nlinarith

/-- band boundaries -/
def cbIdx (i0 n h : ℕ) : ℕ := if h = n then i0 + h + 1 else i0 + h

def cbB (A2 T i0 n : ℕ) (pv : ℕ → ℕ) (k : ℕ) : ℕ :=
  if k = 0 then A2 else if k ≤ n then pv (i0 + k - 1) else T

lemma cbB_zero (A2 T i0 n : ℕ) (pv : ℕ → ℕ) : cbB A2 T i0 n pv 0 = A2 := by simp [cbB]
lemma cbB_mid (A2 T i0 n : ℕ) (pv : ℕ → ℕ) (k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) :
    cbB A2 T i0 n pv k = pv (i0 + k - 1) := by
  unfold cbB; rw [if_neg (by omega), if_pos hkn]
lemma cbB_last (A2 T i0 n : ℕ) (pv : ℕ → ℕ) (k : ℕ) (hk : n < k) :
    cbB A2 T i0 n pv k = T := by
  unfold cbB; rw [if_neg (by omega), if_neg (by omega)]

theorem claim_bands_exist_core (w : ℝ) (hw : 8 ≤ w) (A2 T : ℕ) (hT : (A2 : ℝ) + 3 * w ≤ T)
    (pv : ℕ → ℕ)
    (hpv : ∀ i : ℕ, (i : ℝ) * w ≤ T + 3 * w / 2 → (i : ℝ) * w ≤ pv i ∧ (pv i : ℝ) < i * w + 1) :
    ∃ i0 n : ℕ, 1 ≤ n ∧ (∀ h, h ≤ n → ((cbIdx i0 n h : ℕ) : ℝ) * w ≤ T + 3 * w / 2) ∧
      ∀ h, h ≤ n →
        w / 4 ≤ (cbB A2 T i0 n pv (h + 1) : ℝ) - cbB A2 T i0 n pv h ∧
        (cbB A2 T i0 n pv (h + 1) : ℝ) - cbB A2 T i0 n pv h ≤ 3 * w ∧
        cbB A2 T i0 n pv (h + 1) ≤ pv (cbIdx i0 n h) ∧
        (pv (cbIdx i0 n h) : ℝ) ≤ cbB A2 T i0 n pv h + 4 * w := by
  have hw0 : 0 < w := by linarith
  set x : ℝ := ((A2 : ℝ) + w / 2) / w with hx
  have hxw : x * w = A2 + w / 2 := by rw [hx]; field_simp
  have hx0 : 0 ≤ x := div_nonneg (by positivity) hw0.le
  set i0 : ℕ := ⌈x⌉₊ with hi0
  have h1 : x ≤ i0 := Nat.le_ceil x
  have h2 : (i0 : ℝ) < x + 1 := Nat.ceil_lt_add_one hx0
  have hi0a : (A2 : ℝ) + w / 2 ≤ i0 * w := by nlinarith
  have hi0b : (i0 : ℝ) * w < A2 + 3 * w / 2 := by nlinarith
  set y : ℝ := ((T : ℝ) - w / 2) / w with hy
  have hyw : y * w = T - w / 2 := by rw [hy]; field_simp
  have hA0 : (0 : ℝ) ≤ A2 := Nat.cast_nonneg _
  have hy0 : 0 ≤ y := div_nonneg (by linarith) hw0.le
  set jL : ℕ := ⌊y⌋₊ with hjL
  have h3 : (jL : ℝ) ≤ y := Nat.floor_le hy0
  have h4 : y < jL + 1 := Nat.lt_floor_add_one y
  have hjLa : (jL : ℝ) * w ≤ T - w / 2 := by nlinarith
  have hjLb : (T : ℝ) - w / 2 < (jL + 1) * w := by nlinarith
  have hij : i0 < jL := by
    have : (i0 : ℝ) * w < jL * w := by nlinarith
    have := lt_of_mul_lt_mul_right this hw0.le
    exact_mod_cast this
  obtain ⟨n, hn⟩ : ∃ n, n = jL - i0 + 1 := ⟨_, rfl⟩
  have hidx : ∀ h, h ≤ n → cbIdx i0 n h ≤ jL + 2 := by
    intro h hh; unfold cbIdx; split_ifs <;> omega
  have hbound : ∀ i : ℕ, i ≤ jL + 2 → (i : ℝ) * w ≤ T + 3 * w / 2 := by
    intro i hi
    have : (i : ℝ) ≤ jL + 2 := by exact_mod_cast hi
    nlinarith
  refine ⟨i0, n, by omega, fun h hh => hbound _ (hidx h hh), ?_⟩
  intro h hh
  rcases Nat.eq_zero_or_pos h with rfl | hpos
  · -- first band
    have e1 : cbB A2 T i0 n pv (0 + 1) = pv i0 := by
      rw [cbB_mid _ _ _ _ _ _ (by omega) (by omega)]; congr 1
    have e2 : cbIdx i0 n 0 = i0 := by unfold cbIdx; rw [if_neg (by omega)]; rfl
    rw [e1, cbB_zero, e2]
    have := hpv i0 (hbound i0 (by omega))
    refine ⟨?_, ?_, le_rfl, ?_⟩ <;> linarith [this.1, this.2]
  · rcases Nat.lt_or_ge h n with hlt | hge
    · -- middle band
      obtain ⟨g, rfl⟩ : ∃ g, h = g + 1 := ⟨h - 1, by omega⟩
      have e1 : cbB A2 T i0 n pv (g + 1 + 1) = pv (i0 + g + 1) := by
        rw [cbB_mid _ _ _ _ _ _ (by omega) (by omega)]; congr 1
      have e0 : cbB A2 T i0 n pv (g + 1) = pv (i0 + g) := by
        rw [cbB_mid _ _ _ _ _ _ (by omega) (by omega)]; congr 1
      have e2 : cbIdx i0 n (g + 1) = i0 + g + 1 := by unfold cbIdx; rw [if_neg (by omega)]; rfl
      rw [e1, e0, e2]
      have a1 := hpv (i0 + g + 1) (hbound _ (by omega))
      have a0 := hpv (i0 + g) (hbound _ (by omega))
      push_cast at a1 a0 ⊢
      refine ⟨?_, ?_, le_rfl, ?_⟩ <;> linarith [a1.1, a1.2, a0.1, a0.2]
    · -- last band
      have hhn : h = n := le_antisymm hh hge
      subst hhn
      have e1 : cbB A2 T i0 h pv (h + 1) = T := cbB_last _ _ _ _ _ _ (by omega)
      have e0 : cbB A2 T i0 h pv h = pv jL := by
        rw [cbB_mid _ _ _ _ _ _ (by omega) le_rfl]; congr 1; omega
      have e2 : cbIdx i0 h h = jL + 2 := by unfold cbIdx; rw [if_pos rfl]; omega
      rw [e1, e0, e2]
      have a1 := hpv (jL + 2) (hbound _ le_rfl)
      have a0 := hpv jL (hbound _ (by omega))
      push_cast at a1 a0 ⊢
      refine ⟨?_, ?_, ?_, ?_⟩
      · linarith [a0.1, a0.2]
      · linarith [a0.1, a0.2]
      · have : (T : ℝ) ≤ pv (jL + 2) := by linarith [a1.1]
        exact_mod_cast this
      · linarith [a1.1, a1.2, a0.1, a0.2]


theorem claim_bands_exist_proof (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : 3 ≤ P.natDegree) (pr : Prm)
    (hE : HaightOK P.natDegree pr.m pr.E) (ha1 : lam P.natDegree ≤ pr.a0)
    (ha2 : pr.a0 ≤ 2 * lam P.natDegree) (hk : 1 ≤ pr.k) :
    ∃ ν1 : ℕ, ∃ bands : ℕ → Bands, ∀ ν, ν1 ≤ ν → BandsOK P pr ν (bands ν) := by
  have hm : 1 ≤ pr.m := hE.1
  have hmR : (1 : ℝ) ≤ pr.m := by exact_mod_cast hm
  have hmk1 : (1 : ℝ) ≤ (pr.m : ℝ) ^ pr.k := one_le_pow₀ hmR
  have hmk : (0 : ℝ) < (pr.m : ℝ) ^ pr.k := by linarith
  have hdR : (3 : ℝ) ≤ P.natDegree := by exact_mod_cast hd
  have hlam : lam P.natDegree = 1 / (1000 * (P.natDegree : ℝ)) := rfl
  have hlam0 : 0 < lam P.natDegree := by rw [hlam]; positivity
  have hlam1 : lam P.natDegree ≤ 1 / 3000 := by
    rw [hlam, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hΔ : Dl P.natDegree pr = 2 * lam P.natDegree / (pr.m : ℝ) ^ pr.k := rfl
  have hΔ0 : 0 < Dl P.natDegree pr := by rw [hΔ]; positivity
  have hΔ1 : Dl P.natDegree pr ≤ 1 / 1500 := by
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
        have : (3 : ℝ) * ν ≤ P.natDegree * ν := by nlinarith
        have h5 : Dl P.natDegree pr * ν ≤ ν / 1500 := by nlinarith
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

example : type_of% @claim_bands_exist_proof = type_of% @claim_bands_exist := rfl

end H4.Int
