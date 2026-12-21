import DigitSums.H4P.SpecD5.WindowNodes

/-!
# H4P.SpecD5.WinAC_Mult — `lem:appJ-mult`(b) (Paper 4 v8, App. L, l.1507–1520)

`E_{κ_hi ∈ [0,n)} N(κ + nκ_hi) ≤ 1 + 4τ(n)`, with `N(k̄) = |multSet n k̄|`
(`WindowNodes.multSet`), stated as `∑_{κ_hi < n} N(κ + nκ_hi) ≤ n(1 + 4τ(n))` in `ℕ`, for every
integer `κ` (the paper's `κ ∈ [0,n)` is not needed) and every `n ≥ 1` (not only `n = b^L`).
Numerically checked first: `d1220-scripts/winac_mult_check.py` (`python3 -I`). No `sorry`.
-/

open Finset

namespace H4P.SpecD5.WinAC

open H4P.SpecD5.WindowNodes

/-- Number of `h ∈ [0, n)` with `n ∣ hv - c` is at most `gcd(v, n)`. -/
lemma count_lin (N : ℕ) (hN : 0 < N) (v c : ℤ) :
    ((Ico (0 : ℤ) N).filter (fun h => (N : ℤ) ∣ h * v - c)).card ≤ Int.gcd v N := by
  set g : ℕ := Int.gcd v N with hg
  have hNz : (N : ℤ) ≠ 0 := by exact_mod_cast hN.ne'
  have hgpos : 0 < g := Int.gcd_pos_of_ne_zero_right v hNz
  have hgdvdN : (g : ℤ) ∣ (N : ℤ) := Int.gcd_dvd_right _ _
  have hgdvdv : (g : ℤ) ∣ v := Int.gcd_dvd_left _ _
  obtain ⟨m, hm⟩ := hgdvdN
  obtain ⟨v', hv'⟩ := hgdvdv
  have hgz : (0 : ℤ) < g := by exact_mod_cast hgpos
  have hmpos : 0 < m := by
    have : (0 : ℤ) < N := by exact_mod_cast hN
    rw [hm] at this; exact pos_of_mul_pos_right this hgz.le
  have hcop : Int.gcd m v' = 1 := by
    have h1 := Int.gcd_div_gcd_div_gcd (i := v) (j := (N : ℤ)) hgpos
    have e1 : v / (Int.gcd v N : ℤ) = v' := by
      rw [← hg, hv', Int.mul_ediv_cancel_left _ hgz.ne']
    have e2 : (N : ℤ) / (Int.gcd v N : ℤ) = m := by
      rw [← hg, hm, Int.mul_ediv_cancel_left _ hgz.ne']
    rw [e1, e2] at h1
    rw [Int.gcd_comm]; exact h1
  -- the solution set injects into `[0, g)` via `h ↦ h / m`
  have hcard : ((Ico (0 : ℤ) N).filter (fun h => (N : ℤ) ∣ h * v - c)).card ≤ (Ico (0 : ℤ) g).card := by
    apply Finset.card_le_card_of_injOn (fun h => h / m)
    · intro h hh
      have hh' := Finset.mem_filter.1 hh
      have hr := Finset.mem_Ico.1 hh'.1
      simp only [Finset.coe_Ico, Set.mem_Ico]
      constructor
      · exact Int.ediv_nonneg hr.1 hmpos.le
      · rw [Int.ediv_lt_iff_lt_mul hmpos]
        have : (N : ℤ) = g * m := hm
        linarith [mul_comm (g : ℤ) m]
    · intro h1 hh1 h2 hh2 heq
      have a1 := Finset.mem_filter.1 hh1
      have a2 := Finset.mem_filter.1 hh2
      have hdiff : (N : ℤ) ∣ (h1 - h2) * v := by
        have := dvd_sub a1.2 a2.2
        have e : h1 * v - c - (h2 * v - c) = (h1 - h2) * v := by ring
        rwa [e] at this
      have hmd : m ∣ h1 - h2 := by
        rw [hm, hv'] at hdiff
        have : (g : ℤ) * m ∣ (g : ℤ) * ((h1 - h2) * v') := by
          have e : (h1 - h2) * ((g : ℤ) * v') = (g : ℤ) * ((h1 - h2) * v') := by ring
          rwa [e] at hdiff
        have h3 : m ∣ (h1 - h2) * v' := (mul_dvd_mul_iff_left hgz.ne').1 this
        exact Int.dvd_of_dvd_mul_left_of_gcd_one h3 hcop
      have hmod : h1 % m = h2 % m := Int.ModEq.eq (Int.ModEq.symm ((Int.modEq_iff_dvd).2 hmd))
      have q1 := Int.mul_ediv_add_emod h1 m
      have q2 := Int.mul_ediv_add_emod h2 m
      simp only at heq
      rw [heq, hmod] at q1
      linarith
  simpa using hcard

/-- The multiplicity condition forces `q + hv ≡ 0` or `≡ -1 (mod n)`, `q = ⌊κv/n⌋`. -/
lemma cond_imp (N : ℕ) (hN : 0 < N) (κ h v : ℤ)
    (hv : ∃ m : ℤ, |(κ + N * h) * v - m * (N * N)| < N) :
    (N : ℤ) ∣ h * v - (-(κ * v / N)) ∨ (N : ℤ) ∣ h * v - (-(κ * v / N) - 1) := by
  obtain ⟨m, hm⟩ := hv
  have hNz : (0 : ℤ) < N := by exact_mod_cast hN
  set q := κ * v / N
  set r := κ * v % N
  have e1 : (N : ℤ) * q + r = κ * v := Int.mul_ediv_add_emod _ _
  have r0 : 0 ≤ r := Int.emod_nonneg _ hNz.ne'
  have r1 : r < N := Int.emod_lt_of_pos _ hNz
  set y := q + h * v - m * N
  have hexpr : (κ + N * h) * v - m * (N * N) = r + N * y := by
    simp only [y]; linear_combination (-1 : ℤ) * e1
  rw [hexpr, abs_lt] at hm
  have hy1 : y < 1 := by
    by_contra hc; push_neg at hc; nlinarith
  have hy2 : -1 ≤ y := by
    by_contra hc; push_neg at hc
    have : y ≤ -2 := by omega
    nlinarith
  rcases (show y = 0 ∨ y = -1 by omega) with h0 | h0
  · left; exact ⟨m, by simp only [y] at h0; linear_combination h0⟩
  · right; exact ⟨m, by simp only [y] at h0; linear_combination h0⟩

/-- For `v ≠ 0`: `#{h ∈ [0,n) : v ∈ multSet n (κ + nh)} ≤ 2 gcd(v, n)`. -/
lemma per_v (N : ℕ) (hN : 0 < N) (κ v : ℤ) :
    ((Ico (0 : ℤ) N).filter (fun h => v ∈ multSet N (κ + N * h))).card ≤ 2 * Int.gcd v N := by
  classical
  have hsub : (Ico (0 : ℤ) N).filter (fun h => v ∈ multSet N (κ + N * h)) ⊆
      (Ico (0 : ℤ) N).filter (fun h => (N : ℤ) ∣ h * v - (-(κ * v / N))) ∪
      (Ico (0 : ℤ) N).filter (fun h => (N : ℤ) ∣ h * v - (-(κ * v / N) - 1)) := by
    intro h hh
    have hh' := Finset.mem_filter.1 hh
    have hm := hh'.2
    unfold multSet at hm
    have hm' := (Finset.mem_filter.1 hm).2
    rcases cond_imp N hN κ h v hm' with h1 | h1
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hh'.1, h1⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hh'.1, h1⟩)
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ Int.gcd v N + Int.gcd v N := add_le_add (count_lin N hN _ _) (count_lin N hN _ _)
    _ = 2 * Int.gcd v N := by ring

/-- Nonzero-or-not multiples of `d ∣ N` in `(-N, N)`: at most `2(N/d)`. -/
lemma card_mult_Ioo (N d : ℕ) (hd : 0 < d) (hdN : d ∣ N) :
    ((Ioo (-(N : ℤ)) N).filter (fun v => (d : ℤ) ∣ v)).card ≤ 2 * (N / d) := by
  obtain ⟨k, hk⟩ := hdN
  have hdz : (0 : ℤ) < d := by exact_mod_cast hd
  have hNd : N / d = k := by rw [hk]; exact Nat.mul_div_cancel_left k hd
  rw [hNd]
  have h1 : ((Ioo (-(N : ℤ)) N).filter (fun v => (d : ℤ) ∣ v)).card ≤ (Ioo (-(k : ℤ)) k).card := by
    apply Finset.card_le_card_of_injOn (fun v : ℤ => v / (d : ℤ))
    · intro v hv
      have hv' := Finset.mem_filter.1 hv
      have hr := Finset.mem_Ioo.1 hv'.1
      obtain ⟨w, hw⟩ := hv'.2
      simp only [Finset.coe_Ioo, Set.mem_Ioo]
      rw [hw, Int.mul_ediv_cancel_left _ hdz.ne']
      have hN : (N : ℤ) = d * k := by rw [hk]; push_cast; ring
      rw [hw, hN] at hr
      constructor
      · by_contra hc; push_neg at hc; nlinarith
      · by_contra hc; push_neg at hc; nlinarith
    · intro v1 hv1 v2 hv2 heq
      obtain ⟨w1, hw1⟩ := (Finset.mem_filter.1 hv1).2
      obtain ⟨w2, hw2⟩ := (Finset.mem_filter.1 hv2).2
      simp only at heq
      rw [hw1, hw2, Int.mul_ediv_cancel_left _ hdz.ne', Int.mul_ediv_cancel_left _ hdz.ne'] at heq
      rw [hw1, hw2, heq]
  rw [Int.card_Ioo] at h1
  have : ((k : ℤ) - -(k : ℤ)).toNat ≤ 2 * k := by omega
  omega

/-- `∑_{v ∈ (-n,n)} gcd(v, n) ≤ 2 n τ(n)`. -/
lemma sum_gcd_le (N : ℕ) (hN : 0 < N) :
    ∑ v ∈ Ioo (-(N : ℤ)) N, Int.gcd v N ≤ 2 * N * N.divisors.card := by
  classical
  have hpt : ∀ v : ℤ, Int.gcd v N ≤ ∑ d ∈ N.divisors, if (d : ℤ) ∣ v then d else 0 := by
    intro v
    have hmem : Int.gcd v N ∈ N.divisors := by
      rw [Nat.mem_divisors]
      refine ⟨?_, hN.ne'⟩
      have : (Int.gcd v N : ℤ) ∣ (N : ℤ) := Int.gcd_dvd_right _ _
      exact_mod_cast this
    have hdv : ((Int.gcd v N : ℕ) : ℤ) ∣ v := Int.gcd_dvd_left _ _
    have := Finset.single_le_sum (s := N.divisors) (f := fun d : ℕ => if (d : ℤ) ∣ v then d else 0)
      (fun _ _ => Nat.zero_le _) hmem
    simpa [hdv] using this
  calc ∑ v ∈ Ioo (-(N : ℤ)) N, Int.gcd v N
      ≤ ∑ v ∈ Ioo (-(N : ℤ)) N, ∑ d ∈ N.divisors, (if (d : ℤ) ∣ v then d else 0) :=
        Finset.sum_le_sum (fun v _ => hpt v)
    _ = ∑ d ∈ N.divisors, ∑ v ∈ Ioo (-(N : ℤ)) N, (if (d : ℤ) ∣ v then d else 0) :=
        Finset.sum_comm
    _ = ∑ d ∈ N.divisors, d * ((Ioo (-(N : ℤ)) N).filter (fun v => (d : ℤ) ∣ v)).card := by
        apply Finset.sum_congr rfl; intro d _
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ d ∈ N.divisors, d * (2 * (N / d)) := by
        apply Finset.sum_le_sum; intro d hd
        have hd' := Nat.mem_divisors.1 hd
        exact Nat.mul_le_mul_left _ (card_mult_Ioo N d (Nat.pos_of_mem_divisors hd) hd'.1)
    _ = ∑ _d ∈ N.divisors, 2 * N := by
        apply Finset.sum_congr rfl; intro d hd
        have hd' := Nat.mem_divisors.1 hd
        rw [mul_left_comm, Nat.mul_div_cancel' hd'.1]
    _ = 2 * N * N.divisors.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- **`lem:appJ-mult`(b)**: `∑_{κ_hi ∈ [0,n)} N(κ + nκ_hi) ≤ n (1 + 4τ(n))`, i.e.
`E_{κ_hi} N(κ + nκ_hi) ≤ 1 + 4τ(n)`, for every `n ≥ 1` and every integer `κ`. -/
theorem appJ_mult_b (N : ℕ) (hN : 0 < N) (κ : ℤ) :
    ∑ h ∈ Ico (0 : ℤ) N, (multSet N (κ + N * h)).card ≤ N * (1 + 4 * N.divisors.card) := by
  classical
  have hswap : ∑ h ∈ Ico (0 : ℤ) N, (multSet N (κ + N * h)).card =
      ∑ v ∈ Ioo (-(N : ℤ)) N, ((Ico (0 : ℤ) N).filter (fun h => v ∈ multSet N (κ + N * h))).card := by
    have : ∀ h : ℤ, (multSet N (κ + N * h)).card =
        ∑ v ∈ Ioo (-(N : ℤ)) N, if v ∈ multSet N (κ + N * h) then 1 else 0 := by
      intro h
      rw [Finset.sum_boole]
      congr 1
      ext v
      simp only [Finset.mem_filter, iff_and_self]
      intro hv
      unfold multSet at hv
      exact (Finset.mem_filter.1 hv).1
    simp_rw [this]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro v _
    rw [Finset.sum_boole]; simp
  rw [hswap]
  have hpt : ∀ v ∈ Ioo (-(N : ℤ)) N,
      ((Ico (0 : ℤ) N).filter (fun h => v ∈ multSet N (κ + N * h))).card ≤
        (if v = 0 then N else 0) + 2 * Int.gcd v N := by
    intro v _
    by_cases hv : v = 0
    · rw [if_pos hv]
      calc _ ≤ (Ico (0 : ℤ) N).card := Finset.card_filter_le _ _
        _ = N := by simp
        _ ≤ _ := Nat.le_add_right _ _
    · rw [if_neg hv, zero_add]; exact per_v N hN κ v
  calc _ ≤ ∑ v ∈ Ioo (-(N : ℤ)) N, ((if v = 0 then N else 0) + 2 * Int.gcd v N) :=
        Finset.sum_le_sum hpt
    _ = N + 2 * ∑ v ∈ Ioo (-(N : ℤ)) N, Int.gcd v N := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq']
        have : (0 : ℤ) ∈ Ioo (-(N : ℤ)) N := by
          simp only [Finset.mem_Ioo]; constructor <;> omega
        rw [if_pos this]
    _ ≤ N + 2 * (2 * N * N.divisors.card) := by
        have := sum_gcd_le N hN; omega
    _ = N * (1 + 4 * N.divisors.card) := by ring

end H4P.SpecD5.WinAC
