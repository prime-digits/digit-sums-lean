import DigitSums.D5EveryGRH
import DigitSums.D5FewRunsExt

/-!
# D5 §13 (continued): every large `n`, by GRH (Theorem `thm:e2a-every`), package B11

Paper: `notes/round4-2026-11-25/papers-staging/D5-prime-plus-integer/prime_plus_integer_every_n.tex`,
Section `sec:e2a-grh`. Builds on `DigitSums.D5EveryGRH` (package B7), which reduced
`thm:e2a-every` to RS plus two unformalized steps, `OddCount` and `ErrorBudget`.

Proved here (Lean-checked, statement fidelity not yet refereed):
* `oddCount : D5EveryGRH.OddCount 2` — `N^{(0)}_odd(n) ≥ 2^L/(32√L)` outside the two families
  (last paragraph of the proof of `thm:e2a-every`), via the carry classes (`class_bound`).
* `theorem_e2a_every_of_budget` — `thm:e2a-every` from `ErrorBudget` and RS alone.
* The middle band of the ledger: `norm_Osum_le_pow` (odd-integer model, a Chernoff-type bound
  through the carry classes and a two-step recursion), `norm_Sodd_middle`, `fErr_middle`
  (with Proposition B through `D5TheoremG.norm_Sn_middle`).
* `errorBudget_of_peaks`, `theorem_e2a_every_of_peaks` — `ErrorBudget` (for some `L₀`), hence
  `thm:e2a-every`, from the two peak budgets `Peak0Small`, `PeakHalfSmall` (not formalized).
* Lemma `lem:e2a-coalesce`: `coalesce_a`, `coalesce_b`, `coalesce_c_bound`, `coalesce_c_decomp`.

Band edge: `η = 210 (ln L/L)^{1/2}` (`D5TheoremG.eta 210`), not the paper's `200 (ln L/L)^{1/2}`;
`ErrorBudget` and `thm:e2a-every` do not mention `η`, so no statement changes.
-/

namespace DigitSums.D5EveryGRH2

open Finset Real DigitSums

/-! ## Part 1: the odd-integer count `OddCount` -/

section OddCount

variable (n L : ℕ)

/-- The carry sequence `c_0, …, c_L` of the chain for `n` and `u`, as a list (the class key). -/
def ckey (u : ℕ) : List ℕ := (List.range (L + 1)).map (carry n u)

theorem ckey_eq_iff {u x : ℕ} : ckey n L u = ckey n L x ↔ ∀ j ≤ L, carry n u j = carry n x j := by
  unfold ckey
  rw [List.map_inj_left]
  simp only [List.mem_range]
  exact ⟨fun h j hj => h j (by omega), fun h j hj => h j (by omega)⟩

/-- The stuck positions `j < L` of `x`. -/
def St (x : ℕ) : Finset ℕ := (range L).filter (fun j => carry n x j ≠ bit n j)

/-- The stuck positions `1 ≤ j < L` of `x` (position `0` removed: odd `u` have bit `1` there). -/
def St' (x : ℕ) : Finset ℕ := (St n L x).erase 0

/-- The digit function of the class member with stuck bits `A`. -/
def fdig (x : ℕ) (A : Finset ℕ) (j : ℕ) : ℕ :=
  if j = 0 then 1 else if carry n x j = bit n j then bit x j else if j ∈ A then 1 else 0

theorem fdig_le (x : ℕ) (A : Finset ℕ) (j : ℕ) : fdig n x A j ≤ 1 := by
  unfold fdig; have := bit_le_one x j; split_ifs <;> omega

/-- The class member of `x` (odd) with stuck bits `A` at the positions `St' x`. -/
def phi (x : ℕ) (A : Finset ℕ) : ℕ := ∑ j ∈ range L, fdig n x A j * 2 ^ j

theorem phi_lt (x : ℕ) (A : Finset ℕ) : phi n L x A < 2 ^ L :=
  sum_digits_lt L _ (fdig_le n x A)

theorem bit_phi (x : ℕ) (A : Finset ℕ) {j : ℕ} (hj : j < L) : bit (phi n L x A) j = fdig n x A j :=
  bit_sum_digits L _ (fdig_le n x A) j hj


variable {n L}

/-- Class members of an odd `x` with `L ≥ 1`: `phi x A` has the carries of `x`. -/
theorem carry_phi {x : ℕ} (hx : x % 2 = 1) (A : Finset ℕ) :
    ∀ j ≤ L, carry n (phi n L x A) j = carry n x j := by
  apply carry_congr_of_free_bits
  intro j hj hfree
  rw [bit_phi n L x A hj]
  unfold fdig
  by_cases h0 : j = 0
  · subst h0; simp [bit_zero_eq, hx]
  · unfold IsFree at hfree; simp [h0, hfree]

theorem phi_odd {x : ℕ} (hL : 1 ≤ L) (A : Finset ℕ) : phi n L x A % 2 = 1 := by
  rw [← bit_zero_eq, bit_phi n L x A (by omega)]; simp [fdig]

/-- Every odd member of the class of `x` is some `phi x A`. -/
theorem eq_phi {x u : ℕ} (hu : u < 2 ^ L) (huo : u % 2 = 1)
    (hk : ∀ j ≤ L, carry n u j = carry n x j) :
    u = phi n L x ((St' n L x).filter (fun j => bit u j = 1)) := by
  conv_lhs => rw [← Nat.mod_eq_of_lt hu, mod_two_pow_eq_sum]
  unfold phi
  refine sum_congr rfl fun j hj => ?_
  rw [mem_range] at hj
  congr 1
  unfold fdig
  by_cases h0 : j = 0
  · subst h0; simp [bit_zero_eq, huo]
  · rw [if_neg h0]
    by_cases hfree : carry n x j = bit n j
    · rw [if_pos hfree]
      have hfu : IsFree n u j := by unfold IsFree; rw [hk j (by omega)]; exact hfree
      have hfx : IsFree n x j := hfree
      rw [bit_of_free hfu, bit_of_free hfx, hk (j + 1) (by omega)]
    · rw [if_neg hfree]
      have hjS : j ∈ St' n L x := by
        simp [St', St, h0, hfree, hj]
      have := bit_le_one u j
      by_cases hb : bit u j = 1
      · simp [hjS, hb]
      · simp [hb]; omega

/-- The stuck bits of `phi x A` are recorded by `A` (injectivity). -/
theorem filter_phi {x : ℕ} {A : Finset ℕ} (hA : A ⊆ St' n L x) :
    (St' n L x).filter (fun j => bit (phi n L x A) j = 1) = A := by
  ext j
  simp only [mem_filter]
  constructor
  · rintro ⟨hj, hb⟩
    have hj' := hj
    simp only [St', St, mem_erase, mem_filter, mem_range] at hj'
    rw [bit_phi n L x A hj'.2.1] at hb
    unfold fdig at hb
    rw [if_neg hj'.1, if_neg hj'.2.2] at hb
    by_contra h; rw [if_neg h] at hb; exact absurd hb (by norm_num)
  · intro hj
    have hj' := hA hj
    refine ⟨hj', ?_⟩
    simp only [St', St, mem_erase, mem_filter, mem_range] at hj'
    rw [bit_phi n L x A hj'.2.1]
    unfold fdig
    rw [if_neg hj'.1, if_neg hj'.2.2, if_pos hj]

theorem St_eq_erase_card (x : ℕ) :
    (St n L x).card = (St' n L x).card + (if 0 ∈ St n L x then 1 else 0) := by
  unfold St'
  split_ifs with h
  · rw [card_erase_of_mem h]; have := card_pos.2 ⟨0, h⟩; omega
  · rw [erase_eq_of_notMem h]; simp

/-- `D(phi x A) = [0 stuck] + 2|A| - |St' x|`, for `x ≤ n` odd and `A ⊆ St' x`. -/
theorem D_phi {x : ℕ} (hnL : n < 2 ^ L) (hx : x % 2 = 1) (hxn : x ≤ n) (hxL : x < 2 ^ L)
    {A : Finset ℕ} (hA : A ⊆ St' n L x) :
    phi n L x A ≤ n ∧ D5TheoremG.Dz n (phi n L x A) =
      (if 0 ∈ St n L x then 1 else 0) + 2 * (A.card : ℤ) - (St' n L x).card := by
  have hc := carry_phi (n := n) (L := L) hx A
  have hle : phi n L x A ≤ n := by
    rw [chain_a_le_iff (phi_lt n L x A) hnL, hc L le_rfl]
    exact (chain_a_le_iff hxL hnL).1 hxn
  refine ⟨hle, ?_⟩
  unfold D5TheoremG.Dz
  rw [chain_b (phi_lt n L x A) hnL hle]
  have hS : (range L).filter (fun j => carry n (phi n L x A) j ≠ bit n j) = St n L x := by
    unfold St; refine filter_congr fun j hj => ?_; rw [hc j (by simp at hj; omega)]
  rw [hS]
  have hsplit : ∀ T : Finset ℕ, T ⊆ St' n L x →
      ∑ j ∈ T, (2 * (bit (phi n L x A) j : ℤ) - 1) = 2 * ((A ∩ T).card : ℤ) - T.card := by
    intro T hT
    have : ∀ j ∈ T, (2 * (bit (phi n L x A) j : ℤ) - 1) = 2 * (if j ∈ A then 1 else 0) - 1 := by
      intro j hj
      have hj' := hT hj
      simp only [St', St, mem_erase, mem_filter, mem_range] at hj'
      rw [bit_phi n L x A hj'.2.1]
      unfold fdig; rw [if_neg hj'.1, if_neg hj'.2.2]; split_ifs <;> simp
    rw [sum_congr rfl this, sum_sub_distrib, ← mul_sum, sum_boole, sum_const, nsmul_eq_mul,
      mul_one]
    congr 2
    rw [filter_mem_eq_inter, inter_comm]
  by_cases h0 : 0 ∈ St n L x
  · have he : St n L x = insert 0 (St' n L x) := (insert_erase h0).symm
    rw [he, sum_insert (by simp [St']), hsplit _ le_rfl, inter_eq_left.2 hA]
    have hb : bit (phi n L x A) 0 = 1 := by
      have hL : 0 < L := by
        have := (mem_filter.1 h0).1; simpa using this
      rw [bit_phi n L x A hL]; simp [fdig]
    rw [hb, if_pos (mem_insert_self _ _)]; push_cast; ring
  · have he : St n L x = St' n L x := (erase_eq_of_notMem h0).symm
    rw [he, hsplit _ le_rfl, inter_eq_left.2 hA, if_neg (by rwa [← he])]; ring

/-- `2^k / √(2k+2) ≤ C(k, ⌊k/2⌋)` for every `k ≥ 0` (the central binomial bound of `central_lower`,
also at `k = 0`). -/
theorem binom_half_lower (k : ℕ) : (2 : ℝ) ^ k / Real.sqrt (2 * k + 2) ≤ (k.choose (k / 2) : ℝ) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [pow_zero, CharP.cast_eq_zero, mul_zero, zero_add, Nat.zero_div, Nat.choose_self,
      Nat.cast_one]
    rw [div_le_one (by positivity)]
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)
  · have h := central_lower hk
    have hc : k.choose ((k + 1) / 2) = k.choose (k / 2) := by
      rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
      · congr 1; omega
      · rw [← Nat.choose_symm (by omega : (k + 1) / 2 ≤ k)]; congr 1; omega
    rw [hc] at h
    have h2 : (0 : ℝ) < 2 ^ k := by positivity
    have hs : (0 : ℝ) < Real.sqrt (2 * k + 2) := Real.sqrt_pos.2 (by positivity)
    rw [div_le_iff₀ hs]
    rw [div_le_div_iff₀ hs h2] at h
    linarith

/-- The set `G` of `lem:parity`: odd `u ≤ n` with `s(u) - s(n-u)` even. -/
def Gset (n : ℕ) : Finset ℕ :=
  (range (n + 1)).filter (fun u => u % 2 = 1 ∧ Even ((s u : ℤ) - s (n - u)))

/-- The `u ∈ G` with `D(u) = 0`. -/
def Zset (n : ℕ) : Finset ℕ := (Gset n).filter (fun u => D5TheoremG.Dz n u = 0)

theorem St'_card_le (x : ℕ) : (St' n L x).card ≤ L - 1 := by
  have : St' n L x ⊆ (range L).erase 0 := by
    intro j hj; simp only [St', St, mem_erase, mem_filter] at hj ⊢; exact ⟨hj.1, hj.2.1⟩
  have h := card_le_card this
  rcases Nat.eq_zero_or_pos L with h0 | h0
  · subst h0; have : ((range 0).erase 0).card = 0 := by simp
    omega
  · rw [card_erase_of_mem (by simp; omega), card_range] at h; exact h

/-- **One carry class**: inside the class of `x ∈ G` (same carries `c_0, …, c_L`), the proportion
of `u` with `D(u) = 0` is at least `1/(2√L)` (proof of `thm:e2a-every`, last paragraph). -/
theorem class_bound {x : ℕ} (hnL : n < 2 ^ L) (hL : 1 ≤ L) (hxG : x ∈ Gset n) :
    (((Gset n).filter (fun u => ckey n L u = ckey n L x)).card : ℝ) ≤
      2 * Real.sqrt L * ((Zset n).filter (fun u => ckey n L u = ckey n L x)).card := by
  have hxG' := hxG
  simp only [Gset, mem_filter, mem_range] at hxG'
  obtain ⟨hxn, hxo, hxe⟩ := hxG'
  have hxn' : x ≤ n := by omega
  have hxL : x < 2 ^ L := by omega
  set k := (St' n L x).card with hk
  -- upper bound on the class
  have hsub1 : (Gset n).filter (fun u => ckey n L u = ckey n L x) ⊆
      (St' n L x).powerset.image (phi n L x) := by
    intro u hu
    simp only [Gset, mem_filter, mem_range] at hu
    rw [mem_image]
    refine ⟨(St' n L x).filter (fun j => bit u j = 1), mem_powerset.2 (filter_subset _ _), ?_⟩
    exact (eq_phi (by omega) hu.1.2.1 ((ckey_eq_iff n L).1 hu.2)).symm
  have hup : ((Gset n).filter (fun u => ckey n L u = ckey n L x)).card ≤ 2 ^ k := by
    calc _ ≤ _ := card_le_card hsub1
      _ ≤ (St' n L x).powerset.card := card_image_le
      _ = 2 ^ k := card_powerset _
  -- parity of the class
  have hpar : Even (St n L x).card := (even_D_iff hnL hxn').1 hxe
  have hcard := St_eq_erase_card (n := n) (L := L) x
  -- lower bound
  have hsub2 : ((St' n L x).powersetCard (k / 2)).image (phi n L x) ⊆
      (Zset n).filter (fun u => ckey n L u = ckey n L x) := by
    intro u hu
    rw [mem_image] at hu
    obtain ⟨A, hA, rfl⟩ := hu
    rw [mem_powersetCard] at hA
    obtain ⟨hle, hD⟩ := D_phi hnL hxo hxn' hxL hA.1
    have hD0 : D5TheoremG.Dz n (phi n L x A) = 0 := by
      rw [hD, hA.2]
      rw [← hk]
      split_ifs with h0
      · rw [if_pos h0] at hcard
        obtain ⟨m, hm⟩ := hpar
        have : k = 2 * (k / 2) + 1 := by omega
        rw [this]; push_cast; ring_nf; omega
      · rw [if_neg h0] at hcard
        obtain ⟨m, hm⟩ := hpar
        have : k = 2 * (k / 2) := by omega
        rw [this]; push_cast; ring_nf; omega
    simp only [Zset, Gset, mem_filter, mem_range]
    refine ⟨⟨⟨by omega, phi_odd hL A, ?_⟩, hD0⟩, (ckey_eq_iff n L).2 (carry_phi hxo A)⟩
    have : ((s (phi n L x A) : ℤ) - s (n - phi n L x A)) = 0 := hD0
    rw [this]; exact ⟨0, by simp⟩
  have hinj : Set.InjOn (phi n L x) ((St' n L x).powersetCard (k / 2) : Set (Finset ℕ)) := by
    intro A hA B hB hAB
    rw [mem_coe, mem_powersetCard] at hA hB
    rw [← filter_phi (n := n) (L := L) hA.1, ← filter_phi (n := n) (L := L) hB.1, hAB]
  have hlow : k.choose (k / 2) ≤ ((Zset n).filter (fun u => ckey n L u = ckey n L x)).card := by
    have := card_le_card hsub2
    rwa [card_image_of_injOn hinj, card_powersetCard] at this
  -- the real inequality
  have hkL : k ≤ L - 1 := St'_card_le x
  have hb := binom_half_lower k
  have hs : Real.sqrt (2 * k + 2) ≤ 2 * Real.sqrt L := by
    rw [show 2 * Real.sqrt L = Real.sqrt (4 * L) by
      rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)]]
    apply Real.sqrt_le_sqrt
    have : (k : ℝ) + 1 ≤ L := by
      have : k + 1 ≤ L := by omega
      exact_mod_cast this
    linarith
  have hsp : (0 : ℝ) < Real.sqrt (2 * k + 2) := Real.sqrt_pos.2 (by positivity)
  rw [div_le_iff₀ hsp] at hb
  have hupR : (((Gset n).filter (fun u => ckey n L u = ckey n L x)).card : ℝ) ≤ 2 ^ k := by
    exact_mod_cast hup
  have hlowR : (k.choose (k / 2) : ℝ) ≤ ((Zset n).filter (fun u => ckey n L u = ckey n L x)).card := by
    exact_mod_cast hlow
  have hC0 : (0 : ℝ) ≤ k.choose (k / 2) := Nat.cast_nonneg _
  calc _ ≤ (2 : ℝ) ^ k := hupR
    _ ≤ k.choose (k / 2) * Real.sqrt (2 * k + 2) := hb
    _ ≤ k.choose (k / 2) * (2 * Real.sqrt L) := mul_le_mul_of_nonneg_left hs hC0
    _ ≤ _ := by nlinarith [Real.sqrt_nonneg (L : ℝ)]

/-- Summing `class_bound` over the carry classes: `#G ≤ 2√L · #{u ∈ G : D(u) = 0}`. -/
theorem card_G_le (hnL : n < 2 ^ L) (hL : 1 ≤ L) :
    ((Gset n).card : ℝ) ≤ 2 * Real.sqrt L * (Zset n).card := by
  classical
  have hG := card_eq_sum_card_fiberwise (f := ckey n L) (s := Gset n)
    (t := (Gset n).image (ckey n L)) (fun u hu => mem_image_of_mem _ hu)
  have hZ := card_eq_sum_card_fiberwise (f := ckey n L) (s := Zset n)
    (t := (Gset n).image (ckey n L)) (fun u hu => mem_image_of_mem _ (mem_filter.1 hu).1)
  rw [hG, hZ]
  push_cast
  rw [mul_sum]
  apply sum_le_sum
  intro b hb
  obtain ⟨x, hx, rfl⟩ := mem_image.1 hb
  exact class_bound hnL hL hx

end OddCount

/-- `D(n) = s(n) > 0` for `n ≥ 1`. -/
theorem Dz_self_pos {n : ℕ} (hn : 1 ≤ n) : 0 < D5TheoremG.Dz n n := by
  unfold D5TheoremG.Dz
  rw [Nat.sub_self, s_zero, s_eq_sum_bit (Nat.lt_size_self n)]
  have hmem : n.size - 1 ∈ range n.size := by
    have : 0 < n.size := Nat.size_pos.2 (by omega)
    simp; omega
  have := single_le_sum (f := fun j => bit n j) (fun j _ => Nat.zero_le _) hmem
  rw [bit_size_sub_one hn] at this
  have h1 : (1 : ℤ) ≤ ((∑ j ∈ range n.size, bit n j : ℕ) : ℤ) := by exact_mod_cast this
  simp only [Nat.cast_zero, sub_zero]; omega

/-- **The odd-integer count** (D5 §13, proof of Theorem `thm:e2a-every`, last paragraph): for `n`
with `L = L(n) ≥ 2` binary digits, neither `2^k - 1` with `k` odd nor a power of `4`,
`N^{(0)}_odd(n) ≥ 2^L/(32√L)`. From Lemma `lem:parity` (`lemma_parity_III`: at least `2^{L-4}`
odd `u ≤ n` with `D(u)` even), the carry classes of Lemma `lem:chain` (on a class the stuck bits
are free and `D` is a sum of `±1` over them, `u = n` excluded since `D(n) = s(n) > 0`) and the
central binomial bound `2^{-k} C(k, ⌊k/2⌋) ≥ (2k+2)^{-1/2} ≥ 1/(2√L)`. This is
`D5EveryGRH.OddCount 2`. -/
theorem oddCount : D5EveryGRH.OddCount 2 := by
  intro n hn hmer hpow
  set L := n.size with hLdef
  have hn2 : 2 ≤ n := by
    by_contra h
    have : n ≤ 1 := by omega
    have : n.size ≤ 1 := by
      interval_cases n <;> simp
    omega
  have hnL : n < 2 ^ L := Nat.lt_size_self n
  have hpar := lemma_parity_III hn2 hmer hpow
  change 2 ^ L ≤ 16 * (Gset n).card at hpar
  have hcl := card_G_le (n := n) (L := L) hnL (by omega)
  have hZN : Zset n ⊆ (range n).filter (fun u => u % 2 = 1 ∧ D5TheoremG.Dz n u = 0) := by
    intro u hu
    simp only [Zset, Gset, mem_filter, mem_range] at hu ⊢
    refine ⟨?_, hu.1.2.1, hu.2⟩
    rcases Nat.lt_or_ge u n with h | h
    · exact h
    · have : u = n := by omega
      subst this
      have := Dz_self_pos (n := u) (by omega)
      rw [hu.2] at this; exact absurd this (lt_irrefl 0)
  have hZc : ((Zset n).card : ℝ) ≤ D5EveryGRH.Nodd n := by
    unfold D5EveryGRH.Nodd; exact_mod_cast card_le_card hZN
  have hparR : (2 : ℝ) ^ L ≤ 16 * (Gset n).card := by exact_mod_cast hpar
  have hsL : 0 < Real.sqrt L := Real.sqrt_pos.2 (by exact_mod_cast (by omega : 0 < L))
  rw [div_le_iff₀ (by positivity)]
  nlinarith


/-! ## Part 2: the odd-integer model on the middle band -/

section OddMiddle

variable {n L : ℕ}

/-- Odd `u ≤ n`. -/
def Oset (n : ℕ) : Finset ℕ := (range (n + 1)).filter (fun u => u % 2 = 1)

/-- The number of stuck positions `1 ≤ j < L` of `u`. -/
def kst (n L u : ℕ) : ℕ := (St' n L u).card

theorem St_congr {u x : ℕ} (hk : ∀ j ≤ L, carry n u j = carry n x j) : St n L u = St n L x := by
  unfold St; refine filter_congr fun j hj => ?_; rw [hk j (by simp at hj; omega)]

theorem kst_congr {u x : ℕ} (hk : ∀ j ≤ L, carry n u j = carry n x j) : kst n L u = kst n L x := by
  unfold kst St'; rw [St_congr hk]

/-- One carry class of odd `u ≤ n` is exactly `{phi x A : A ⊆ St' x}`. -/
theorem Oclass_eq {x : ℕ} (hnL : n < 2 ^ L) (hL : 1 ≤ L) (hx : x ∈ Oset n) :
    (Oset n).filter (fun u => ckey n L u = ckey n L x) = (St' n L x).powerset.image (phi n L x) := by
  simp only [Oset, mem_filter, mem_range] at hx
  ext u
  simp only [Oset, mem_filter, mem_range, mem_image, mem_powerset]
  constructor
  · rintro ⟨⟨hu, huo⟩, hk⟩
    exact ⟨_, filter_subset _ _, (eq_phi (by omega) huo ((ckey_eq_iff n L).1 hk)).symm⟩
  · rintro ⟨A, hA, rfl⟩
    obtain ⟨hle, -⟩ := D_phi hnL hx.2 (by omega) (by omega) hA
    exact ⟨⟨by omega, phi_odd hL A⟩, (ckey_eq_iff n L).2 (carry_phi hx.2 A)⟩

/-- **The sum over one carry class** (the computation behind the proofs of (A2) and of
Theorem `thm:e2a-asymp`, "group the odd `u ≤ n` by their carry sequences"):
`|Σ_{u in the class} e(α D(u))| = Σ_{u in the class} |cos 2πα|^{k(u)}`, `k` = number of stuck
positions `≥ 1` (here as `≤`). -/
theorem Oclass_sum {x : ℕ} (hnL : n < 2 ^ L) (hL : 1 ≤ L) (hx : x ∈ Oset n) (α : ℝ) :
    ‖∑ u ∈ (Oset n).filter (fun u => ckey n L u = ckey n L x),
        ee (α * (D5TheoremG.Dz n u : ℝ))‖ ≤
      ∑ u ∈ (Oset n).filter (fun u => ckey n L u = ckey n L x),
        |Real.cos (2 * π * α)| ^ kst n L u := by
  have hx' := hx
  simp only [Oset, mem_filter, mem_range] at hx'
  rw [Oclass_eq hnL hL hx]
  have hinj : Set.InjOn (phi n L x) ((St' n L x).powerset : Set (Finset ℕ)) := by
    intro A hA B hB hAB
    rw [mem_coe, mem_powerset] at hA hB
    rw [← filter_phi (n := n) (L := L) hA, ← filter_phi (n := n) (L := L) hB, hAB]
  rw [sum_image hinj, sum_image hinj]
  set ε : ℤ := if 0 ∈ St n L x then 1 else 0
  have hterm : ∀ A ∈ (St' n L x).powerset, ee (α * (D5TheoremG.Dz n (phi n L x A) : ℝ)) =
      ee (α * ε) * ((∏ j ∈ A, ee α) * ∏ j ∈ St' n L x \ A, ee (-α)) := by
    intro A hA
    rw [mem_powerset] at hA
    rw [(D_phi hnL hx'.2 (by omega) (by omega) hA).2, prod_const, prod_const, ← ee_mul_nat,
      ← ee_mul_nat, ← ee_add, ← ee_add, card_sdiff_of_subset hA]
    congr 1
    have := card_le_card hA
    simp only [ε]
    push_cast [Nat.cast_sub this]
    ring
  rw [sum_congr rfl hterm, ← mul_sum, ← prod_add, norm_mul, norm_ee, one_mul, norm_prod]
  have hk : ∀ A ∈ (St' n L x).powerset, kst n L (phi n L x A) = kst n L x :=
    fun A _ => kst_congr (carry_phi hx'.2 A)
  rw [sum_congr rfl fun A hA => by rw [hk A hA], sum_const, card_powerset, nsmul_eq_mul]
  rw [prod_congr rfl fun j _ => norm_ee_add_ee α (-α), prod_const]
  unfold kst
  push_cast
  rw [mul_pow, show Real.pi * (-α - α) = -(2 * π * α) by ring, Real.cos_neg]

/-- Summing `Oclass_sum` over the classes. -/
theorem norm_Osum_le (hnL : n < 2 ^ L) (hL : 1 ≤ L) (α : ℝ) :
    ‖∑ u ∈ Oset n, ee (α * (D5TheoremG.Dz n u : ℝ))‖ ≤
      ∑ u ∈ Oset n, |Real.cos (2 * π * α)| ^ kst n L u := by
  classical
  rw [← sum_fiberwise_of_maps_to (g := ckey n L) (t := (Oset n).image (ckey n L))
      (fun u hu => mem_image_of_mem _ hu),
    ← sum_fiberwise_of_maps_to (g := ckey n L) (t := (Oset n).image (ckey n L))
      (fun u hu => mem_image_of_mem _ hu)]
  refine (norm_sum_le _ _).trans (sum_le_sum fun b hb => ?_)
  obtain ⟨x, hx, rfl⟩ := mem_image.1 hb
  exact Oclass_sum hnL hL hx α

/-! ### A Chernoff-type bound for the stuck positions, by a two-step recursion -/

/-- Stuck positions `1 ≤ i < j`. -/
def kj (n j u : ℕ) : ℕ := ((Ico 1 j).filter (fun i => carry n u i ≠ bit n i)).card

theorem carry_shift {j u b : ℕ} (hu : u < 2 ^ j) : ∀ i ≤ j, carry n (u + 2 ^ j * b) i = carry n u i :=
  carry_congr_of_free_bits (fun i hi _ => bit_add_mul_lt hi)

theorem bit_shift {j u b : ℕ} (hu : u < 2 ^ j) (hb : b ≤ 1) : bit (u + 2 ^ j * b) j = b := by
  rw [bit_add_mul_ge hu le_rfl, Nat.sub_self]; simp [bit]; omega

theorem kj_shift {j u b : ℕ} (hu : u < 2 ^ j) : kj n j (u + 2 ^ j * b) = kj n j u := by
  unfold kj; congr 1
  refine filter_congr fun i hi => ?_
  rw [carry_shift hu i (by simp at hi; omega)]

theorem kj_succ {j : ℕ} (hj : 1 ≤ j) (v : ℕ) :
    kj n (j + 1) v = kj n j v + (if carry n v j ≠ bit n j then 1 else 0) := by
  unfold kj
  rw [show Ico 1 (j + 1) = insert j (Ico 1 j) by ext i; simp; omega, filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem (by simp)]
  · simp

theorem odd_shift {j u b : ℕ} (hj : 1 ≤ j) : (u + 2 ^ j * b) % 2 = u % 2 := by
  have : 2 ^ j = 2 * 2 ^ (j - 1) := by rw [← pow_succ']; congr 1; omega
  rw [this, mul_assoc]; omega

variable (n) in
/-- `A_j`: odd `u < 2^j` with position `j` free, weighted `c^{k_j(u)}`. -/
noncomputable def Aj (c : ℝ) (j : ℕ) : ℝ :=
  ∑ u ∈ range (2 ^ j), if u % 2 = 1 ∧ carry n u j = bit n j then c ^ kj n j u else 0

variable (n) in
/-- `B_j`: odd `u < 2^j` with position `j` stuck, weighted `c^{k_j(u)}`. -/
noncomputable def Bj (c : ℝ) (j : ℕ) : ℝ :=
  ∑ u ∈ range (2 ^ j), if u % 2 = 1 ∧ carry n u j ≠ bit n j then c ^ kj n j u else 0

variable (n) in
/-- `T_j = A_j + B_j`. -/
noncomputable def Tj (c : ℝ) (j : ℕ) : ℝ :=
  ∑ u ∈ range (2 ^ j), if u % 2 = 1 then c ^ kj n j u else 0

theorem Tj_eq (c : ℝ) (j : ℕ) : Tj n c j = Aj n c j + Bj n c j := by
  unfold Tj Aj Bj; rw [← sum_add_distrib]
  refine sum_congr rfl fun u _ => ?_
  by_cases h1 : u % 2 = 1 <;> by_cases h2 : carry n u j = bit n j <;> simp [h1, h2]

theorem Aj_nonneg {c : ℝ} (hc : 0 ≤ c) (j : ℕ) : 0 ≤ Aj n c j :=
  sum_nonneg fun u _ => by split_ifs <;> positivity

theorem Bj_nonneg {c : ℝ} (hc : 0 ≤ c) (j : ℕ) : 0 ≤ Bj n c j :=
  sum_nonneg fun u _ => by split_ifs <;> positivity

theorem sum_range_two_pow_succ (f : ℕ → ℝ) (j : ℕ) :
    ∑ u ∈ range (2 ^ (j + 1)), f u = ∑ u ∈ range (2 ^ j), (f u + f (u + 2 ^ j * 1)) := by
  rw [pow_succ, mul_two, sum_range_add, sum_add_distrib]
  congr 1; refine sum_congr rfl fun u _ => by rw [mul_one, add_comm]

theorem carry_succ_shift {j u b : ℕ} (hu : u < 2 ^ j) (hb : b ≤ 1) :
    carry n (u + 2 ^ j * b) (j + 1) = if carry n u j = bit n j then b else carry n u j := by
  simp only [carry]; rw [carry_shift hu j le_rfl, bit_shift hu hb]

/-- (F1): `T_{j+1} = 2 A_j + 2c B_j`. -/
theorem Tj_succ {c : ℝ} {j : ℕ} (hj : 1 ≤ j) : Tj n c (j + 1) = 2 * Aj n c j + 2 * c * Bj n c j := by
  unfold Tj Aj Bj
  rw [sum_range_two_pow_succ, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun u hu => ?_
  rw [mem_range] at hu
  have hu0 : u = u + 2 ^ j * 0 := by simp
  rw [odd_shift hj, kj_succ hj, kj_succ hj, kj_shift hu]
  conv_lhs => rw [hu0, kj_shift hu, carry_shift hu j le_rfl, ← hu0]
  rw [carry_shift hu j le_rfl]
  by_cases h1 : u % 2 = 1 <;> by_cases h2 : carry n u j = bit n j <;> simp [h1, h2] <;> ring

/-- (F2): `B_{j+1} ≥ A_j` (from a free position, exactly one value of the next bit makes the
next position stuck). -/
theorem Aj_le_Bj_succ {c : ℝ} (hc : 0 ≤ c) {j : ℕ} (hj : 1 ≤ j) : Aj n c j ≤ Bj n c (j + 1) := by
  unfold Aj Bj
  rw [sum_range_two_pow_succ]
  refine sum_le_sum fun u hu => ?_
  rw [mem_range] at hu
  have hu0 : u = u + 2 ^ j * 0 := by simp
  rw [odd_shift hj, kj_succ hj, kj_succ hj, kj_shift hu, carry_succ_shift hu le_rfl,
    carry_shift hu j le_rfl]
  conv_rhs => rw [hu0, carry_succ_shift hu (by norm_num), kj_shift hu, carry_shift hu j le_rfl,
    ← hu0]
  by_cases h1 : u % 2 = 1
  · by_cases h2 : carry n u j = bit n j
    · simp only [h1, h2, true_and, ne_eq, not_true_eq_false, if_false, if_true, add_zero]
      have hb := bit_le_one n (j + 1)
      rcases (by omega : bit n (j + 1) = 0 ∨ bit n (j + 1) = 1) with hb0 | hb1
      · rw [hb0]; simp
      · rw [hb1]; simp
    · simp only [h1, h2, true_and, if_false]
      split_ifs <;> positivity
  · simp [h1]

theorem Tj_one (c : ℝ) : Tj n c 1 = 1 := by
  unfold Tj kj; simp only [zero_add, pow_one, Ico_self, filter_empty, card_empty, pow_zero]
  rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_one]
  norm_num
  decide

/-- **Chernoff-type bound**: for `0 ≤ c ≤ 1` and `j ≥ 1`,
`Σ_{u < 2^j odd} c^{k_j(u)} ≤ 2^{j-1} ((1+c)/2)^{⌊(j-1)/2⌋}`. -/
theorem Tj_le {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    ∀ m : ℕ, Tj n c (m + 1) ≤ 2 ^ m * ((1 + c) / 2) ^ (m / 2) := by
  have step2 : ∀ j, 1 ≤ j → Tj n c (j + 2) ≤ 2 * (1 + c) * Tj n c j := by
    intro j hj
    have e1 := Tj_succ (n := n) (c := c) hj
    have e2 := Tj_succ (n := n) (c := c) (j := j + 1) (by omega)
    have f2 := Aj_le_Bj_succ (n := n) hc0 hj
    have t1 := Tj_eq (n := n) c (j + 1)
    have t0 := Tj_eq (n := n) c j
    have a0 := Aj_nonneg (n := n) hc0 j
    have b0 := Bj_nonneg (n := n) hc0 j
    have b1 := Bj_nonneg (n := n) hc0 (j + 1)
    rw [show j + 1 + 1 = j + 2 by ring] at e2
    rw [e2, t0]
    nlinarith
  have step1 : ∀ j, 1 ≤ j → Tj n c (j + 1) ≤ 2 * Tj n c j := by
    intro j hj
    rw [Tj_succ hj, Tj_eq]
    have := Bj_nonneg (n := n) hc0 j
    nlinarith
  have hρ : 0 ≤ (1 + c) / 2 := by linarith
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases m with _ | _ | m
    · simp [Tj_one]
    · have := step1 1 le_rfl
      rw [Tj_one] at this; simpa using this
    · have h := step2 (m + 1) (by omega)
      have ih' := ih m (by omega)
      rw [show m + 1 + 1 + 1 = m + 1 + 2 by ring, show (m + 1 + 1) / 2 = m / 2 + 1 by omega,
        pow_succ, pow_succ]
      have hpos : 0 ≤ 2 * (1 + c) := by linarith
      calc Tj n c (m + 1 + 2) ≤ 2 * (1 + c) * Tj n c (m + 1) := h
        _ ≤ 2 * (1 + c) * (2 ^ m * ((1 + c) / 2) ^ (m / 2)) := mul_le_mul_of_nonneg_left ih' hpos
        _ = _ := by ring

theorem kst_eq_kj (u : ℕ) : kst n L u = kj n L u := by
  unfold kst kj St' St
  congr 1
  ext i; simp only [mem_erase, mem_filter, mem_range, mem_Ico]; omega

/-- **The odd-integer model, pointwise**: for `n` with `L ≥ 2` binary digits,
`|Σ_{u ≤ n odd} e(α D(u))| ≤ 2^{L-1} ((1 + |cos 2πα|)/2)^{⌊(L-1)/2⌋}`. (The paper's form, in the
proof of `thm:e2a-asymp`, is `2^{L-1}(1 - 0.13‖2α‖²)^{⌊(L-1)/4⌋}`; see `odd_middle`.) -/
theorem norm_Osum_le_pow (hL : 1 ≤ n.size) (α : ℝ) :
    ‖∑ u ∈ Oset n, ee (α * (D5TheoremG.Dz n u : ℝ))‖ ≤
      2 ^ (n.size - 1) * ((1 + |Real.cos (2 * π * α)|) / 2) ^ ((n.size - 1) / 2) := by
  set L := n.size
  have hnL : n < 2 ^ L := Nat.lt_size_self n
  set c := |Real.cos (2 * π * α)|
  have hc0 : 0 ≤ c := abs_nonneg _
  have hc1 : c ≤ 1 := abs_le.2 ⟨by linarith [Real.neg_one_le_cos (2 * π * α)], Real.cos_le_one _⟩
  refine (norm_Osum_le hnL hL α).trans ?_
  have hT := Tj_le (n := n) hc0 hc1 (L - 1)
  rw [show L - 1 + 1 = L by omega] at hT
  refine le_trans ?_ hT
  unfold Tj
  rw [← sum_filter]
  have hsub : Oset n ⊆ (range (2 ^ L)).filter (fun u => u % 2 = 1) := by
    intro u hu; simp only [Oset, mem_filter, mem_range] at hu ⊢; exact ⟨by omega, hu.2⟩
  refine le_trans (le_of_eq (sum_congr rfl fun u _ => by rw [kst_eq_kj])) ?_
  exact sum_le_sum_of_subset_of_nonneg hsub fun u _ _ => by positivity

/-- For `η ≤ t ≤ 1/4` and `2πη ≤ 1`: `0 ≤ cos 2πt ≤ 1 - π²η²`. -/
theorem cos_quarter_bound {η t : ℝ} (hη : 0 ≤ η) (hη1 : 2 * π * η ≤ 1) (h1 : η ≤ t) (h2 : t ≤ 1 / 4) :
    0 ≤ Real.cos (2 * π * t) ∧ Real.cos (2 * π * t) ≤ 1 - π ^ 2 * η ^ 2 := by
  have hpi := Real.pi_pos
  have hx0 : 0 ≤ 2 * π * t := by nlinarith
  have hx1 : 2 * π * t ≤ π / 2 := by nlinarith
  refine ⟨Real.cos_nonneg_of_mem_Icc ⟨by linarith, hx1⟩, ?_⟩
  by_cases hx : 2 * π * t ≤ 1
  · have h := cos_le_one_sub_quarter (x := 2 * π * t) (by rw [abs_of_nonneg hx0]; exact hx)
    have : (2 * π * η) ^ 2 ≤ (2 * π * t) ^ 2 := by
      apply pow_le_pow_left₀ (by positivity); nlinarith
    nlinarith
  · have hc1 : Real.cos (2 * π * t) ≤ Real.cos 1 :=
      Real.cos_le_cos_of_nonneg_of_le_pi (by norm_num) (by linarith [Real.pi_gt_three]) (by linarith)
    have hq := cos_le_one_sub_quarter (x := 1) (by norm_num)
    have h4 : (2 * π * η) ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (by positivity) hη1 2
    have : π ^ 2 * η ^ 2 ≤ 1 / 4 := by nlinarith
    nlinarith

/-- On the middle band `η ≤ |α| ≤ 1/2 - η` (with `2πη ≤ 1`): `|cos 2πα| ≤ 1 - π²η²`. -/
theorem abs_cos_middle {η α : ℝ} (hη : 0 ≤ η) (hη1 : 2 * π * η ≤ 1) (h1 : η ≤ |α|)
    (h2 : |α| ≤ 1 / 2 - η) : |Real.cos (2 * π * α)| ≤ 1 - π ^ 2 * η ^ 2 := by
  have he : Real.cos (2 * π * α) = Real.cos (2 * π * |α|) := by
    rw [← Real.cos_abs (2 * π * α), abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
  rw [he]
  by_cases ht : |α| ≤ 1 / 4
  · obtain ⟨h0, hle⟩ := cos_quarter_bound hη hη1 h1 ht
    rw [abs_of_nonneg h0]; exact hle
  · have hpi : Real.cos (2 * π * |α|) = -Real.cos (2 * π * (1 / 2 - |α|)) := by
      rw [show 2 * π * |α| = π - 2 * π * (1 / 2 - |α|) by ring, Real.cos_pi_sub]
    obtain ⟨h0, hle⟩ := cos_quarter_bound hη hη1 (t := 1 / 2 - |α|) (by linarith) (by linarith)
    rw [hpi, abs_neg, abs_of_nonneg h0]; exact hle

/-- **The odd-integer model on the middle band** (D5 §13, proof of `thm:e2a-every`, item 3, the
bound `e_mid,odd`; here with the band edge `η` arbitrary, `2πη ≤ 1`): for `n` with `L ≥ 2`
binary digits and `η ≤ |α| ≤ 1/2 - η`,
`‖S_{n,odd}(α)‖ ≤ 2^L (1 - π²η²/2)^{⌊(L-1)/2⌋} + 2`. -/
theorem norm_Sodd_middle {n : ℕ} (hL : 1 ≤ n.size) {η α : ℝ} (hη : 0 ≤ η) (hη1 : 2 * π * η ≤ 1)
    (h1 : η ≤ |α|) (h2 : |α| ≤ 1 / 2 - η) :
    ‖D5EveryGRH.Sodd n α‖ ≤ 2 ^ n.size * (1 - π ^ 2 * η ^ 2 / 2) ^ ((n.size - 1) / 2) + 2 := by
  have hO := norm_Osum_le_pow hL α
  have hc := abs_cos_middle hη hη1 h1 h2
  have hρ0 : 0 ≤ (1 + |Real.cos (2 * π * α)|) / 2 := by positivity
  have hρ : (1 + |Real.cos (2 * π * α)|) / 2 ≤ 1 - π ^ 2 * η ^ 2 / 2 := by linarith
  have hpow := pow_le_pow_left₀ hρ0 hρ ((n.size - 1) / 2)
  -- from `u ≤ n` to `u < n`
  set A := (range n).filter (fun u => u % 2 = 1)
  have hAO : A ⊆ Oset n := by
    intro u hu; simp only [A, Oset, mem_filter, mem_range] at hu ⊢; exact ⟨by omega, hu.2⟩
  have hdiff : (Oset n \ A).card ≤ 1 := by
    apply card_le_one.2
    intro a ha b hb
    simp only [A, Oset, mem_sdiff, mem_filter, mem_range, not_and] at ha hb
    have := ha.2; have := hb.2
    have h1 : ¬ a < n := fun h => ha.2 h ha.1.2
    have h2 : ¬ b < n := fun h => hb.2 h hb.1.2
    omega
  have hsplit := sum_sdiff hAO (f := fun u => ee (α * (D5TheoremG.Dz n u : ℝ)))
  have hA : ‖∑ u ∈ A, ee (α * (D5TheoremG.Dz n u : ℝ))‖ ≤
      ‖∑ u ∈ Oset n, ee (α * (D5TheoremG.Dz n u : ℝ))‖ + 1 := by
    have he : ∑ u ∈ A, ee (α * (D5TheoremG.Dz n u : ℝ)) =
        ∑ u ∈ Oset n, ee (α * (D5TheoremG.Dz n u : ℝ)) -
          ∑ u ∈ Oset n \ A, ee (α * (D5TheoremG.Dz n u : ℝ)) := by rw [← hsplit]; ring
    have hn := norm_sum_le (Oset n \ A) (fun u => ee (α * (D5TheoremG.Dz n u : ℝ)))
    simp only [norm_ee, sum_const, nsmul_eq_mul, mul_one] at hn
    have : ((Oset n \ A).card : ℝ) ≤ 1 := by exact_mod_cast hdiff
    rw [he]
    refine (norm_sub_le _ _).trans ?_
    linarith
  have hSodd : D5EveryGRH.Sodd n α = 2 * ∑ u ∈ A, ee (α * (D5TheoremG.Dz n u : ℝ)) := by
    unfold D5EveryGRH.Sodd D5TheoremG.Dz; push_cast; rfl
  rw [hSodd, norm_mul, Complex.norm_ofNat]
  have h2L : (2 : ℝ) ^ n.size = 2 * 2 ^ (n.size - 1) := by rw [← pow_succ']; congr 1; omega
  rw [h2L]
  have hp0 : (0 : ℝ) ≤ 2 ^ (n.size - 1) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hpow hp0]

end OddMiddle

/-! ## Part 3: the middle band, and the error budget from the two peaks -/

section Budget

open D5TheoremG

/-- The integrand of the error budget: `Re S_n(α) - Re S_{n,odd}(α)`. -/
noncomputable def fErr (n : ℕ) (α : ℝ) : ℝ := (Sn n α).re - (D5EveryGRH.Sodd n α).re

theorem continuous_fErr (n : ℕ) : Continuous (fErr n) := by
  unfold fErr D5EveryGRH.Sodd
  refine (Complex.continuous_re.comp (continuous_Sn n)).sub
    (Complex.continuous_re.comp (continuous_const.mul (continuous_finsetSum _ fun u _ =>
      continuous_ee_mul _)))

theorem KB_le : KB ≤ 9000 := by
  unfold KB
  have : Real.sqrt 3 ≤ 2 := by
    rw [show (2 : ℝ) = Real.sqrt 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  apply max_le <;> nlinarith

/-- The deterministic "large `L`" facts used on the middle band. -/
theorem middle_large {L : ℕ} (h7 : 10 ^ 7 ≤ L) (hlog : Real.log L / L < 1e-7)
    (hpow : (L : ℝ) ^ 3 / 2 ^ L < 1 / 8) :
    2 * π * eta 210 L ≤ 1 ∧
    (1 - π ^ 2 * eta 210 L ^ 2 / 2) ^ ((L - 1) / 2) ≤ 1 / (L : ℝ) ^ 2 ∧
    4 * (L : ℝ) ^ 2 ≤ 2 ^ L := by
  have hLr : (10 : ℝ) ^ 7 ≤ L := by exact_mod_cast h7
  have hLpos : (0 : ℝ) < L := by linarith
  have hpi3 := Real.pi_gt_three
  have hpi4 := Real.pi_lt_four
  have hlog0 : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
  have hη0 := eta_nonneg L
  have hηsq := eta_sq L
  have hq : Real.log L / L ≥ 0 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · -- `(2πη)² ≤ 1`
    have : (2 * π * eta 210 L) ^ 2 ≤ 1 := by
      rw [mul_pow, hηsq]
      have h64 : (2 * π) ^ 2 ≤ 64 := by nlinarith
      calc (2 * π) ^ 2 * (210 ^ 2 * (Real.log L / L)) ≤ 64 * (210 ^ 2 * 1e-7) :=
            mul_le_mul h64 (by nlinarith) (by positivity) (by norm_num)
        _ ≤ 1 := by norm_num
    nlinarith [sq_nonneg (2 * π * eta 210 L - 1)]
  · set y := π ^ 2 * eta 210 L ^ 2 / 2
    have hy0 : 0 ≤ y := by positivity
    have hy1 : y ≤ 1 := by
      have : (2 * π * eta 210 L) ^ 2 ≤ 1 := by
        rw [mul_pow, hηsq]
        have h64 : (2 * π) ^ 2 ≤ 64 := by nlinarith
        calc (2 * π) ^ 2 * (210 ^ 2 * (Real.log L / L)) ≤ 64 * (210 ^ 2 * 1e-7) :=
              mul_le_mul h64 (by nlinarith) (by positivity) (by norm_num)
          _ ≤ 1 := by norm_num
      have hy8 : y = (2 * π * eta 210 L) ^ 2 / 8 := by simp only [y]; ring
      linarith
    set m := (L - 1) / 2
    have hm : (L : ℝ) / 4 ≤ m := by
      have : L ≤ 4 * m + 4 := by omega
      have : (L : ℝ) ≤ 4 * m + 4 := by exact_mod_cast this
      have : (L : ℝ) ≤ 4 * m + 4 := this
      have h4m : (4 : ℝ) * m ≥ L - 4 := by linarith
      -- `L/4 ≤ m` needs `L ≡ ...`; use the weaker `L/4 - 1 ≤ m` and absorb
      have : 2 * m + 2 ≥ L := by omega
      have : (2 : ℝ) * m + 2 ≥ L := by exact_mod_cast this
      nlinarith
    have hexp : (1 - y) ^ m ≤ Real.exp (-(y * m)) := by
      rw [show -(y * m) = m * (-y) by ring, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-y)]) m
    have hym : 2 * Real.log L ≤ y * m := by
      have : y = π ^ 2 * (210 ^ 2 * (Real.log L / L)) / 2 := by simp only [y, hηsq]
      rw [this]
      have hpi9 : 9 ≤ π ^ 2 := by nlinarith
      have h1 : π ^ 2 * (210 ^ 2 * (Real.log L / L)) / 2 * m ≥
          9 * (210 ^ 2 * (Real.log L / L)) / 2 * (L / 4) := by
        apply mul_le_mul _ hm (by positivity) (by positivity)
        apply div_le_div_of_nonneg_right _ (by norm_num)
        exact mul_le_mul_of_nonneg_right hpi9 (by positivity)
      have h2 : 9 * (210 ^ 2 * (Real.log L / L)) / 2 * (L / 4) = 9 * 210 ^ 2 / 8 * Real.log L := by
        field_simp; ring
      nlinarith
    have hL2 : Real.exp (-(2 * Real.log L)) = 1 / (L : ℝ) ^ 2 := by
      rw [Real.exp_neg, show 2 * Real.log L = Real.log ((L : ℝ) ^ 2) by rw [Real.log_pow]; push_cast; ring,
        Real.exp_log (by positivity), one_div]
    calc (1 - y) ^ m ≤ Real.exp (-(y * m)) := hexp
      _ ≤ Real.exp (-(2 * Real.log L)) := Real.exp_le_exp.2 (by linarith)
      _ = _ := hL2
  · rw [div_lt_iff₀ (by positivity)] at hpow
    have : 4 * (L : ℝ) ^ 2 ≤ (L : ℝ) ^ 3 / 8 := by
      rw [le_div_iff₀ (by norm_num)]; nlinarith
    have : (0 : ℝ) < 2 ^ L := by positivity
    linarith

/-- **The middle band, pointwise** (D5 §13, proof of `thm:e2a-every`, item 3): for `η = 210 (ln L/L)^{1/2}`
and `η ≤ |α| ≤ 1/2 - η`, `|Re S_n(α) - Re S_{n,odd}(α)| ≤ (K_B + 3) n / L²`. The prime part is
Proposition B (`norm_Sn_middle`, through `UstarFinal.propB`), the odd part is `norm_Sodd_middle`. -/
theorem fErr_middle {n : ℕ} (h7 : 10 ^ 7 ≤ n.size) (hlog : Real.log n.size / n.size < 1e-7)
    (hpow : (n.size : ℝ) ^ 3 / 2 ^ n.size < 1 / 8) {α : ℝ}
    (h1 : eta 210 n.size ≤ |α|) (h2 : |α| ≤ 1 / 2 - eta 210 n.size) :
    |fErr n α| ≤ (KB + 3) * n / (n.size : ℝ) ^ 2 := by
  set L := n.size
  obtain ⟨hη1, hρ, h4L⟩ := middle_large h7 hlog hpow
  have hSn := norm_Sn_middle (n := n) (by omega) h1 h2
  have hSo := norm_Sodd_middle (n := n) (by omega) (eta_nonneg L) hη1 h1 h2
  have hpw : (2 : ℝ) ^ (L - 1) ≤ n := by exact_mod_cast two_pow_pred_le_size (by omega)
  have h2L : (2 : ℝ) ^ L = 2 * 2 ^ (L - 1) := by rw [← pow_succ']; congr 1; omega
  have hLpos : (0 : ℝ) < (L : ℝ) ^ 2 := by
    have : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
    positivity
  have hn2 : 2 ≤ (n : ℝ) / (L : ℝ) ^ 2 := by rw [le_div_iff₀ hLpos]; linarith
  have hfe : |fErr n α| ≤ ‖Sn n α‖ + ‖D5EveryGRH.Sodd n α‖ := by
    unfold fErr
    refine (abs_sub _ _).trans (add_le_add ?_ ?_) <;> exact Complex.abs_re_le_norm _
  have hpart : (2 : ℝ) ^ L * (1 - π ^ 2 * eta 210 L ^ 2 / 2) ^ ((L - 1) / 2) ≤ 2 * n / (L : ℝ) ^ 2 := by
    calc (2 : ℝ) ^ L * (1 - π ^ 2 * eta 210 L ^ 2 / 2) ^ ((L - 1) / 2) ≤ 2 ^ L * (1 / (L : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hρ (by positivity)
      _ ≤ 2 * n / (L : ℝ) ^ 2 := by rw [mul_one_div]; apply div_le_div_of_nonneg_right _ hLpos.le; linarith
  have : (KB + 3) * n / (L : ℝ) ^ 2 = KB * n / (L : ℝ) ^ 2 + 2 * n / (L : ℝ) ^ 2 + n / (L : ℝ) ^ 2 := by ring
  rw [this]
  linarith

/-- **Peak 0 of the error budget** (D5 §13, proof of `thm:e2a-every`, item 1: Proposition
`prop:e2a-csr` integrated over `|α| ≤ η`; it rests on GRH through Proposition `prop:e2a-ramp`, or,
for an existential `L₀`, through Proposition `prop:e2a-gap` alone, and on Lemma `lem:e2a-coalesce`).
With the band edge `η = 210 (ln L / L)^{1/2}`: for every `ε > 0` and all large `L`,
`|∫_{-η}^{η} (Re S_n - Re S_{n,odd})| ≤ ε n/√L`. The paper's bound `e_P0 → 0` as `L → ∞` gives
this. Not formalized here: it is a hypothesis of `errorBudget_of_peaks`. -/
def Peak0Small : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ L₀ : ℕ, ∀ n : ℕ, L₀ ≤ n.size →
    |∫ α in (-eta 210 n.size)..(eta 210 n.size), fErr n α| ≤ ε * n / Real.sqrt n.size

/-- **Peak ½ of the error budget** (D5 §13, proof of `thm:e2a-every`, item 2: Case 1 by
Proposition B′ (`UstarFinal.propBp`) and Lemma A′ (`LemmaAprime`), Case 2 by Proposition
`prop:e2a-cs1`). With `η = 210 (ln L / L)^{1/2}`: for every `ε > 0` and all large `L`, the two
end pieces `[-1/2, -1/2 + η]` and `[1/2 - η, 1/2]` together satisfy
`|∫ (Re S_n - Re S_{n,odd})| ≤ ε n/√L`. Not formalized here: a hypothesis of
`errorBudget_of_peaks`. -/
def PeakHalfSmall : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ L₀ : ℕ, ∀ n : ℕ, L₀ ≤ n.size →
    |(∫ α in (-1 / 2 : ℝ)..(-1 / 2 + eta 210 n.size), fErr n α) +
      ∫ α in (1 / 2 - eta 210 n.size)..(1 / 2 : ℝ), fErr n α| ≤ ε * n / Real.sqrt n.size

/-- One middle piece: `|∫_a^b fErr| ≤ (K_B+3) n / (2L²)` for `[a, b]` inside the middle band, of
length at most `1/2`. -/
theorem middle_piece {n : ℕ} (h7 : 10 ^ 7 ≤ n.size) (hlog : Real.log n.size / n.size < 1e-7)
    (hpow : (n.size : ℝ) ^ 3 / 2 ^ n.size < 1 / 8) {a b : ℝ} (hab : a ≤ b) (hlen : b - a ≤ 1 / 2)
    (hin : ∀ x, a < x → x ≤ b → eta 210 n.size ≤ |x| ∧ |x| ≤ 1 / 2 - eta 210 n.size) :
    |∫ α in a..b, fErr n α| ≤ (KB + 3) * n / (n.size : ℝ) ^ 2 * (1 / 2) := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (f := fErr n)
    (C := (KB + 3) * n / (n.size : ℝ) ^ 2) (fun x hx => by
      rw [Set.uIoc_of_le hab] at hx
      obtain ⟨h1, h2⟩ := hin x hx.1 hx.2
      rw [Real.norm_eq_abs]; exact fErr_middle h7 hlog hpow h1 h2)
  rw [Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ b - a)] at h
  have hC : 0 ≤ (KB + 3) * n / (n.size : ℝ) ^ 2 := by have := KB_pos; positivity
  exact h.trans (mul_le_mul_of_nonneg_left hlen hC)

/-- **The error budget from the two peaks** (D5 §13, proof of `thm:e2a-every`, the ledger): the
middle band is proved here (Proposition B and the odd-integer bound), and the two peaks are the
hypotheses `Peak0Small`, `PeakHalfSmall`. Gives `ErrorBudget L₀` for some `L₀`. -/
theorem errorBudget_of_peaks (h0 : Peak0Small) (hh : PeakHalfSmall) :
    ∃ L₀ : ℕ, D5EveryGRH.ErrorBudget L₀ := by
  obtain ⟨La, ha⟩ := h0 0.001 (by norm_num)
  obtain ⟨Lb, hb⟩ := hh 0.001 (by norm_num)
  have ev : ∀ᶠ L : ℕ in Filter.atTop, La ≤ L ∧ Lb ≤ L ∧ 10 ^ 7 ≤ L ∧
      Real.log L / L < 1e-7 ∧ (L : ℝ) ^ 3 / 2 ^ L < 1 / 8 := by
    filter_upwards [Filter.eventually_ge_atTop La, Filter.eventually_ge_atTop Lb,
      Filter.eventually_ge_atTop (10 ^ 7), (eventually_log_pow_div 1 (by norm_num : (0 : ℝ) < 1e-7)),
      eventually_pow_div_two_pow (by norm_num : (0 : ℝ) < 1 / 8)] with L h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3, by simpa using h4, h5⟩
  obtain ⟨L₀, hL₀⟩ := Filter.eventually_atTop.1 ev
  refine ⟨L₀, fun n hn => ?_⟩
  obtain ⟨h1, h2, h7, hlog, hpow⟩ := hL₀ _ hn
  set L := n.size with hLdef
  set η := eta 210 L with hηdef
  obtain ⟨hη1, -, h4L⟩ := middle_large h7 hlog hpow
  have hη0 : 0 ≤ η := eta_nonneg L
  have hpi3 := Real.pi_gt_three
  have hη4 : η ≤ 1 / 6 := by nlinarith
  have hI : ∀ a b : ℝ, IntervalIntegrable (fErr n) MeasureTheory.volume a b :=
    fun a b => (continuous_fErr n).intervalIntegrable a b
  -- split `[-1/2, 1/2]` into five pieces
  have hsplit : ∫ α in (-1 / 2 : ℝ)..(1 / 2), fErr n α =
      ((∫ α in (-1 / 2 : ℝ)..(-1 / 2 + η), fErr n α) + ∫ α in (1 / 2 - η)..(1 / 2 : ℝ), fErr n α) +
      (∫ α in (-η)..η, fErr n α) + (∫ α in (-1 / 2 + η)..(-η), fErr n α) +
      ∫ α in η..(1 / 2 - η), fErr n α := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hI _ (-1 / 2 + η)) (hI _ (1 / 2)),
      ← intervalIntegral.integral_add_adjacent_intervals (hI (-1 / 2 + η) (-η)) (hI _ (1 / 2)),
      ← intervalIntegral.integral_add_adjacent_intervals (hI (-η) η) (hI _ (1 / 2)),
      ← intervalIntegral.integral_add_adjacent_intervals (hI η (1 / 2 - η)) (hI _ (1 / 2))]
    ring
  have hA := ha n h1
  have hB := hb n h2
  have hM1 := middle_piece (n := n) h7 hlog hpow (a := -1 / 2 + η) (b := -η) (by linarith)
    (by linarith) (fun x hx1 hx2 => by
      rw [abs_of_nonpos (by linarith)]; constructor <;> linarith)
  have hM2 := middle_piece (n := n) h7 hlog hpow (a := η) (b := 1 / 2 - η) (by linarith)
    (by linarith) (fun x hx1 hx2 => by
      rw [abs_of_pos (by linarith)]; constructor <;> linarith)
  change |∫ α in (-1 / 2 : ℝ)..(1 / 2), fErr n α| ≤ 0.0030 * n / Real.sqrt L
  rw [hsplit]
  -- the middle total against `0.001 n/√L`
  have hLr : (10 : ℝ) ^ 7 ≤ L := by exact_mod_cast h7
  have hsq : Real.sqrt L ≤ L := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith
  have hsqpos : 0 < Real.sqrt L := Real.sqrt_pos.2 (by linarith)
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hmid : (KB + 3) * n / (L : ℝ) ^ 2 ≤ 0.001 * n / Real.sqrt L := by
    rw [div_le_div_iff₀ (by positivity) hsqpos]
    have hK := KB_le
    have : (KB + 3) * Real.sqrt L ≤ 0.001 * (L : ℝ) ^ 2 := by
      have h1 : (KB + 3) * Real.sqrt L ≤ 9003 * L :=
        mul_le_mul (by linarith) hsq hsqpos.le (by norm_num)
      nlinarith
    nlinarith
  have htot : ∀ a b c d : ℝ, |a + b + c + d| ≤ |a| + |b| + |c| + |d| := fun a b c d => by
    have := abs_add_le (a + b + c) d; have := abs_add_le (a + b) c; have := abs_add_le a b
    linarith
  refine (htot _ _ _ _).trans ?_
  have : 0.0030 * (n : ℝ) / Real.sqrt L =
      0.001 * n / Real.sqrt L + 0.001 * n / Real.sqrt L + 0.001 * n / Real.sqrt L := by ring
  rw [this]
  linarith

/-- **Theorem `thm:e2a-every` from the two peaks**: the full statement `TheoremE2aEvery` from
Rosser–Schoenfeld and the two unformalized peak budgets; `OddCount` and the middle band are proved. -/
theorem theorem_e2a_every_of_peaks (h0 : Peak0Small) (hh : PeakHalfSmall)
    (hRS : D5TheoremJ.RSpsiTheta) : D5EveryGRH.TheoremE2aEvery := by
  obtain ⟨L₀, hE⟩ := errorBudget_of_peaks h0 hh
  exact D5EveryGRH.theorem_e2a_every_of hE oddCount hRS

end Budget

/-! ## Part 4: Lemma `lem:e2a-coalesce` (universal `r`-window carry coalescence) -/

section Coalesce

/-- `a_i = 1 + i(g+T)` (the paper's `a_{i+1}`, windows indexed from `0`). -/
def aW (g T i : ℕ) : ℕ := 1 + i * (g + T)

/-- `u ∈ E(n)`: for some `i < r`, `u` agrees with `n` on the buffer `B_i = [a_i+g, a_i+g+T)`. -/
def InE (n r g T u : ℕ) : Prop :=
  ∃ i < r, ∀ j, aW g T i + g ≤ j → j < aW g T i + g + T → bit u j = bit n j

/-- The digit difference `u_j - v_j` of the chain (`v = n - u` for `u ≤ n`). -/
def dd (n u j : ℕ) : ℤ := (bit u j : ℤ) - ybit n u j

/-- `D_i(u) = Σ_{j ∈ G_i ∪ B_i} (u_j - v_j)`. -/
def Di (n g T i u : ℕ) : ℤ := ∑ j ∈ Ico (aW g T i) (aW g T i + g + T), dd n u j

/-- `j` lies in some block `G_i ∪ B_i`, `i < r`. -/
def InBlk (r g T j : ℕ) : Prop := ∃ i < r, aW g T i ≤ j ∧ j < aW g T i + g + T

/-- `D_out(u) = Σ_{j < L outside the blocks} (u_j - v_j)`. -/
noncomputable def Dout (n L r g T u : ℕ) : ℤ :=
  by classical exact ∑ j ∈ (range L).filter (fun j => ¬ InBlk r g T j), dd n u j

/-- **Lemma `lem:e2a-coalesce` (a)**: `#E(n) ≤ r 2^{L-T}` (counted among `u < 2^L`), and
`n ∈ E(n)`. -/
theorem coalesce_a (n L r g T : ℕ) (hr : 1 ≤ r) (hL : 1 + r * (g + T) ≤ L) :
    (by classical exact ((range (2 ^ L)).filter (fun u => InE n r g T u)).card) ≤ r * 2 ^ (L - T) ∧
      InE n r g T n := by
  classical
  refine ⟨?_, ⟨0, hr, fun j _ _ => rfl⟩⟩
  have hsub : (range (2 ^ L)).filter (fun u => InE n r g T u) ⊆ (range r).biUnion (fun i =>
      (range (2 ^ L)).filter (fun u => ∀ j, aW g T i + g ≤ j → j < aW g T i + g + T →
        bit u j = bit n j)) := by
    intro u hu
    rw [mem_filter] at hu
    obtain ⟨hu, i, hi, h⟩ := hu
    rw [mem_biUnion]
    exact ⟨i, mem_range.2 hi, mem_filter.2 ⟨hu, h⟩⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  have : ∀ i ∈ range r, ((range (2 ^ L)).filter (fun u => ∀ j, aW g T i + g ≤ j →
      j < aW g T i + g + T → bit u j = bit n j)).card ≤ 2 ^ (L - T) := by
    intro i hi
    rw [mem_range] at hi
    have hk : aW g T i + g + T ≤ L := by
      unfold aW
      have : (i + 1) * (g + T) ≤ r * (g + T) := Nat.mul_le_mul_right _ hi
      nlinarith
    exact card_prescribed_bits_le hk (fun j => bit n j)
  refine (sum_le_sum this).trans ?_
  simp

theorem dd_abs_le (n u j : ℕ) : |dd n u j| ≤ 1 := by
  unfold dd ybit
  have := bit_le_one u j
  split_ifs <;> rw [abs_le] <;> constructor <;> push_cast [Nat.cast_sub this] <;> omega

/-- **Lemma `lem:e2a-coalesce` (c), the bound**: `|D_i(u)| ≤ g + T`. -/
theorem coalesce_c_bound (n g T i u : ℕ) : |Di n g T i u| ≤ (g + T : ℕ) := by
  unfold Di
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum fun j _ => dd_abs_le n u j).trans ?_
  simp only [sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
  push_cast
  exact_mod_cast (by omega : aW g T i + g + T - aW g T i ≤ g + T)

theorem aW_disj {g T i i' : ℕ} (h : i < i') : aW g T i + g + T ≤ aW g T i' := by
  unfold aW
  have : (i + 1) * (g + T) ≤ i' * (g + T) := Nat.mul_le_mul_right _ h
  nlinarith

/-- **Lemma `lem:e2a-coalesce` (c), the decomposition**: for `u ≤ n < 2^L`,
`D(u) = D_out(u) + Σ_{i<r} D_i(u)` (when `1 + r(g+T) ≤ L`). -/
theorem coalesce_c_decomp {n L r g T u : ℕ} (hnL : n < 2 ^ L) (hun : u ≤ n)
    (hL : 1 + r * (g + T) ≤ L) :
    D5TheoremG.Dz n u = Dout n L r g T u + ∑ i ∈ range r, Di n g T i u := by
  classical
  have huL : u < 2 ^ L := by omega
  have hD : D5TheoremG.Dz n u = ∑ j ∈ range L, dd n u j := by
    unfold D5TheoremG.Dz dd
    rw [← chain_a_ychain huL hnL hun, s_ychain, s_eq_sum_bit huL]
    push_cast; rw [sum_sub_distrib]
  rw [hD, ← sum_filter_add_sum_filter_not (range L) (fun j => ¬ InBlk r g T j)]
  unfold Dout
  congr 1
  -- the blocks
  have hblk : (range L).filter (fun j => ¬ ¬ InBlk r g T j) =
      (range r).biUnion (fun i => Ico (aW g T i) (aW g T i + g + T)) := by
    ext j
    simp only [mem_filter, mem_range, not_not, InBlk, mem_biUnion, mem_Ico]
    constructor
    · rintro ⟨-, i, hi, h⟩; exact ⟨i, hi, h⟩
    · rintro ⟨i, hi, h⟩
      refine ⟨?_, i, hi, h⟩
      have := aW_disj (g := g) (T := T) (i := i) (i' := r) hi
      have h2 : aW g T r = 1 + r * (g + T) := rfl
      omega
  rw [hblk, sum_biUnion]
  · rfl
  · intro i hi i' hi' hne
    simp only [Function.onFun]
    rw [disjoint_left]
    intro j hj hj'
    simp only [mem_Ico] at hj hj'
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · have := aW_disj (g := g) (T := T) h; omega
    · have := aW_disj (g := g) (T := T) h; omega

/-- The carry reset of Lemma `lem:chain`: where `u_j ≠ n_j`, `c_{j+1} = 1 - n_j` whatever `c_j`. -/
theorem carry_reset {n u j : ℕ} (h : bit u j ≠ bit n j) : carry n u (j + 1) = 1 - bit n j := by
  have h1 := bit_le_one u j; have h2 := bit_le_one n j; have h3 := carry_le_one n u j
  simp only [carry]; split_ifs <;> omega

/-- The core of `lem:e2a-coalesce` (b): if `u, u'` agree outside the window `G_i`, then they are
in `E(n)` together, and when they are not, their carries agree at every position `≤ a_i` and
`≥ a_i + g + T`. -/
theorem coalesce_b_core {n r g T i u u' : ℕ} (hi : i < r)
    (hlow : ∀ j < aW g T i, bit u j = bit u' j) (hhigh : ∀ j, aW g T i + g ≤ j → bit u j = bit u' j) :
    (InE n r g T u ↔ InE n r g T u') ∧
    (¬ InE n r g T u → ∀ j, (j ≤ aW g T i ∨ aW g T i + g + T ≤ j) → carry n u j = carry n u' j) := by
  have hbuf : ∀ i', ∀ j, aW g T i' + g ≤ j → j < aW g T i' + g + T → bit u j = bit u' j := by
    intro i' j h1 h2
    rcases lt_or_ge i' i with h | h
    · have := aW_disj (g := g) (T := T) h; exact hlow j (by omega)
    · have : aW g T i ≤ aW g T i' := by unfold aW; nlinarith
      exact hhigh j (by omega)
  refine ⟨⟨fun ⟨i', hi', h⟩ => ⟨i', hi', fun j h1 h2 => (hbuf i' j h1 h2).symm.trans (h j h1 h2)⟩,
    fun ⟨i', hi', h⟩ => ⟨i', hi', fun j h1 h2 => (hbuf i' j h1 h2).trans (h j h1 h2)⟩⟩, ?_⟩
  intro hE j hj
  rcases hj with hj | hj
  · exact (carry_congr_of_free_bits (L := aW g T i) (fun k hk _ => (hlow k hk).symm) j hj).symm
  · have : ∃ k, aW g T i + g ≤ k ∧ k < aW g T i + g + T ∧ bit u k ≠ bit n k := by
      by_contra hc
      push Not at hc
      exact hE ⟨i, hi, fun k h1 h2 => hc k h1 h2⟩
    obtain ⟨k, hk1, hk2, hk⟩ := this
    have hk' : bit u' k ≠ bit n k := by rw [← hhigh k hk1]; exact hk
    have hc : carry n u (k + 1) = carry n u' (k + 1) := by
      rw [carry_reset hk, carry_reset hk']
    exact carry_congr_above hc (fun m hm => hhigh m (by omega)) j (by omega)

/-- `Ψ(u) = 1[u ∉ E(n), c_L(u) = 0]`, as a complex number. -/
noncomputable def PsiC (n L r g T u : ℕ) : ℂ :=
  by classical exact if ¬ InE n r g T u ∧ carry n u L = 0 then 1 else 0

theorem dd_congr {n u u' j : ℕ} (hb : bit u j = bit u' j) (hc : carry n u j = carry n u' j) :
    dd n u j = dd n u' j := by
  unfold dd ybit; rw [hb, hc]

/-- **Lemma `lem:e2a-coalesce` (b)**: `Ψ`, `Ψ D_out` and, for `i' ≠ i`, `Ψ D_{i'}` ignore the
window `G_i = [a_i, a_i + g)` (for `i < r` and `1 + r(g+T) ≤ L`). -/
theorem coalesce_b {n L r g T i : ℕ} (hi : i < r) (hL : 1 + r * (g + T) ≤ L) :
    D5EveryGRH.IgnoresWindow L (aW g T i) g (PsiC n L r g T) ∧
    D5EveryGRH.IgnoresWindow L (aW g T i) g (fun u => PsiC n L r g T u * (Dout n L r g T u : ℂ)) ∧
    ∀ i', i' ≠ i → D5EveryGRH.IgnoresWindow L (aW g T i) g
      (fun u => PsiC n L r g T u * (Di n g T i' u : ℂ)) := by
  classical
  have hiL : aW g T i + g + T ≤ L := by
    have := aW_disj (g := g) (T := T) hi; have h2 : aW g T r = 1 + r * (g + T) := rfl; omega
  -- from the hypotheses of `IgnoresWindow` to bits
  have conv : ∀ u u' : ℕ, u % 2 ^ aW g T i = u' % 2 ^ aW g T i →
      u / 2 ^ (aW g T i + g) = u' / 2 ^ (aW g T i + g) →
      (∀ j < aW g T i, bit u j = bit u' j) ∧ (∀ j, aW g T i + g ≤ j → bit u j = bit u' j) := by
    intro u u' h1 h2
    refine ⟨fun j hj => ?_, fun j hj => ?_⟩
    · rw [← bit_mod_two_pow hj, h1, bit_mod_two_pow hj]
    · have e : j = (aW g T i + g) + (j - (aW g T i + g)) := by omega
      rw [e, ← bit_div_two_pow, h2, bit_div_two_pow]
  -- the common core
  have core : ∀ u u' : ℕ, u % 2 ^ aW g T i = u' % 2 ^ aW g T i →
      u / 2 ^ (aW g T i + g) = u' / 2 ^ (aW g T i + g) →
      PsiC n L r g T u = PsiC n L r g T u' ∧
      (PsiC n L r g T u ≠ 0 → (∀ j, (j < aW g T i ∨ aW g T i + g + T ≤ j) → dd n u j = dd n u' j)) := by
    intro u u' h1 h2
    obtain ⟨hlow, hhigh⟩ := conv u u' h1 h2
    obtain ⟨hEE, hcar⟩ := coalesce_b_core (n := n) hi hlow hhigh
    by_cases hE : InE n r g T u
    · have hE' : InE n r g T u' := hEE.1 hE
      refine ⟨by simp [PsiC, hE, hE'], fun h => absurd (by simp [PsiC, hE]) h⟩
    · have hE' : ¬ InE n r g T u' := fun h => hE (hEE.2 h)
      have hcL := hcar hE L (Or.inr hiL)
      refine ⟨by simp only [PsiC, hE, hE', not_false_eq_true, true_and, hcL], fun _ j hj => ?_⟩
      rcases hj with hj | hj
      · exact dd_congr (hlow j hj) (hcar hE j (Or.inl hj.le))
      · exact dd_congr (hhigh j (by omega)) (hcar hE j (Or.inr hj))
  refine ⟨fun u u' _ _ h1 h2 => (core u u' h1 h2).1, fun u u' _ _ h1 h2 => ?_, ?_⟩
  · obtain ⟨hP, hd⟩ := core u u' h1 h2
    show PsiC n L r g T u * _ = PsiC n L r g T u' * _
    rw [hP]
    by_cases h0 : PsiC n L r g T u' = 0
    · simp [h0]
    · congr 2
      unfold Dout
      refine sum_congr rfl fun j hj => hd (by rwa [hP]) j ?_
      simp only [mem_filter, mem_range, InBlk, not_exists, not_and] at hj
      by_contra hc
      push Not at hc
      exact absurd (hj.2 i hi hc.1) (by omega)
  · intro i' hne u u' _ _ h1 h2
    obtain ⟨hP, hd⟩ := core u u' h1 h2
    show PsiC n L r g T u * _ = PsiC n L r g T u' * _
    rw [hP]
    by_cases h0 : PsiC n L r g T u' = 0
    · simp [h0]
    · congr 2
      unfold Di
      refine sum_congr rfl fun j hj => hd (by rwa [hP]) j ?_
      rw [mem_Ico] at hj
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · have := aW_disj (g := g) (T := T) h; left; omega
      · have := aW_disj (g := g) (T := T) h; right; omega

end Coalesce

/-- **Theorem `thm:e2a-every` from the error budget alone** (D5 §13): with `OddCount` now proved
(`oddCount`), the statement `TheoremE2aEvery` follows from Rosser–Schoenfeld ([RS], `RSpsiTheta`)
and the one remaining unformalized step `ErrorBudget` (the ledger of the proof). -/
theorem theorem_e2a_every_of_budget {L₁ : ℕ} (hE : D5EveryGRH.ErrorBudget L₁)
    (hRS : D5TheoremJ.RSpsiTheta) : D5EveryGRH.TheoremE2aEvery :=
  D5EveryGRH.theorem_e2a_every_of hE oddCount hRS

end DigitSums.D5EveryGRH2


#print axioms DigitSums.D5EveryGRH2.class_bound
#print axioms DigitSums.D5EveryGRH2.oddCount
#print axioms DigitSums.D5EveryGRH2.theorem_e2a_every_of_budget
#print axioms DigitSums.D5EveryGRH2.norm_Osum_le_pow
#print axioms DigitSums.D5EveryGRH2.norm_Sodd_middle
#print axioms DigitSums.D5EveryGRH2.fErr_middle
#print axioms DigitSums.D5EveryGRH2.errorBudget_of_peaks
#print axioms DigitSums.D5EveryGRH2.coalesce_a
#print axioms DigitSums.D5EveryGRH2.coalesce_b
#print axioms DigitSums.D5EveryGRH2.coalesce_c_bound
#print axioms DigitSums.D5EveryGRH2.coalesce_c_decomp
#print axioms DigitSums.D5EveryGRH2.theorem_e2a_every_of_peaks
