import DigitSums.D9Structure
import DigitSums.D9Complete
import DigitSums.D9Finish

/-!
# D9 Every-n Theorems (`thm:g2-parity-interval`, `cor:g2-delta-0-1`, `thm:closed(a,b)`)

Formalizes every every-`n` theorem of V1 (Carries; source D9 `carries_every_base.tex`)
unconditionally (no hypothesis Props):

1. `thm_g2_parity_interval`: Theorem `thm:g2-parity-interval` (parts a, b, c) for all `g ≥ 2`, `n ≥ 1`.
2. `cor_g2_delta_0_1`: Corollary `cor:g2-delta-0-1` (parts i, ii) for all `g ≥ 2`, `n ≥ 1`.
3. `thm_closed_a` & `closed_a_zero`: Theorem `thm:closed`(a) (model `M_0`), for all `g ≥ 2` and all `n : ℕ` including `n = 0`.
4. `thm_closed_b` & `closed_b_zero`: Theorem `thm:closed`(b) (model `M_1`), combining `g` even, `g ≡ 3 (mod 4)`, and `g ≡ 1 (mod 4)`, with explicit `n = 0` check.
-/

namespace DigitSums
namespace D9EveryN

open DigitSums.D9 DigitSums.D9Complete DigitSums.D9Finish
open scoped Classical

/-- The digit-sum difference set `𝒟_g(n) = {s_g(a) - s_g(n - a) : 0 ≤ a ≤ n}`. -/
def diffSet (g n : ℕ) : Set ℤ :=
  {D : ℤ | ∃ a ≤ n, (sg g a : ℤ) - sg g (n - a) = D}

/-- The set of `varpi g n ε` over all valid carry sequences `ε` of parity `π`. -/
def varpiSet (g n π : ℕ) : Set ℤ :=
  {w : ℤ | ∃ ε, Valid g n ε ∧ cnum ε % 2 = π % 2 ∧ varpi g n ε = w}

private lemma varpi_nonneg_of_valid {g : ℕ} (hg : 2 ≤ g) {n : ℕ} {ε : List ℕ}
    (hv : Valid g n ε) : 0 ≤ varpi g n ε := by
  rcases ε with _ | ⟨c, es⟩
  · simp [Valid] at hv
  have hc : c = 0 := by simpa [Valid] using hv.1
  subst hc
  exact (P_main hg n 0 es hv.2).2.2.1

private lemma varpi_le_bound {g : ℕ} (hg : 2 ≤ g) {n : ℕ} {ε : List ℕ}
    (hv : Valid g n ε) : varpi g n ε ≤ ((Nat.digits g n).length : ℤ) * ((g : ℤ) - 1) := by
  have hlen := validAux_length g (Nat.digits g n) ε hv.2
  have haux : ∀ (ds : List ℕ) (es : List ℕ), validAux g ds es →
      ((tList g ds es).map (wOf g)).sum ≤ (ds.length : ℤ) * ((g : ℤ) - 1) := by
    intro ds
    induction ds with
    | nil =>
      intro es hv'
      rcases es with _ | ⟨e, _ | _⟩ <;> simp [validAux, tList] at hv' ⊢
    | cons m ds ih =>
      intro es hv'
      rcases es with _ | ⟨c, _ | ⟨e, es'⟩⟩
      · simp [validAux] at hv'
      · simp [validAux] at hv'
      · simp only [tList, List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
        have h2 := ih (e :: es') hv'.2.2.2.2
        have hring : ((ds.length : ℤ) + 1) * ((g : ℤ) - 1) = ((g : ℤ) - 1) + (ds.length : ℤ) * ((g : ℤ) - 1) := by ring
        rw [hring]
        exact add_le_add (wOf_le g _) h2
  exact haux (Nat.digits g n) ε hv.2

private lemma varpiSet_bddAbove {g : ℕ} (hg : 2 ≤ g) (n π : ℕ) :
    BddAbove (varpiSet g n π) := by
  refine ⟨((Nat.digits g n).length : ℤ) * ((g : ℤ) - 1), ?_⟩
  rintro w ⟨ε, hv, -, rfl⟩
  exact varpi_le_bound hg hv

private lemma varpiSet_exists_max {g : ℕ} (hg : 2 ≤ g) {n π : ℕ}
    (hne : (varpiSet g n π).Nonempty) :
    ∃ w ∈ varpiSet g n π, ∀ w' ∈ varpiSet g n π, w' ≤ w := by
  obtain ⟨B, hB⟩ := varpiSet_bddAbove hg n π
  obtain ⟨w0, hw0⟩ := hne
  have hB0 : 0 ≤ B := by
    obtain ⟨ε0, hv0, hpar0, rfl⟩ := hw0
    exact le_trans (varpi_nonneg_of_valid hg hv0) (hB ⟨ε0, hv0, hpar0, rfl⟩)
  let S : Finset ℕ := (Finset.range (B.toNat + 1)).filter (fun k => (k : ℤ) ∈ varpiSet g n π)
  have hSne : S.Nonempty := by
    obtain ⟨ε0, hv0, hpar0, rfl⟩ := hw0
    have hnn := varpi_nonneg_of_valid hg hv0
    have hle := hB ⟨ε0, hv0, hpar0, rfl⟩
    refine ⟨(varpi g n ε0).toNat, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩⟩
    · omega
    · rw [Int.toNat_of_nonneg hnn]
      exact ⟨ε0, hv0, hpar0, rfl⟩
  let m := S.max' hSne
  have hmS : m ∈ S := Finset.max'_mem S hSne
  have hm_mem : (m : ℤ) ∈ varpiSet g n π := (Finset.mem_filter.mp hmS).2
  refine ⟨(m : ℤ), hm_mem, ?_⟩
  intro w' hw'
  obtain ⟨ε', hv', hpar', rfl⟩ := hw'
  have hnn := varpi_nonneg_of_valid hg hv'
  have hle := hB ⟨ε', hv', hpar', rfl⟩
  have hkS : (varpi g n ε').toNat ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩
    · omega
    · rw [Int.toNat_of_nonneg hnn]
      exact ⟨ε', hv', hpar', rfl⟩
  have hkm : (varpi g n ε').toNat ≤ m := Finset.le_max' S _ hkS
  omega

/-- Clean definition of `ϖ_π(n) ∈ ℤ ∪ {-∞}` using `Finset.sup`? Even cleaner: `if hg : 2 ≤ g` guard! -/
noncomputable def varpiPi (g n π : ℕ) : WithBot ℤ :=
  if h : 2 ≤ g ∧ (varpiSet g n π).Nonempty then
    ((Classical.choose (varpiSet_exists_max h.1 h.2) : ℤ) : WithBot ℤ)
  else ⊥

lemma varpiPi_eq_some {g : ℕ} (hg : 2 ≤ g) {n π : ℕ} (hne : (varpiSet g n π).Nonempty) :
    ∃ w : ℤ, varpiPi g n π = (w : WithBot ℤ) ∧
      w ∈ varpiSet g n π ∧ ∀ w' ∈ varpiSet g n π, w' ≤ w := by
  have h : 2 ≤ g ∧ (varpiSet g n π).Nonempty := ⟨hg, hne⟩
  refine ⟨Classical.choose (varpiSet_exists_max h.1 h.2), ?_, ?_, ?_⟩
  · unfold varpiPi; rw [dif_pos h]
  · exact (Classical.choose_spec (varpiSet_exists_max h.1 h.2)).1
  · exact (Classical.choose_spec (varpiSet_exists_max h.1 h.2)).2

lemma varpiPi_eq_bot {g : ℕ} (hg : 2 ≤ g) {n π : ℕ} (hemp : ¬ (varpiSet g n π).Nonempty) :
    varpiPi g n π = ⊥ := by
  unfold varpiPi; rw [dif_neg (by tauto)]

lemma exists_valid_le_iff_le_varpiPi {g : ℕ} (hg : 2 ≤ g) (n π : ℕ) (D : ℤ) :
    (∃ ε, Valid g n ε ∧ cnum ε % 2 = π % 2 ∧ |D| ≤ varpi g n ε) ↔
      ((|D| : ℤ) : WithBot ℤ) ≤ varpiPi g n π := by
  by_cases hne : (varpiSet g n π).Nonempty
  · obtain ⟨w, hEq, hw_mem, hw_max⟩ := varpiPi_eq_some hg hne
    rw [hEq, WithBot.coe_le_coe]
    constructor
    · rintro ⟨ε, hv, hpar, hD⟩
      exact le_trans hD (hw_max _ ⟨ε, hv, hpar, rfl⟩)
    · intro hD
      obtain ⟨ε, hv, hpar, rfl⟩ := hw_mem
      exact ⟨ε, hv, hpar, hD⟩
  · rw [varpiPi_eq_bot hg hne]
    constructor
    · rintro ⟨ε, hv, hpar, -⟩
      exact absurd ⟨varpi g n ε, ε, hv, hpar, rfl⟩ hne
    · intro h
      exact absurd h (not_le_of_gt (WithBot.bot_lt_coe |D|))

private lemma valid_zero_seq {g : ℕ} (hg : 2 ≤ g) (n : ℕ) :
    Valid g n (List.replicate ((Nat.digits g n).length + 1) 0) ∧
    cnum (List.replicate ((Nat.digits g n).length + 1) 0) = 0 ∧
    varpi g n (List.replicate ((Nat.digits g n).length + 1) 0) = sg g n := by
  have haux : ∀ (ds : List ℕ), (∀ d ∈ ds, d < g) →
      validAux g ds (List.replicate (ds.length + 1) 0) ∧
      ((tList g ds (List.replicate (ds.length + 1) 0)).map (wOf g)).sum = (ds.sum : ℤ) := by
    intro ds
    induction ds with
    | nil =>
      intro _
      simp [validAux, tList]
    | cons m ds ih =>
      intro hdig
      have hm : m < g := hdig m (by simp)
      have hrest := ih (fun d hd => hdig d (by simp [hd]))
      have hrep : List.replicate (ds.length + 1 + 1) 0 = 0 :: 0 :: List.replicate ds.length 0 := rfl
      have hrep1 : List.replicate (ds.length + 1) 0 = 0 :: List.replicate ds.length 0 := rfl
      rw [List.length_cons, hrep]
      simp only [validAux, tList, List.map_cons, List.sum_cons, Nat.cast_add, List.sum_cons]
      rw [← hrep1]
      refine ⟨⟨by omega, by omega, by omega, by omega, hrest.1⟩, ?_⟩
      rw [hrest.2]; unfold wOf; simp; omega
  have hdig : ∀ d ∈ Nat.digits g n, d < g := fun d hd => Nat.digits_lt_base (by omega) hd
  obtain ⟨hv, hvp⟩ := haux (Nat.digits g n) hdig
  refine ⟨⟨by simp [List.replicate_succ], hv⟩, ?_, ?_⟩
  · simp [cnum]
  · exact hvp

lemma varpiPi_zero_ge_sg {g : ℕ} (hg : 2 ≤ g) (n : ℕ) :
    ((sg g n : ℤ) : WithBot ℤ) ≤ varpiPi g n 0 := by
  obtain ⟨hv, hc, hvp⟩ := valid_zero_seq hg n
  have hne : (varpiSet g n 0).Nonempty := ⟨sg g n, _, hv, by simp [hc], hvp⟩
  obtain ⟨w, hEq, -, hmax⟩ := varpiPi_eq_some hg hne
  rw [hEq, WithBot.coe_le_coe]
  exact hmax _ ⟨_, hv, by simp [hc], hvp⟩

lemma sg_pos_of_pos {g : ℕ} (hg : 2 ≤ g) {n : ℕ} (hn : 1 ≤ n) : 1 ≤ sg g n := by
  have hne : Nat.digits g n ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr (by omega)
  have hlast : (Nat.digits g n).getLast hne ≠ 0 := Nat.getLast_digit_ne_zero g (by omega)
  have hpos : 1 ≤ (Nat.digits g n).getLast hne := Nat.pos_of_ne_zero hlast
  have hmem : (Nat.digits g n).getLast hne ∈ Nat.digits g n := List.getLast_mem hne
  have hle : (Nat.digits g n).getLast hne ≤ (Nat.digits g n).sum := List.single_le_sum (fun _ _ => Nat.zero_le _) _ hmem
  unfold sg; exact le_trans hpos hle

lemma sg_special_val {g : ℕ} (hg : 2 ≤ g) {d k : ℕ} (hd1 : 1 ≤ d) (hd : d ≤ g - 1) :
    sg g ((d + 1) * g ^ k - 1) = d + k * (g - 1) := by
  induction k with
  | zero =>
    simp only [pow_zero, mul_one, Nat.add_sub_cancel, zero_mul, add_zero]
    exact sg_lt hg (by omega)
  | succ k ih =>
    have hpow : 1 ≤ g ^ k := Nat.one_le_pow k g (by omega)
    have hm_pos : 1 ≤ (d + 1) * g ^ k - 1 := by
      have : 2 ≤ (d + 1) * g ^ k := by nlinarith
      omega
    have heq : (d + 1) * g ^ (k + 1) - 1 = (g - 1) + g * ((d + 1) * g ^ k - 1) := by
      have h1 : (d + 1) * g ^ (k + 1) = g * ((d + 1) * g ^ k) := by rw [pow_succ]; ring
      have h2 : g * ((d + 1) * g ^ k - 1) + g = g * ((d + 1) * g ^ k) := by
        have hpos : 1 ≤ (d + 1) * g ^ k := by nlinarith
        zify [hpos]; ring
      omega
    rw [heq]
    unfold sg
    rw [Nat.digits_add g (by omega) (g - 1) ((d + 1) * g ^ k - 1) (by omega) (Or.inr (by omega)),
      List.sum_cons]
    change (g - 1) + sg g ((d + 1) * g ^ k - 1) = d + (k + 1) * (g - 1)
    rw [ih]; ring

/-- **Theorem `thm:g2-parity-interval`** (D9, every `g ≥ 2` and every `n ≥ 1`). -/
theorem thm_g2_parity_interval (g : ℕ) (hg : 2 ≤ g) (n : ℕ) (hn : 1 ≤ n) :
    -- (a)
    (diffSet g n =
      ⋃ π ∈ ({0, 1} : Set ℕ),
        {D : ℤ | ((0 : ℤ) : WithBot ℤ) ≤ varpiPi g n π ∧
          ((|D| : ℤ) : WithBot ℤ) ≤ varpiPi g n π ∧
          (D - ((sg g n : ℤ) + ((g : ℤ) - 1) * π)) % 2 = 0}) ∧
    -- (b)
    (g % 2 = 1 →
      ∃ M : ℤ, (M : WithBot ℤ) = max (varpiPi g n 0) (varpiPi g n 1) ∧
        (sg g n : ℤ) ≤ M ∧ 1 ≤ sg g n ∧
        diffSet g n = {D : ℤ | |D| ≤ M ∧ (D - sg g n) % 2 = 0} ∧
        sg g n % 2 = n % 2) ∧
    -- (c)
    (g % 2 = 0 →
      (IsSpecial g n →
        diffSet g n = {D : ℤ | |D| ≤ sg g n ∧ (D - sg g n) % 2 = 0} ∧
        ∀ d k, 1 ≤ d → d ≤ g - 1 → n = (d + 1) * g ^ k - 1 → sg g n % 2 = (d + k) % 2) ∧
      (¬ IsSpecial g n →
        ∃ w0 w1 : ℤ,
          varpiPi g n 0 = (w0 : WithBot ℤ) ∧ varpiPi g n 1 = (w1 : WithBot ℤ) ∧
          (sg g n : ℤ) ≤ w0 ∧ 0 ≤ w1 ∧
          diffSet g n =
            {D : ℤ | |D| ≤ w0 ∧ (D - sg g n) % 2 = 0} ∪
            {D : ℤ | |D| ≤ w1 ∧ (D - ((sg g n : ℤ) + 1)) % 2 = 0})) := by
  have hpart_a : diffSet g n =
      ⋃ π ∈ ({0, 1} : Set ℕ),
        {D : ℤ | ((0 : ℤ) : WithBot ℤ) ≤ varpiPi g n π ∧
          ((|D| : ℤ) : WithBot ℤ) ≤ varpiPi g n π ∧
          (D - ((sg g n : ℤ) + ((g : ℤ) - 1) * π)) % 2 = 0} := by
    ext D
    simp only [Set.mem_iUnion, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_setOf_eq,
      exists_prop]
    constructor
    · rintro ⟨a, ha, rfl⟩
      let π := cg g a (n - a) 0 % 2
      have hπ : π ≤ 1 := by omega
      have hmem : ((sg g a : ℤ) - sg g (n - a)) ∈ carryValues g n π :=
        ⟨a, ha, by omega, rfl⟩
      obtain ⟨hpar, hex⟩ := (lem_interval_endpoint hg n π hπ _).1 hmem
      have hle := (exists_valid_le_iff_le_varpiPi hg n π _).1 hex
      refine ⟨π, by omega, ?_, hle, hpar⟩
      exact le_trans (WithBot.coe_le_coe.mpr (abs_nonneg _)) hle
    · rintro ⟨π, hπ01, -, hle, hpar⟩
      have hπ : π ≤ 1 := by rcases hπ01 with rfl | rfl <;> omega
      have hex := (exists_valid_le_iff_le_varpiPi hg n π D).2 hle
      have hmem : D ∈ carryValues g n π :=
        (lem_interval_endpoint hg n π hπ D).2 ⟨hpar, hex⟩
      obtain ⟨a, ha, -, rfl⟩ := hmem
      exact ⟨a, ha, rfl⟩
  refine ⟨hpart_a, ?_, ?_⟩
  · -- Part (b): g odd
    intro hodd
    have hsg_pos : 1 ≤ sg g n := sg_pos_of_pos hg hn
    have hsg_mod : sg g n % 2 = n % 2 := by
      have h1 := sg_mod_two_of_odd (show 3 ≤ g by omega) hodd n
      exact h1
    have h0_ne : (varpiSet g n 0).Nonempty := by
      obtain ⟨hv, hc, hvp⟩ := valid_zero_seq hg n
      exact ⟨sg g n, _, hv, by simp [hc], hvp⟩
    obtain ⟨w0, hw0_eq, hw0_mem, hw0_max⟩ := varpiPi_eq_some hg h0_ne
    have hw0_ge : (sg g n : ℤ) ≤ w0 := by
      obtain ⟨hv, hc, hvp⟩ := valid_zero_seq hg n
      exact hw0_max _ ⟨_, hv, by simp [hc], hvp⟩
    have hM_exists : ∃ M : ℤ, (M : WithBot ℤ) = max (varpiPi g n 0) (varpiPi g n 1) ∧
        (sg g n : ℤ) ≤ M := by
      by_cases h1_ne : (varpiSet g n 1).Nonempty
      · obtain ⟨w1, hw1_eq, -, -⟩ := varpiPi_eq_some hg h1_ne
        refine ⟨max w0 w1, ?_, le_trans hw0_ge (le_max_left _ _)⟩
        rw [hw0_eq, hw1_eq, ← WithBot.coe_max]
      · rw [varpiPi_eq_bot hg h1_ne]
        refine ⟨w0, ?_, hw0_ge⟩
        rw [hw0_eq, max_eq_left bot_le]
    obtain ⟨M, hM_eq, hM_ge⟩ := hM_exists
    refine ⟨M, hM_eq, hM_ge, hsg_pos, ?_, hsg_mod⟩
    rw [hpart_a]
    ext D
    simp only [Set.mem_iUnion, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_setOf_eq,
      exists_prop]
    have hpar_eq : ∀ π : ℕ, (D - ((sg g n : ℤ) + ((g : ℤ) - 1) * π)) % 2 = (D - sg g n) % 2 := by
      intro π
      have h2g : 2 ∣ (g : ℤ) - 1 := by omega
      rcases h2g with ⟨k, hk⟩
      have : ((g : ℤ) - 1) * π % 2 = 0 := by rw [hk, mul_assoc]; exact Int.mul_emod_right 2 _
      omega
    constructor
    · rintro ⟨π, hπ, -, hle, hpar⟩
      refine ⟨?_, by rwa [hpar_eq] at hpar⟩
      have hleM : ((|D| : ℤ) : WithBot ℤ) ≤ (M : WithBot ℤ) := by
        rw [hM_eq]
        rcases hπ with rfl | rfl
        · exact le_trans hle (le_max_left _ _)
        · exact le_trans hle (le_max_right _ _)
      exact WithBot.coe_le_coe.mp hleM
    · rintro ⟨hDle, hpar⟩
      have hle_max : ((|D| : ℤ) : WithBot ℤ) ≤ max (varpiPi g n 0) (varpiPi g n 1) := by
        rw [← hM_eq]; exact WithBot.coe_le_coe.mpr hDle
      rcases le_max_iff.mp hle_max with hle0 | hle1
      · refine ⟨0, Or.inl rfl, le_trans (WithBot.coe_le_coe.mpr (abs_nonneg _)) hle0, hle0, ?_⟩
        rwa [hpar_eq]
      · refine ⟨1, Or.inr rfl, le_trans (WithBot.coe_le_coe.mpr (abs_nonneg _)) hle1, hle1, ?_⟩
        rwa [hpar_eq]
  · -- Part (c): g even
    intro heven
    constructor
    · intro hsp
      obtain ⟨hv0, huniq⟩ := flip_a hg hsp
      have h0_eq : varpiPi g n 0 = ((sg g n : ℤ) : WithBot ℤ) := by
        have hne0 : (varpiSet g n 0).Nonempty := by
          obtain ⟨-, hvp⟩ := huniq _ hv0
          exact ⟨sg g n, _, hv0, by simp [cnum], hvp⟩
        obtain ⟨w0, hw0_eq, hw0_mem, hw0_max⟩ := varpiPi_eq_some hg hne0
        obtain ⟨ε, hv, -, rfl⟩ := hw0_mem
        have hvp := (huniq ε hv).2
        rw [hw0_eq, hvp]
      have h1_eq : varpiPi g n 1 = ⊥ := by
        apply varpiPi_eq_bot hg
        rintro ⟨w, ε, hv, hpar, -⟩
        have hε := (huniq ε hv).1
        rw [hε] at hpar
        simp [cnum] at hpar
      refine ⟨?_, ?_⟩
      · rw [hpart_a]
        ext D
        simp only [Set.mem_iUnion, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_setOf_eq,
          exists_prop]
        constructor
        · rintro ⟨π, hπ, -, hle, hpar⟩
          rcases hπ with rfl | rfl
          · rw [h0_eq, WithBot.coe_le_coe] at hle
            refine ⟨hle, ?_⟩
            simpa using hpar
          · rw [h1_eq] at hle
            exact absurd hle (not_le_of_gt (WithBot.bot_lt_coe |D|))
        · rintro ⟨hDle, hpar⟩
          refine ⟨0, Or.inl rfl, ?_, ?_, ?_⟩
          · rw [h0_eq, WithBot.coe_le_coe]; exact Nat.cast_nonneg _
          · rw [h0_eq, WithBot.coe_le_coe]; exact hDle
          · simpa using hpar
      · intro d k hd1 hd hnk
        rw [hnk, sg_special_val hg hd1 hd]
        have hg1 : (g - 1) % 2 = 1 := by omega
        rw [Nat.add_mod, Nat.mul_mod, hg1]; omega
    · intro hns
      have h0_ne : (varpiSet g n 0).Nonempty := by
        obtain ⟨hv, hc, hvp⟩ := valid_zero_seq hg n
        exact ⟨sg g n, _, hv, by simp [hc], hvp⟩
      obtain ⟨w0, hw0_eq, -, hw0_max⟩ := varpiPi_eq_some hg h0_ne
      have hw0_ge : (sg g n : ℤ) ≤ w0 := by
        obtain ⟨hv, hc, hvp⟩ := valid_zero_seq hg n
        exact hw0_max _ ⟨_, hv, by simp [hc], hvp⟩
      have h1_ne : (varpiSet g n 1).Nonempty := by
        obtain ⟨hv0, hc0, -⟩ := valid_zero_seq hg n
        obtain ⟨i, -, hv1, hpar1, -⟩ := flip_b hg hn hns _ hv0
        rw [hc0] at hpar1
        exact ⟨varpi g n _, _, hv1, by omega, rfl⟩
      obtain ⟨w1, hw1_eq, hw1_mem, -⟩ := varpiPi_eq_some hg h1_ne
      have hw1_nn : 0 ≤ w1 := by
        obtain ⟨ε, hv, -, rfl⟩ := hw1_mem
        exact varpi_nonneg_of_valid hg hv
      refine ⟨w0, w1, hw0_eq, hw1_eq, hw0_ge, hw1_nn, ?_⟩
      rw [hpart_a]
      ext D
      simp only [Set.mem_iUnion, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_setOf_eq,
        Set.mem_union, exists_prop]
      constructor
      · rintro ⟨π, hπ, -, hle, hpar⟩
        rcases hπ with rfl | rfl
        · left
          rw [hw0_eq, WithBot.coe_le_coe] at hle
          exact ⟨hle, by simpa using hpar⟩
        · right
          rw [hw1_eq, WithBot.coe_le_coe] at hle
          exact ⟨hle, by omega⟩
      · rintro (⟨hD, hpar⟩ | ⟨hD, hpar⟩)
        · refine ⟨0, Or.inl rfl, ?_, ?_, by simpa using hpar⟩
          · rw [hw0_eq, WithBot.coe_le_coe]; omega
          · rw [hw0_eq, WithBot.coe_le_coe]; exact hD
        · refine ⟨1, Or.inr rfl, ?_, ?_, by omega⟩
          · rw [hw1_eq, WithBot.coe_le_coe]; exact hw1_nn
          · rw [hw1_eq, WithBot.coe_le_coe]; exact hD

private lemma varpi_parity_of_valid {g : ℕ} (hg : 2 ≤ g) {n : ℕ} {ε : List ℕ}
    (hv : Valid g n ε) :
    (varpi g n ε - ((sg g n : ℤ) + ((g : ℤ) - 1) * cnum ε)) % 2 = 0 := by
  rcases ε with _ | ⟨c, es⟩
  · simp [Valid] at hv
  have hc : c = 0 := by simpa [Valid] using hv.1
  subst hc
  have hpar := (P_main hg n 0 es hv.2).2.2.2
  have hsum := tList_sum g (Nat.digits g n) 0 es hv.2
  unfold varpi cnum at *
  simp only [List.sum_cons, zero_add] at hpar ⊢
  rw [hsum] at hpar
  simp only [sg, Nat.cast_zero, sub_zero] at hpar
  exact hpar

/-- **Corollary `cor:g2-delta-0-1`** (D9, every `g ≥ 2` and every `n ≥ 1`). -/
theorem cor_g2_delta_0_1 (g : ℕ) (hg : 2 ≤ g) (n : ℕ) (hn : 1 ≤ n) :
    -- (i) difference 0
    ((∃ a ≤ n, sg g a = sg g (n - a)) ↔
      (g % 2 = 1 ∧ n % 2 = 0) ∨
      (g % 2 = 0 ∧ ¬ ∃ d k, 1 ≤ d ∧ d ≤ g - 1 ∧ n = (d + 1) * g ^ k - 1 ∧ (d + k) % 2 = 1)) ∧
    -- (ii) difference ±1
    ((∃ a ≤ n, |(sg g a : ℤ) - sg g (n - a)| = 1) ↔
      (g % 2 = 1 ∧ n % 2 = 1) ∨
      (g % 2 = 0 ∧ ¬ ∃ d k, 1 ≤ d ∧ d ≤ g - 1 ∧ n = (d + 1) * g ^ k - 1 ∧ (d + k) % 2 = 0)) := by
  obtain ⟨-, hb, hc⟩ := thm_g2_parity_interval g hg n hn
  have h0_iff : (∃ a ≤ n, sg g a = sg g (n - a)) ↔ (0 : ℤ) ∈ diffSet g n := by
    constructor
    · rintro ⟨a, ha, he⟩; exact ⟨a, ha, by omega⟩
    · rintro ⟨a, ha, he⟩; exact ⟨a, ha, by omega⟩
  have h1_iff : (∃ a ≤ n, |(sg g a : ℤ) - sg g (n - a)| = 1) ↔ (1 : ℤ) ∈ diffSet g n := by
    constructor
    · rintro ⟨a, ha, he⟩
      rcases abs_eq (show (0 : ℤ) ≤ 1 by omega) |>.mp he with h1 | h1
      · exact ⟨a, ha, h1⟩
      · refine ⟨n - a, by omega, ?_⟩
        rw [Nat.sub_sub_self ha]; omega
    · rintro ⟨a, ha, he⟩
      exact ⟨a, ha, by rw [he]; norm_num⟩
  rw [h0_iff, h1_iff]
  rcases Nat.mod_two_eq_zero_or_one g with heven | hodd
  · -- g even
    obtain ⟨hsp_case, hns_case⟩ := hc heven
    by_cases hsp : IsSpecial g n
    · obtain ⟨hdiff, hsg_par⟩ := hsp_case hsp
      obtain ⟨d0, k0, hd01, hd0, hnk0⟩ := hsp
      have hsg0 : sg g n % 2 = (d0 + k0) % 2 := hsg_par d0 k0 hd01 hd0 hnk0
      have hsg_pos : 1 ≤ sg g n := sg_pos_of_pos hg hn
      constructor
      · rw [hdiff]; simp only [Set.mem_setOf_eq, abs_zero, Nat.cast_nonneg, true_and]
        constructor
        · intro hpar
          right; refine ⟨heven, ?_⟩
          rintro ⟨d, k, hd1, hd, hnk, hdk⟩
          have := hsg_par d k hd1 hd hnk
          omega
        · rintro (⟨h1, -⟩ | ⟨-, hno⟩)
          · omega
          · have hdk : (d0 + k0) % 2 ≠ 1 := fun h => hno ⟨d0, k0, hd01, hd0, hnk0, h⟩
            omega
      · rw [hdiff]; simp only [Set.mem_setOf_eq, abs_one]
        constructor
        · rintro ⟨-, hpar⟩
          right; refine ⟨heven, ?_⟩
          rintro ⟨d, k, hd1, hd, hnk, hdk⟩
          have := hsg_par d k hd1 hd hnk
          omega
        · rintro (⟨h1, -⟩ | ⟨-, hno⟩)
          · omega
          · have hdk : (d0 + k0) % 2 ≠ 0 := fun h => hno ⟨d0, k0, hd01, hd0, hnk0, h⟩
            exact ⟨by omega, by omega⟩
    · obtain ⟨w0, w1, hw0_eq, hw1_eq, hw0_ge, hw1_nn, hdiff⟩ := hns_case hsp
      have hsg_pos : 1 ≤ sg g n := sg_pos_of_pos hg hn
      -- Key parity observation: w1 ≡ sg g n + 1 (mod 2), so if w1 is odd then w1 ≥ 1!
      have hw1_par : (w1 - ((sg g n : ℤ) + 1)) % 2 = 0 := by
        have hne1 : (varpiSet g n 1).Nonempty := by
          by_contra h
          rw [varpiPi_eq_bot hg h] at hw1_eq
          exact WithBot.bot_ne_coe hw1_eq
        obtain ⟨w1', hw1'_eq, hw1'_mem, -⟩ := varpiPi_eq_some hg hne1
        have hww : w1 = w1' := WithBot.coe_injective (hw1_eq.symm.trans hw1'_eq)
        subst hww
        obtain ⟨ε, hv, hpar, rfl⟩ := hw1'_mem
        have hvp := varpi_parity_of_valid hg hv
        have hc1 : cnum ε % 2 = 1 := by omega
        have : ((g : ℤ) - 1) * (cnum ε : ℤ) % 2 = 1 := by
          have hg1 : ((g : ℤ) - 1) % 2 = 1 := by omega
          have hce : (cnum ε : ℤ) % 2 = 1 := by omega
          rw [Int.mul_emod, hg1, hce]; norm_num
        omega
      have hno_sp : ∀ p, ¬ ∃ d k, 1 ≤ d ∧ d ≤ g - 1 ∧ n = (d + 1) * g ^ k - 1 ∧ (d + k) % 2 = p := by
        rintro p ⟨d, k, hd1, hd, hnk, -⟩
        exact hsp ⟨d, k, hd1, hd, hnk⟩
      constructor
      · constructor
        · intro _; exact Or.inr ⟨heven, hno_sp 1⟩
        · intro _
          rw [hdiff]
          rcases Nat.mod_two_eq_zero_or_one (sg g n) with hse | hso
          · left; refine ⟨?_, by omega⟩; simp; omega
          · right; refine ⟨?_, by omega⟩; simp; omega
      · constructor
        · intro _; exact Or.inr ⟨heven, hno_sp 0⟩
        · intro _
          rw [hdiff]
          rcases Nat.mod_two_eq_zero_or_one (sg g n) with hse | hso
          · right; refine ⟨?_, by omega⟩; simp; omega
          · left; refine ⟨?_, by omega⟩; simp; omega
  · -- g odd
    obtain ⟨M, -, hM_ge, hsg_pos, hdiff, hsg_mod⟩ := hb hodd
    constructor
    · rw [hdiff]; simp only [Set.mem_setOf_eq, abs_zero]
      constructor
      · rintro ⟨-, hpar⟩; left; exact ⟨hodd, by omega⟩
      · rintro (⟨-, hn2⟩ | ⟨h0, -⟩)
        · exact ⟨by omega, by omega⟩
        · omega
    · rw [hdiff]; simp only [Set.mem_setOf_eq, abs_one]
      constructor
      · rintro ⟨-, hpar⟩; left; exact ⟨hodd, by omega⟩
      · rintro (⟨-, hn2⟩ | ⟨h0, -⟩)
        · exact ⟨by omega, by omega⟩
        · omega

/-- **Theorem `thm:closed`(a)** (D9, model `M_0`, for all `g ≥ 2` and all `n : ℕ` including `n = 0`). -/
theorem thm_closed_a (g : ℕ) (hg : 2 ≤ g) (n : ℕ) :
    (g % 2 = 1 → (SolM0 g n = ∅ ↔ n % 2 = 1)) ∧
    (g % 2 = 0 → (SolM0 g n = ∅ ↔
      ∃ d k, 1 ≤ d ∧ d ≤ g - 1 ∧ n = (d + 1) * g ^ k - 1 ∧ (d + k) % 2 = 1)) :=
  closed_a g hg n

/-- Explicit `n = 0` verification for `thm:closed`(a): `(0, 0) ∈ SolM0 g 0`. -/
theorem closed_a_zero (g : ℕ) : (0, 0) ∈ SolM0 g 0 ∧ SolM0 g 0 ≠ ∅ := by
  have h : (0, 0) ∈ SolM0 g 0 := ⟨rfl, rfl⟩
  exact ⟨h, Set.ne_empty_iff_nonempty.mpr ⟨(0, 0), h⟩⟩

/-- Explicit `n = 0` verification for `thm:closed`(b) (model `M_1`): `Sol g (M1 g) 0 = ∅` for every
`g ≥ 2`, because `x + y = 0` forces `x = 0`, which is never a unit modulo `g`. -/
theorem closed_b_zero (g : ℕ) (_hg : 2 ≤ g) : Sol g (M1 g) 0 = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  rintro ⟨x, y⟩ ⟨hxy, -, hxX, -, -⟩
  simp only at hxy hxX
  have hx0 : x = 0 := by omega
  subst hx0
  simp only [M1, Nat.zero_mod, Set.mem_setOf_eq] at hxX
  have : Nat.Coprime 0 g := hxX.2.2
  rw [Nat.coprime_zero_left] at this
  omega

/-- **Theorem `thm:closed`(b)** (D9, model `M_1`, unified across all `g ≥ 2` and all `n : ℕ`
including `n = 0`). -/
theorem thm_closed_b (g : ℕ) (hg : 2 ≤ g) :
    (g % 2 = 0 →
      (∀ n, LocAdm g (M1 g) n ↔ Nat.Coprime n (g - 1)) ∧
      (∀ n d K, 1 ≤ d → d ≤ g - 1 → (d + K) % 2 = 1 → (n = d * g ^ K ∨ n = (d + 1) * g ^ K - 1) →
        LocAdm g (M1 g) n → Sol g (M1 g) n = ∅) ∧
      (∀ n, g ^ 8 ≤ n → LocAdm g (M1 g) n → Sol g (M1 g) n = ∅ →
        ∃ d K, 1 ≤ d ∧ d ≤ g - 1 ∧ (d + K) % 2 = 1 ∧ (n = d * g ^ K ∨ n = (d + 1) * g ^ K - 1))) ∧
    (g % 4 = 3 →
      (∀ n, LocAdm g (M1 g) n ↔ n % 2 = 0 ∧ Nat.Coprime (n / 2) ((g - 1) / 2)) ∧
      (∀ n d K, 1 ≤ d → d ≤ g - 1 → d % 2 = 0 → K % 2 = (d / 2) % 2 →
        (n = d * g ^ K ∨ n = (d + 1) * g ^ K - 1) → LocAdm g (M1 g) n → Sol g (M1 g) n = ∅) ∧
      (∀ n, g ^ 8 ≤ n → LocAdm g (M1 g) n → Sol g (M1 g) n = ∅ →
        ∃ d K, 1 ≤ d ∧ d ≤ g - 1 ∧ d % 2 = 0 ∧ K % 2 = (d / 2) % 2 ∧
          (n = d * g ^ K ∨ n = (d + 1) * g ^ K - 1))) ∧
    (g % 4 = 1 →
      (∀ n, LocAdm g (M1 g) n ↔ n % 2 = 0 ∧ Nat.Coprime (n / 2) ((g - 1) / 2)) ∧
      (∀ n, g ^ 8 ≤ n → LocAdm g (M1 g) n → (Sol g (M1 g) n).Nonempty)) ∧
    Sol g (M1 g) 0 = ∅ := by
  refine ⟨fun h => closed_b_even g hg h, fun h => closed_b_odd3 g (by omega) h,
    fun h => closed_b_odd1 g (by omega) h, closed_b_zero g hg⟩

end D9EveryN
end DigitSums

#print axioms DigitSums.D9EveryN.thm_g2_parity_interval
#print axioms DigitSums.D9EveryN.cor_g2_delta_0_1
#print axioms DigitSums.D9EveryN.thm_closed_a
#print axioms DigitSums.D9EveryN.closed_a_zero
#print axioms DigitSums.D9EveryN.thm_closed_b
#print axioms DigitSums.D9EveryN.closed_b_zero
