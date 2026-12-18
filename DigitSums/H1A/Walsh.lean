import Mathlib
import DigitSums.H1A.Spec
import DigitSums.H1A.InternalSpecs
namespace D40cWalsh

open Finset DigitSums.H1A.Spec DigitSums.H1A.InternalSpecs
open scoped BigOperators Classical

noncomputable section

/-!
# Unconditional Proof of `DigitSums.H1A.InternalSpecs.lem_walsh`

Disjoint-window carry-isolation proof of `lem:walsh` (H1 Appendix A) with explicit
primitive-recursive parameters `g(s) = s + 1` and `b(s) = 2 * s + 5`.

Provides both:
- `lem_walsh_effective` (explicit computable constants for use in `H1Descent.lean`)
- `lem_walsh_proved : DigitSums.H1A.InternalSpecs.lem_walsh` (unconditional L1 theorem)
-/

lemma testBit_comp (a w cl V Hh t : ℕ) (hcl : cl < 2 ^ a) (hV : V < 2 ^ w) :
    (2 ^ a * (2 ^ w * Hh + V) + cl).testBit t =
      if t < a then cl.testBit t
      else if t < a + w then V.testBit (t - a)
      else Hh.testBit (t - a - w) := by
  rw [Nat.testBit_two_pow_mul_add _ hcl]
  by_cases h1 : t < a
  · simp [h1]
  · simp only [h1, if_false]
    rw [Nat.testBit_two_pow_mul_add _ hV]
    by_cases h2 : t < a + w
    · have : t - a < w := by omega
      simp [this, h2]
    · have : ¬ (t - a < w) := by omega
      simp only [this, h2, if_false]

lemma testBit_addpow (e V u : ℕ) (hV : V < 2 ^ (e + 1)) :
    (V + 2 ^ e).testBit u =
      if u = e then !V.testBit u
      else if u = e + 1 ∧ 2 ^ e ≤ V then !V.testBit u
      else V.testBit u := by
  have hhi : ∀ W : ℕ, W < 2 ^ (e + 2) → ∀ u, e + 2 ≤ u → W.testBit u = false := fun W hW u hu =>
    Nat.testBit_lt_two_pow (lt_of_lt_of_le hW (Nat.pow_le_pow_right (by norm_num) hu))
  by_cases hlt : V < 2 ^ e
  · have hVe : V.testBit e = false := Nat.testBit_lt_two_pow hlt
    have h1 : (V + 2 ^ e) < 2 ^ (e + 1) := by rw [pow_succ]; omega
    rw [add_comm]
    rcases lt_trichotomy u e with hu | hu | hu
    · rw [Nat.testBit_two_pow_add_gt hu]
      simp [hu.ne, hu.ne', show ¬ (u = e + 1) by omega]
    · subst hu
      rw [Nat.testBit_two_pow_add_eq]
      simp
    · have hv1 : V.testBit u = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by norm_num) hu.le))
      have hv2 : (2 ^ e + V).testBit u = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (by rw [add_comm]; exact h1)
          (Nat.pow_le_pow_right (by norm_num) (by omega)))
      rw [hv1, hv2]
      simp [hu.ne', show ¬ (2 ^ e ≤ V) by omega]
  · push_neg at hlt
    obtain ⟨V0, hV0⟩ := Nat.exists_eq_add_of_le hlt
    have hV0lt : V0 < 2 ^ e := by rw [pow_succ] at hV; omega
    have hVe : V0.testBit e = false := Nat.testBit_lt_two_pow hV0lt
    have hsum : V + 2 ^ e = 2 ^ (e + 1) + V0 := by rw [hV0, pow_succ]; omega
    rw [hsum, hV0]
    rcases lt_trichotomy u e with hu | hu | hu
    · rw [Nat.testBit_two_pow_add_gt (by omega), Nat.testBit_two_pow_add_gt hu]
      simp [hu.ne, show ¬ (u = e + 1) by omega]
    · subst hu
      rw [Nat.testBit_two_pow_add_gt (by omega), Nat.testBit_two_pow_add_eq]
      simp [hVe]
    · rcases Nat.lt_or_ge u (e + 2) with hu2 | hu2
      · have hu1 : u = e + 1 := by omega
        subst hu1
        have h3 : (2 ^ e + V0).testBit (e + 1) = false := by
          apply Nat.testBit_lt_two_pow
          rw [pow_succ]; omega
        have h5 : V0.testBit (e + 1) = false :=
          Nat.testBit_lt_two_pow (by rw [pow_succ]; omega)
        rw [Nat.testBit_two_pow_add_eq, h3]
        simp [h5]
      · have h3 : (2 ^ e + V0).testBit u = false := by
          apply Nat.testBit_lt_two_pow
          refine lt_of_lt_of_le ?_ (Nat.pow_le_pow_right (by norm_num) hu2)
          rw [pow_succ, pow_succ]; omega
        have h4 : (2 ^ (e + 1) + V0).testBit u = false := by
          apply Nat.testBit_lt_two_pow
          refine lt_of_lt_of_le ?_ (Nat.pow_le_pow_right (by norm_num) hu2)
          rw [pow_succ, pow_succ]; omega
        rw [h3, h4]
        simp [show u ≠ e by omega, show u ≠ e + 1 by omega]

lemma testBit_flip (a e cl V Hh t : ℕ) (hcl : cl < 2 ^ a) (hV : V < 2 ^ (e + 1)) :
    (2 ^ a * (2 ^ (e + 2) * Hh + (V + 2 ^ e)) + cl).testBit t =
      if t = a + e then !(2 ^ a * (2 ^ (e + 2) * Hh + V) + cl).testBit t
      else if t = a + e + 1 ∧ 2 ^ e ≤ V then !(2 ^ a * (2 ^ (e + 2) * Hh + V) + cl).testBit t
      else (2 ^ a * (2 ^ (e + 2) * Hh + V) + cl).testBit t := by
  have hV' : V + 2 ^ e < 2 ^ (e + 2) := by rw [pow_succ, pow_succ] at *; omega
  have hV2 : V < 2 ^ (e + 2) := by omega
  rw [testBit_comp a (e + 2) cl _ Hh t hcl hV', testBit_comp a (e + 2) cl V Hh t hcl hV2]
  by_cases h1 : t < a
  · simp [h1, show t ≠ a + e by omega, show ¬ (t = a + e + 1) by omega]
  · by_cases h2 : t < a + (e + 2)
    · simp only [h1, h2, if_false, if_true]
      rw [testBit_addpow e V (t - a) hV]
      by_cases h3 : t = a + e
      · have : t - a = e := by omega
        simp [h3, this]
      · by_cases h4 : t = a + e + 1
        · subst h4
          have h5 : a + e + 1 - a = e + 1 := by omega
          simp [h5]
        · have : t - a ≠ e := by omega
          have : t - a ≠ e + 1 := by omega
          simp [h3, h4, *]
    · simp only [h1, h2, if_false]
      simp [show t ≠ a + e by omega, show ¬ (t = a + e + 1) by omega]

lemma decomp_nat (a w X : ℕ) :
    X = 2 ^ a * (2 ^ w * (X / 2 ^ (a + w)) + (X / 2 ^ a) % 2 ^ w) + X % 2 ^ a := by
  have h1 := Nat.div_add_mod X (2 ^ a)
  have key := (Nat.div_add_mod (X / 2 ^ a) (2 ^ w)).symm
  have h3 : X / 2 ^ (a + w) = (X / 2 ^ a) / 2 ^ w := by
    rw [pow_add, Nat.div_div_eq_div_mul]
  rw [h3, ← key]
  exact h1.symm

lemma vertex_struct {s a e G : ℕ} (hG : s + 1 < G) (hGe : (s + 1) * G < 2 ^ e)
    (X : ℕ) (H : Fin s → ℕ)
    (hX : (X / 2 ^ a) % 2 ^ (e + 2) + s * G = 2 ^ e)
    (hH : ∀ i, (H i / 2 ^ a) % 2 ^ (e + 2) = G) (ω : Fin s → Bool) :
    ∃ cl V Hh : ℕ, cl < 2 ^ a ∧ V < 2 ^ (e + 1) ∧ (2 ^ e ≤ V ↔ ∀ i, ω i = true) ∧
      X + ∑ i, (if ω i then H i else 0) = 2 ^ a * (2 ^ (e + 2) * Hh + V) + cl := by
  obtain ⟨lo, hlo⟩ : ∃ lo : ℕ → ℕ, lo = fun x => x % 2 ^ a := ⟨_, rfl⟩
  obtain ⟨md, hmd⟩ : ∃ md : ℕ → ℕ, md = fun x => (x / 2 ^ a) % 2 ^ (e + 2) := ⟨_, rfl⟩
  obtain ⟨hi, hhi⟩ : ∃ hi : ℕ → ℕ, hi = fun x => x / 2 ^ (a + (e + 2)) := ⟨_, rfl⟩
  have hdec : ∀ x, x = 2 ^ a * (2 ^ (e + 2) * hi x + md x) + lo x := by
    intro x; subst hlo hmd hhi; exact decomp_nat a (e + 2) x
  have hlo_lt : ∀ x, lo x < 2 ^ a := by
    intro x; subst hlo; exact Nat.mod_lt _ (by positivity)
  have hmdX : md X + s * G = 2 ^ e := by subst hmd; exact hX
  have hmdH : ∀ i, md (H i) = G := by intro i; subst hmd; exact hH i
  have hApos : 0 < 2 ^ a := by positivity
  have hterm : ∀ i, (if ω i then H i else 0) =
      2 ^ a * (2 ^ (e + 2) * (if ω i then hi (H i) else 0) + (if ω i then md (H i) else 0)) +
        (if ω i then lo (H i) else 0) := by
    intro i
    by_cases h : ω i
    · simp only [h, ite_true]; exact hdec _
    · simp [h]
  have hsum : ∑ i, (if ω i then H i else 0) =
      2 ^ a * (2 ^ (e + 2) * ∑ i, (if ω i then hi (H i) else 0) +
        ∑ i, (if ω i then md (H i) else 0)) + ∑ i, (if ω i then lo (H i) else 0) := by
    rw [Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_add_distrib, ← Finset.mul_sum]
  have hX' := hdec X
  have hsumG : ∑ i : Fin s, (if ω i then md (H i) else 0) =
      (Finset.univ.filter (fun i : Fin s => ω i = true)).card * G := by
    have : ∀ i : Fin s, (if ω i then md (H i) else 0) = if ω i then G else 0 := by
      intro i; simp [hmdH]
    rw [Finset.sum_congr rfl (fun i _ => this i), ← Finset.sum_filter]
    simp
  set k : ℕ := (Finset.univ.filter (fun i : Fin s => ω i = true)).card with hk
  have hk_le : k ≤ s := by
    calc k ≤ (Finset.univ : Finset (Fin s)).card := Finset.card_filter_le _ _
      _ = s := by simp
  have hk_iff : k = s ↔ ∀ i, ω i = true := by
    rw [hk]
    constructor
    · intro h
      have h' : (Finset.univ.filter (fun i : Fin s => ω i = true)).card =
          (Finset.univ : Finset (Fin s)).card := by simpa using h
      have := Finset.card_filter_eq_iff.mp h'
      intro i; exact this i (Finset.mem_univ i)
    · intro h
      have : (Finset.univ.filter (fun i : Fin s => ω i = true)) = Finset.univ := by
        ext i; simp [h i]
      rw [this]; simp
  -- carry bound
  have hLsum : ∑ i : Fin s, (if ω i then lo (H i) else 0) + s ≤ s * 2 ^ a := by
    calc ∑ i : Fin s, (if ω i then lo (H i) else 0) + s
        = ∑ i : Fin s, ((if ω i then lo (H i) else 0) + 1) := by simp [Finset.sum_add_distrib]
      _ ≤ ∑ _i : Fin s, 2 ^ a := by
          apply Finset.sum_le_sum; intro i _
          by_cases h : ω i
          · simp only [h, ite_true]; exact hlo_lt _
          · simp [h]; exact hApos
      _ = s * 2 ^ a := by simp
  have hLlt : lo X + ∑ i : Fin s, (if ω i then lo (H i) else 0) < (s + 1) * 2 ^ a := by
    have := hlo_lt X
    nlinarith
  obtain ⟨L, hL⟩ : ∃ L : ℕ, L = lo X + ∑ i : Fin s, (if ω i then lo (H i) else 0) := ⟨_, rfl⟩
  rw [← hL] at hLlt
  have hcin : L / 2 ^ a ≤ s := by
    have := (Nat.div_lt_iff_lt_mul hApos).mpr hLlt
    omega
  have hLdm := Nat.div_add_mod L (2 ^ a)
  refine ⟨L % 2 ^ a, L / 2 ^ a + (md X + k * G),
    hi X + ∑ i, (if ω i then hi (H i) else 0), Nat.mod_lt _ hApos, ?_, ?_, ?_⟩
  · have hmul : (k + 1) * G = k * G + G := by ring
    have hsG : s * G ≤ s * G := le_refl _
    have hs2 : s < 2 ^ e := by nlinarith
    have hkG : k * G ≤ s * G := Nat.mul_le_mul_right G hk_le
    rw [pow_succ]; omega
  · rw [← hk_iff]
    constructor
    · intro hV
      by_contra hne
      have hlt : k < s := lt_of_le_of_ne hk_le hne
      have hks : (k + 1) * G ≤ s * G := Nat.mul_le_mul_right G hlt
      have hmul : (k + 1) * G = k * G + G := by ring
      omega
    · intro hks
      have : k * G = s * G := by rw [hks]
      rw [this]
      linarith [hmdX, Nat.zero_le (L / 2 ^ a)]
  · rw [hsumG] at hsum
    have hR : X + ∑ i, (if ω i then H i else 0) =
        2 ^ a * (2 ^ (e + 2) * (hi X + ∑ i, (if ω i then hi (H i) else 0)) +
          (md X + ∑ i, (if ω i then md (H i) else 0))) + L := by
      rw [hsum, hsumG, hL]
      nlinarith [hX']
    rw [hR]
    nlinarith [hLdm]

/-- Explicit window parameters for cyclic `U^s` Walsh decay (`s ≥ 2`). -/
def walshG (s : ℕ) : ℕ := s + 1
def walshB (s : ℕ) : ℕ := 2 * s + 5

/-- Explicit decay exponent `c(s)` and prefactor `C(s)` for `lem:walsh`. -/
def walshProb (s : ℕ) : ℝ :=
  (2 : ℝ) / (2 : ℝ) ^ (walshB s * (s + 1))

def walshC (s : ℕ) : ℝ :=
  Real.exp (walshProb s / (2 : ℝ) ^ s)

def walshDecay (s : ℕ) : ℝ :=
  walshProb s / ((walshB s : ℝ) * (2 : ℝ) ^ s)

/-- Extract the `b`-bit slice `[a, a + b)` of `m : ℕ`. -/
def bitSlice (a b m : ℕ) : ℕ := (m / 2 ^ a) % 2 ^ b

/-- Extract the `b`-bit slice of a cyclic residue `x : ZMod (2 ^ n)`. -/
def zmodSlice {n : ℕ} (a b : ℕ) (x : ZMod (2 ^ n)) : ℕ :=
  bitSlice a b (ZMod.val x)

lemma conjBy_walshChar {n : ℕ} (k : ℕ) (S x : Word n) :
    conjBy k (walshChar S x) = walshChar S x := by
  unfold conjBy walshChar
  split_ifs <;> simp

lemma norm_walshChar {n : ℕ} (S x : Word n) : ‖walshChar S x‖ = 1 := by
  unfold walshChar
  split_ifs <;> simp

/-- Cube product of a Walsh character on `Z / 2^n Z` at base `x` and steps `h`. -/
def walshCubeProd (n s : ℕ) (S : Word n)
    (p : ZMod (2 ^ n) × (Fin s → ZMod (2 ^ n))) : ℂ :=
  ∏ ω : Fin s → Bool,
    walshChar S (bits n (ZMod.val (p.1 + ∑ i : Fin s, if ω i then p.2 i else 0)))

lemma norm_walshCubeProd (n s : ℕ) (S : Word n)
    (p : ZMod (2 ^ n) × (Fin s → ZMod (2 ^ n))) :
    ‖walshCubeProd n s S p‖ = 1 := by
  unfold walshCubeProd
  rw [norm_prod]
  simp [norm_walshChar]

lemma val_vertex {n s : ℕ} (q : ZMod (2 ^ n)) (h : Fin s → ZMod (2 ^ n)) (ω : Fin s → Bool)
    (c : ℕ) :
    ZMod.val (q + ∑ i : Fin s, if ω i then h i else 0) =
      (ZMod.val q + ∑ i : Fin s, (if ω i then ZMod.val (h i) else 0)) % 2 ^ n ∧
    ZMod.val (q + ((2 ^ c : ℕ) : ZMod (2 ^ n)) + ∑ i : Fin s, if ω i then h i else 0) =
      (ZMod.val q + ∑ i : Fin s, (if ω i then ZMod.val (h i) else 0) + 2 ^ c) % 2 ^ n := by
  have h1 : q + ∑ i : Fin s, (if ω i then h i else 0) =
      ((ZMod.val q + ∑ i : Fin s, (if ω i then ZMod.val (h i) else 0) : ℕ) : ZMod (2 ^ n)) := by
    rw [Nat.cast_add, Nat.cast_sum, ZMod.natCast_zmod_val]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    by_cases hω : ω i <;> simp [hω, ZMod.natCast_zmod_val]
  have h2 : q + ((2 ^ c : ℕ) : ZMod (2 ^ n)) + ∑ i : Fin s, (if ω i then h i else 0) =
      ((ZMod.val q + ∑ i : Fin s, (if ω i then ZMod.val (h i) else 0) + 2 ^ c : ℕ) :
        ZMod (2 ^ n)) := by
    rw [add_right_comm, h1, Nat.cast_add (ZMod.val q + _) (2 ^ c)]
  refine ⟨?_, ?_⟩
  · rw [h1, ZMod.val_natCast]
  · rw [h2, ZMod.val_natCast]

lemma bits_flip {n a e : ℕ} (R cl V Hh : ℕ) (hcl : cl < 2 ^ a) (hV : V < 2 ^ (e + 1))
    (hR : R = 2 ^ a * (2 ^ (e + 2) * Hh + V) + cl) (full : Prop) [Decidable full]
    (hfull : 2 ^ e ≤ V ↔ full) (t : Fin n) :
    bits n ((R + 2 ^ (a + e)) % 2 ^ n) t =
      bits n (R % 2 ^ n) t + (if t.val = a + e then (1 : ZMod 2) else 0) +
        (if t.val = a + e + 1 ∧ full then (1 : ZMod 2) else 0) := by
  have hR' : R + 2 ^ (a + e) = 2 ^ a * (2 ^ (e + 2) * Hh + (V + 2 ^ e)) + cl := by
    rw [hR, pow_add]; ring
  unfold bits
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, hR', testBit_flip a e cl V Hh t.val hcl hV,
    ← hR]
  simp only [t.isLt, decide_true, Bool.true_and]
  by_cases h1 : t.val = a + e
  · have h3 : ¬ (t.val = a + e + 1 ∧ full) := by omega
    rw [if_pos h1, if_pos h1, if_neg h3]
    generalize R.testBit t.val = bb
    cases bb <;> decide
  · by_cases h2 : t.val = a + e + 1 ∧ 2 ^ e ≤ V
    · have h2' : t.val = a + e + 1 ∧ full := ⟨h2.1, hfull.mp h2.2⟩
      rw [if_neg h1, if_pos h2, if_neg h1, if_pos h2']
      generalize R.testBit t.val = bb
      cases bb <;> decide
    · have h2' : ¬ (t.val = a + e + 1 ∧ full) := fun h => h2 ⟨h.1, hfull.mpr h.2⟩
      rw [if_neg h1, if_neg h2, if_neg h1, if_neg h2']
      generalize R.testBit t.val = bb
      cases bb <;> decide

lemma chi_add (u v : ZMod 2) :
    (if u + v = 0 then (1 : ℂ) else -1) =
      (if u = 0 then (1 : ℂ) else -1) * (if v = 0 then (1 : ℂ) else -1) := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have h1 : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
  by_cases hu : u = 0
  · by_cases hv : v = 0
    · simp [hu, hv]
    · simp [hu, hv]
  · by_cases hv : v = 0
    · simp [hu, hv]
    · rw [h1 u hu, h1 v hv]; simp [h11, h10]

lemma cube_flip {n s a e G : ℕ} (hs : 1 ≤ s) (hG : s + 1 < G) (hGe : (s + 1) * G < 2 ^ e)
    (hab : a + e + 2 ≤ n) (S : Word n) (hS : S ⟨a + e + 1, by omega⟩ ≠ 0)
    (q : ZMod (2 ^ n)) (h : Fin s → ZMod (2 ^ n))
    (hq : zmodSlice a (e + 2) q + s * G = 2 ^ e) (hh : ∀ i, zmodSlice a (e + 2) (h i) = G) :
    walshCubeProd n s S (q + ((2 ^ (a + e) : ℕ) : ZMod (2 ^ n)), h) =
      - walshCubeProd n s S (q, h) := by
  have hvert : ∀ ω : Fin s → Bool,
      walshChar S (bits n (ZMod.val (q + ((2 ^ (a + e) : ℕ) : ZMod (2 ^ n)) +
          ∑ i, if ω i then h i else 0))) =
      walshChar S (bits n (ZMod.val (q + ∑ i, if ω i then h i else 0))) *
        (if S ⟨a + e, by omega⟩ = 0 then (1 : ℂ) else -1) *
        (if (if ∀ i, ω i = true then S ⟨a + e + 1, by omega⟩ else 0) = 0
          then (1 : ℂ) else -1) := by
    intro ω
    obtain ⟨cl, V, Hh, hcl, hV, hfull, hR⟩ :=
      vertex_struct hG hGe (ZMod.val q) (fun i => ZMod.val (h i)) hq (fun i => hh i) ω
    obtain ⟨hv0, hv1⟩ := val_vertex q h ω (a + e)
    rw [hv0, hv1]
    have hdot : dotF2 S (bits n ((ZMod.val q + ∑ i : Fin s, (if ω i then ZMod.val (h i) else 0)
          + 2 ^ (a + e)) % 2 ^ n)) =
        dotF2 S (bits n ((ZMod.val q + ∑ i : Fin s, (if ω i then ZMod.val (h i) else 0))
          % 2 ^ n)) + S ⟨a + e, by omega⟩ +
          (if ∀ i, ω i = true then S ⟨a + e + 1, by omega⟩ else 0) := by
      unfold dotF2
      have hterm : ∀ t : Fin n,
          S t * bits n ((ZMod.val q + ∑ i : Fin s, (if ω i then ZMod.val (h i) else 0)
            + 2 ^ (a + e)) % 2 ^ n) t =
          S t * bits n ((ZMod.val q + ∑ i : Fin s, (if ω i then ZMod.val (h i) else 0))
            % 2 ^ n) t +
          S t * (if t.val = a + e then (1 : ZMod 2) else 0) +
          S t * (if t.val = a + e + 1 ∧ (∀ i, ω i = true) then (1 : ZMod 2) else 0) := by
        intro t
        rw [bits_flip _ cl V Hh hcl hV hR (∀ i, ω i = true) hfull t]
        ring
      rw [Finset.sum_congr rfl (fun t _ => hterm t), Finset.sum_add_distrib,
        Finset.sum_add_distrib]
      have hs1 : ∑ t : Fin n, S t * (if t.val = a + e then (1 : ZMod 2) else 0) =
          S ⟨a + e, by omega⟩ := by
        rw [Finset.sum_eq_single ⟨a + e, by omega⟩]
        · simp
        · intro j _ hne
          have : j.val ≠ a + e := fun hh => hne (Fin.ext hh)
          simp [this]
        · intro hh; exact absurd (Finset.mem_univ _) hh
      have hs2 : ∑ t : Fin n,
          S t * (if t.val = a + e + 1 ∧ (∀ i, ω i = true) then (1 : ZMod 2) else 0) =
          (if ∀ i, ω i = true then S ⟨a + e + 1, by omega⟩ else 0) := by
        by_cases hall : ∀ i, ω i = true
        · simp only [hall, and_true, ite_true]
          rw [Finset.sum_eq_single ⟨a + e + 1, by omega⟩]
          · simp
          · intro j _ hne
            have : j.val ≠ a + e + 1 := fun hh => hne (Fin.ext hh)
            simp [this]
          · intro hh; exact absurd (Finset.mem_univ _) hh
        · simp [hall]
      rw [hs1, hs2]
    unfold walshChar
    rw [hdot, chi_add, chi_add]
  unfold walshCubeProd
  dsimp only
  rw [Finset.prod_congr rfl (fun ω _ => hvert ω), Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  have hconst : (∏ _ω : Fin s → Bool,
      if S ⟨a + e, by omega⟩ = 0 then (1 : ℂ) else -1) = 1 := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin]
    have heven : Even (2 ^ s) := by
      exact Nat.even_pow.mpr ⟨even_two, by omega⟩
    split_ifs
    · simp
    · exact heven.neg_one_pow
  have hall : (∏ ω : Fin s → Bool,
      if (if ∀ i, ω i = true then S ⟨a + e + 1, by omega⟩ else 0) = 0 then (1 : ℂ) else -1) =
      -1 := by
    rw [Finset.prod_eq_single (fun _ : Fin s => true)]
    · simp [hS]
    · intro ω _ hne
      have : ¬ ∀ i, ω i = true := fun hh => hne (funext hh)
      simp [this]
    · intro hh; exact absurd (Finset.mem_univ _) hh
  rw [hconst, hall]
  ring

lemma md_comp (a w lo m hi : ℕ) (hlo : lo < 2 ^ a) (hm : m < 2 ^ w) :
    ((2 ^ a * (2 ^ w * hi + m) + lo) / 2 ^ a) % 2 ^ w = m := by
  have h1 : (2 ^ a * (2 ^ w * hi + m) + lo) / 2 ^ a = 2 ^ w * hi + m := by
    rw [Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hlo, add_zero]
  rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt hm]

lemma bitSlice_eq_of_bits (a b x y : ℕ) (h : ∀ j, j < b → x.testBit (j + a) = y.testBit (j + a)) :
    bitSlice a b x = bitSlice a b y := by
  unfold bitSlice
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow,
    Nat.testBit_div_two_pow]
  by_cases hj : j < b
  · simp [hj, h j hj]
  · simp [hj]

lemma bitSlice_comp_other {a w lo hi m m' a' b : ℕ} (hlo : lo < 2 ^ a) (hm : m < 2 ^ w)
    (hm' : m' < 2 ^ w) (hd : a' + b ≤ a ∨ a + w ≤ a') :
    bitSlice a' b (2 ^ a * (2 ^ w * hi + m) + lo) =
      bitSlice a' b (2 ^ a * (2 ^ w * hi + m') + lo) := by
  apply bitSlice_eq_of_bits
  intro j hj
  rw [testBit_comp a w lo m hi _ hlo hm, testBit_comp a w lo m' hi _ hlo hm']
  rcases hd with hd | hd
  · have : j + a' < a := by omega
    simp [this]
  · have h1 : ¬ (j + a' < a) := by omega
    have h2 : ¬ (j + a' < a + w) := by omega
    simp [h1, h2]

lemma zmodSlice_natCast {n a b : ℕ} (hab : a + b ≤ n) (N : ℕ) :
    zmodSlice a b ((N : ℕ) : ZMod (2 ^ n)) = bitSlice a b N := by
  unfold zmodSlice
  rw [ZMod.val_natCast]
  apply bitSlice_eq_of_bits
  intro j hj
  rw [Nat.testBit_mod_two_pow]
  have : j + a < n := by omega
  simp [this]

lemma zmod_add_cast {n : ℕ} (x : ZMod (2 ^ n)) (c : ℕ) :
    x + ((c : ℕ) : ZMod (2 ^ n)) = ((ZMod.val x + c : ℕ) : ZMod (2 ^ n)) := by
  rw [Nat.cast_add, ZMod.natCast_zmod_val]

lemma zmod_sub_cast {n : ℕ} (x : ZMod (2 ^ n)) (c : ℕ) (hc : c ≤ ZMod.val x) :
    x - ((c : ℕ) : ZMod (2 ^ n)) = ((ZMod.val x - c : ℕ) : ZMod (2 ^ n)) := by
  rw [Nat.cast_sub hc, ZMod.natCast_zmod_val]

lemma exists_comp {n : ℕ} (a w : ℕ) (x : ZMod (2 ^ n)) :
    ∃ hi lo md : ℕ, lo < 2 ^ a ∧ md < 2 ^ w ∧
      ZMod.val x = 2 ^ a * (2 ^ w * hi + md) + lo ∧ zmodSlice a w x = md := by
  refine ⟨ZMod.val x / 2 ^ (a + w), ZMod.val x % 2 ^ a, zmodSlice a w x,
    Nat.mod_lt _ (by positivity), Nat.mod_lt _ (by positivity), ?_, rfl⟩
  have := decomp_nat a w (ZMod.val x)
  unfold zmodSlice bitSlice
  exact this

/-- Slice behaviour of adding `2^(a+e)` when the slice is below `2^e`. -/
lemma tog_add_facts {n a e : ℕ} (hab : a + e + 2 ≤ n) (x : ZMod (2 ^ n))
    (hmd : zmodSlice a (e + 2) x + 2 ^ e < 2 ^ (e + 2)) :
    zmodSlice a (e + 2) (x + ((2 ^ (a + e) : ℕ) : ZMod (2 ^ n))) =
        zmodSlice a (e + 2) x + 2 ^ e ∧
      ∀ a' b, (a' + b ≤ a ∨ a + (e + 2) ≤ a') → a' + b ≤ n →
        zmodSlice a' b (x + ((2 ^ (a + e) : ℕ) : ZMod (2 ^ n))) = zmodSlice a' b x := by
  obtain ⟨hi, lo, md, hlo, hm, hdec, hmdef⟩ := exists_comp a (e + 2) x
  rw [hmdef] at hmd ⊢
  have hm' : md + 2 ^ e < 2 ^ (e + 2) := hmd
  have hXe : ZMod.val x + 2 ^ (a + e) = 2 ^ a * (2 ^ (e + 2) * hi + (md + 2 ^ e)) + lo := by
    rw [hdec, pow_add 2 a e]; ring
  rw [zmod_add_cast]
  refine ⟨?_, ?_⟩
  · rw [zmodSlice_natCast (by omega), hXe]
    exact md_comp a (e + 2) _ _ _ hlo hm'
  · intro a' b hd hb
    rw [zmodSlice_natCast hb, hXe]
    unfold zmodSlice
    rw [hdec]
    exact bitSlice_comp_other hlo hm' hm hd

/-- Slice behaviour of subtracting `2^(a+e)` when the slice is at least `2^e`. -/
lemma tog_sub_facts {n a e : ℕ} (hab : a + e + 2 ≤ n) (x : ZMod (2 ^ n))
    (hmd : 2 ^ e ≤ zmodSlice a (e + 2) x) :
    zmodSlice a (e + 2) (x - ((2 ^ (a + e) : ℕ) : ZMod (2 ^ n))) =
        zmodSlice a (e + 2) x - 2 ^ e ∧
      ∀ a' b, (a' + b ≤ a ∨ a + (e + 2) ≤ a') → a' + b ≤ n →
        zmodSlice a' b (x - ((2 ^ (a + e) : ℕ) : ZMod (2 ^ n))) = zmodSlice a' b x := by
  obtain ⟨hi, lo, md, hlo, hm, hdec, hmdef⟩ := exists_comp a (e + 2) x
  rw [hmdef] at hmd ⊢
  obtain ⟨m', hm'⟩ := Nat.exists_eq_add_of_le hmd
  have hm'lt : m' < 2 ^ (e + 2) :=
    lt_of_le_of_lt ((Nat.le_add_left m' (2 ^ e)).trans_eq hm'.symm) hm
  have hXe : ZMod.val x = (2 ^ a * (2 ^ (e + 2) * hi + m') + lo) + 2 ^ (a + e) := by
    rw [hdec, hm', pow_add 2 a e]; ring
  have hc : 2 ^ (a + e) ≤ ZMod.val x := by omega
  rw [zmod_sub_cast x _ hc]
  have hsub : ZMod.val x - 2 ^ (a + e) = 2 ^ a * (2 ^ (e + 2) * hi + m') + lo := by omega
  refine ⟨?_, ?_⟩
  · rw [zmodSlice_natCast (by omega), hsub]
    unfold bitSlice
    rw [md_comp a (e + 2) _ _ _ hlo hm'lt]
    omega
  · intro a' b hd hb
    rw [zmodSlice_natCast hb, hsub]
    unfold zmodSlice
    rw [hdec]
    exact bitSlice_comp_other hlo hm'lt hm hd

/-- Good window predicate with generic parameters. -/
def goodAtG {n : ℕ} (s a e G : ℕ) (p : ZMod (2 ^ n) × (Fin s → ZMod (2 ^ n))) : Prop :=
  (∀ i : Fin s, zmodSlice a (e + 2) (p.2 i) = G) ∧
  (zmodSlice a (e + 2) p.1 + s * G = 2 ^ e ∨ zmodSlice a (e + 2) p.1 + s * G = 2 ^ (e + 1))

/-- Toggle of the base point. -/
def togG {n : ℕ} (s a e G : ℕ) (x : ZMod (2 ^ n)) : ZMod (2 ^ n) :=
  if zmodSlice a (e + 2) x + s * G = 2 ^ e then x + ((2 ^ (a + e) : ℕ) : ZMod (2 ^ n))
  else x - ((2 ^ (a + e) : ℕ) : ZMod (2 ^ n))

lemma tog_good {n s a e G : ℕ} (hsG : s * G < 2 ^ e) (hab : a + e + 2 ≤ n)
    (p : ZMod (2 ^ n) × (Fin s → ZMod (2 ^ n))) (hg : goodAtG s a e G p) :
    goodAtG s a e G (togG s a e G p.1, p.2) ∧
    togG s a e G (togG s a e G p.1) = p.1 ∧
    (∀ a' b, (a' + b ≤ a ∨ a + (e + 2) ≤ a') → a' + b ≤ n →
      zmodSlice a' b (togG s a e G p.1) = zmodSlice a' b p.1) := by
  obtain ⟨hstep, hA | hB⟩ := hg
  · have h1 : (2 : ℕ) ^ (e + 1) = 2 * 2 ^ e := by ring
    have h2 : (2 : ℕ) ^ (e + 2) = 4 * 2 ^ e := by ring
    have hpos : 0 < 2 ^ e := by positivity
    have hmd : zmodSlice a (e + 2) p.1 + 2 ^ e < 2 ^ (e + 2) := by omega
    obtain ⟨hsl, hoth⟩ := tog_add_facts hab p.1 hmd
    have htog : togG s a e G p.1 = p.1 + ((2 ^ (a + e) : ℕ) : ZMod (2 ^ n)) := by
      unfold togG; rw [if_pos hA]
    have hsl' : zmodSlice a (e + 2) (p.1 + ((2 ^ (a + e) : ℕ) : ZMod (2 ^ n))) + s * G
        = 2 ^ (e + 1) := by rw [hsl]; omega
    refine ⟨⟨hstep, Or.inr ?_⟩, ?_, ?_⟩
    · rw [htog]; exact hsl'
    · rw [htog]
      unfold togG
      rw [if_neg (by rw [hsl']; omega), add_sub_cancel_right]
    · intro a' b hd hb
      rw [htog]; exact hoth a' b hd hb
  · have h1 : (2 : ℕ) ^ (e + 1) = 2 * 2 ^ e := by ring
    have hpos : 0 < 2 ^ e := by positivity
    have hnA : ¬ (zmodSlice a (e + 2) p.1 + s * G = 2 ^ e) := by omega
    have hmd : 2 ^ e ≤ zmodSlice a (e + 2) p.1 := by omega
    obtain ⟨hsl, hoth⟩ := tog_sub_facts hab p.1 hmd
    have htog : togG s a e G p.1 = p.1 - ((2 ^ (a + e) : ℕ) : ZMod (2 ^ n)) := by
      unfold togG; rw [if_neg hnA]
    have hsl' : zmodSlice a (e + 2) (p.1 - ((2 ^ (a + e) : ℕ) : ZMod (2 ^ n))) + s * G
        = 2 ^ e := by rw [hsl]; omega
    refine ⟨⟨hstep, Or.inl ?_⟩, ?_, ?_⟩
    · rw [htog]; exact hsl'
    · rw [htog]
      unfold togG
      rw [if_pos hsl', sub_add_cancel]
    · intro a' b hd hb
      rw [htog]; exact hoth a' b hd hb

lemma tog_cube_neg {n s a e G : ℕ} (hs : 1 ≤ s) (hG : s + 1 < G) (hGe : (s + 1) * G < 2 ^ e)
    (hab : a + e + 2 ≤ n) (S : Word n) (hS : S ⟨a + e + 1, by omega⟩ ≠ 0)
    (p : ZMod (2 ^ n) × (Fin s → ZMod (2 ^ n))) (hg : goodAtG s a e G p) :
    walshCubeProd n s S (togG s a e G p.1, p.2) = - walshCubeProd n s S p := by
  have hsG : s * G < 2 ^ e := by nlinarith
  obtain ⟨hstep, hA | hB⟩ := hg
  · have htog : togG s a e G p.1 = p.1 + ((2 ^ (a + e) : ℕ) : ZMod (2 ^ n)) := by
      unfold togG; rw [if_pos hA]
    rw [htog]
    exact cube_flip hs hG hGe hab S hS p.1 p.2 hA hstep
  · have h1 : (2 : ℕ) ^ (e + 1) = 2 * 2 ^ e := by ring
    have hpos : 0 < 2 ^ e := by positivity
    have hnA : ¬ (zmodSlice a (e + 2) p.1 + s * G = 2 ^ e) := by omega
    have hmd : 2 ^ e ≤ zmodSlice a (e + 2) p.1 := by omega
    obtain ⟨hsl, hoth⟩ := tog_sub_facts hab p.1 hmd
    have htog : togG s a e G p.1 = p.1 - ((2 ^ (a + e) : ℕ) : ZMod (2 ^ n)) := by
      unfold togG; rw [if_neg hnA]
    have hsl' : zmodSlice a (e + 2) (p.1 - ((2 ^ (a + e) : ℕ) : ZMod (2 ^ n))) + s * G
        = 2 ^ e := by rw [hsl]; omega
    have := cube_flip hs hG hGe hab S hS (p.1 - ((2 ^ (a + e) : ℕ) : ZMod (2 ^ n))) p.2 hsl' hstep
    rw [sub_add_cancel] at this
    rw [htog, eq_neg_iff_add_eq_zero]
    have h' : walshCubeProd n s S p = - walshCubeProd n s S (p.1 - ((2 ^ (a + e) : ℕ) :
        ZMod (2 ^ n)), p.2) := by
      simpa using this
    rw [h']; ring

lemma goodAtG_tog_iff {n s a a' e G : ℕ} (hsG : s * G < 2 ^ e) (hab : a + e + 2 ≤ n)
    (hab' : a' + (e + 2) ≤ n) (hd : a' + (e + 2) ≤ a ∨ a + (e + 2) ≤ a')
    (p : ZMod (2 ^ n) × (Fin s → ZMod (2 ^ n))) (hg : goodAtG s a e G p) :
    goodAtG s a' e G (togG s a e G p.1, p.2) ↔ goodAtG s a' e G p := by
  have h := (tog_good hsG hab p hg).2.2 a' (e + 2) hd hab'
  unfold goodAtG
  simp only [h]

/-- The sum of the cube product vanishes outside the "no good window" configurations. -/
lemma sum_noGood {n s e G : ℕ} (hs : 1 ≤ s) (hG : s + 1 < G) (hGe : (s + 1) * G < 2 ^ e)
    (S : Word n) (W : Finset ℕ)
    (hW_le : ∀ a ∈ W, a + e + 2 ≤ n)
    (hW_disj : ∀ a ∈ W, ∀ a' ∈ W, a ≠ a' → a + (e + 2) ≤ a' ∨ a' + (e + 2) ≤ a)
    (hWS : ∀ a (h : a + e + 2 ≤ n), a ∈ W → S ⟨a + e + 1, by omega⟩ ≠ 0) :
    ∑ p : ZMod (2 ^ n) × (Fin s → ZMod (2 ^ n)), walshCubeProd n s S p =
      ∑ p ∈ (Finset.univ : Finset (ZMod (2 ^ n) × (Fin s → ZMod (2 ^ n)))).filter
        (fun p => ∀ a ∈ W, ¬ goodAtG s a e G p), walshCubeProd n s S p := by
  have hsG : s * G < 2 ^ e := by nlinarith
  have key : ∀ W' : Finset ℕ, W' ⊆ W →
      ∑ p : ZMod (2 ^ n) × (Fin s → ZMod (2 ^ n)), walshCubeProd n s S p =
        ∑ p ∈ (Finset.univ : Finset (ZMod (2 ^ n) × (Fin s → ZMod (2 ^ n)))).filter
          (fun p => ∀ a ∈ W', ¬ goodAtG s a e G p), walshCubeProd n s S p := by
    intro W'
    induction W' using Finset.induction_on with
    | empty => intro _; simp
    | insert a₀ W' ha₀ ih =>
      intro hsub
      have hW'sub : W' ⊆ W := fun x hx => hsub (Finset.mem_insert_of_mem hx)
      have ha₀W : a₀ ∈ W := hsub (Finset.mem_insert_self _ _)
      rw [ih hW'sub]
      set T := (Finset.univ : Finset (ZMod (2 ^ n) × (Fin s → ZMod (2 ^ n)))).filter
          (fun p => ∀ a ∈ W', ¬ goodAtG s a e G p) with hT
      have hsplit := Finset.sum_filter_add_sum_filter_not T (fun p => goodAtG s a₀ e G p)
        (walshCubeProd n s S)
      have hzero : ∑ p ∈ T.filter (fun p => goodAtG s a₀ e G p), walshCubeProd n s S p = 0 := by
        have hS0 := hWS a₀ (hW_le a₀ ha₀W) ha₀W
        apply Finset.sum_involution (fun p _ => (togG s a₀ e G p.1, p.2))
        · intro p hp
          simp only [Finset.mem_filter] at hp
          rw [tog_cube_neg hs hG hGe (hW_le a₀ ha₀W) S hS0 p hp.2]
          ring
        · intro p hp hne heq
          simp only [Finset.mem_filter] at hp
          have hneg := tog_cube_neg hs hG hGe (hW_le a₀ ha₀W) S hS0 p hp.2
          rw [heq] at hneg
          have hn1 := norm_walshCubeProd n s S p
          have hz : walshCubeProd n s S p = 0 := by
            have h2 : (2 : ℂ) * walshCubeProd n s S p = 0 := by
              linear_combination hneg
            simpa using h2
          rw [hz, norm_zero] at hn1
          norm_num at hn1
        · intro p hp
          simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          obtain ⟨hpT, hpg⟩ := hp
          refine ⟨?_, (tog_good hsG (hW_le a₀ ha₀W) p hpg).1⟩
          intro a ha hga
          have ha' : a ∈ W := hW'sub ha
          have hne : a₀ ≠ a := fun h => ha₀ (h ▸ ha)
          have hiff := goodAtG_tog_iff hsG (hW_le a₀ ha₀W)
            (by have := hW_le a ha'; omega) (hW_disj a ha' a₀ ha₀W (Ne.symm hne)) p hpg
          exact hpT a ha (hiff.mp hga)
        · intro p hp
          simp only [Finset.mem_filter] at hp
          exact Prod.ext (tog_good hsG (hW_le a₀ ha₀W) p hp.2).2.1 rfl
      rw [hzero, zero_add] at hsplit
      rw [← hsplit]
      apply Finset.sum_congr
      · ext p
        simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          forall_eq_or_imp]
        tauto
      · intro _ _; rfl
  exact key W (Finset.Subset.refl _)

/-- Replace the `[a, a+b)` slice of `y` by that of `x`. -/
def swS {n : ℕ} (a b : ℕ) (x y : ZMod (2 ^ n)) : ZMod (2 ^ n) :=
  y + ((2 ^ a * zmodSlice a b x : ℕ) : ZMod (2 ^ n)) - ((2 ^ a * zmodSlice a b y : ℕ) : ZMod (2 ^ n))

lemma swS_facts {n a b : ℕ} (hab : a + b ≤ n) (x y : ZMod (2 ^ n)) :
    zmodSlice a b (swS a b x y) = zmodSlice a b x ∧
    ∀ a', (a' + b ≤ a ∨ a + b ≤ a') → a' + b ≤ n →
      zmodSlice a' b (swS a b x y) = zmodSlice a' b y := by
  obtain ⟨hi, lo, my, hlo, hmy, hdec, hmydef⟩ := exists_comp a b y
  have hmx : zmodSlice a b x < 2 ^ b := Nat.mod_lt _ (by positivity)
  set mx := zmodSlice a b x with hmx_def
  have hC : swS a b x y = ((2 ^ a * (2 ^ b * hi + mx) + lo : ℕ) : ZMod (2 ^ n)) := by
    unfold swS
    rw [hmydef]
    have h1 : 2 ^ a * (2 ^ b * hi + mx) + lo + 2 ^ a * my = ZMod.val y + 2 ^ a * mx := by
      rw [hdec]; ring
    have h2 : ((2 ^ a * (2 ^ b * hi + mx) + lo : ℕ) : ZMod (2 ^ n)) =
        y + ((2 ^ a * mx : ℕ) : ZMod (2 ^ n)) - ((2 ^ a * my : ℕ) : ZMod (2 ^ n)) := by
      rw [eq_sub_iff_add_eq, ← Nat.cast_add, h1, Nat.cast_add, ZMod.natCast_zmod_val]
    exact h2.symm
  refine ⟨?_, ?_⟩
  · rw [hC, zmodSlice_natCast hab]
    unfold bitSlice
    exact md_comp a b _ _ _ hlo hmx
  · intro a' hd hb
    rw [hC, zmodSlice_natCast hb]
    have : zmodSlice a' b y = bitSlice a' b (2 ^ a * (2 ^ b * hi + my) + lo) := by
      unfold zmodSlice; rw [hdec]
    rw [this]
    exact bitSlice_comp_other hlo hmx hmy hd

lemma swS_swS {n a b : ℕ} (hab : a + b ≤ n) (x y : ZMod (2 ^ n)) :
    swS a b (swS a b x y) (swS a b y x) = x := by
  have h1 := (swS_facts hab x y).1
  have h2 := (swS_facts hab y x).1
  have hdef : ∀ u v : ZMod (2 ^ n), swS a b u v =
      v + ((2 ^ a * zmodSlice a b u : ℕ) : ZMod (2 ^ n)) -
        ((2 ^ a * zmodSlice a b v : ℕ) : ZMod (2 ^ n)) := fun _ _ => rfl
  rw [hdef (swS a b x y) (swS a b y x), h1, h2, hdef y x]
  ring

abbrev PP (n s : ℕ) := ZMod (2 ^ n) × (Fin s → ZMod (2 ^ n))

def swP {n s : ℕ} (a b : ℕ) (f g : PP n s) : PP n s :=
  (swS a b f.1 g.1, fun i => swS a b (f.2 i) (g.2 i))

lemma swP_swP {n s a b : ℕ} (hab : a + b ≤ n) (f g : PP n s) :
    swP a b (swP a b f g) (swP a b g f) = f := by
  unfold swP
  refine Prod.ext (swS_swS hab _ _) ?_
  funext i
  exact swS_swS hab _ _

lemma goodAtG_swP_self {n s a e G : ℕ} (hab : a + (e + 2) ≤ n) (f g : PP n s) :
    goodAtG s a e G (swP a (e + 2) f g) ↔ goodAtG s a e G f := by
  unfold goodAtG swP
  simp only [(swS_facts hab _ _).1]

lemma goodAtG_swP_other {n s a a' e G : ℕ} (hab : a + (e + 2) ≤ n) (hab' : a' + (e + 2) ≤ n)
    (hd : a' + (e + 2) ≤ a ∨ a + (e + 2) ≤ a') (f g : PP n s) :
    goodAtG s a' e G (swP a (e + 2) f g) ↔ goodAtG s a' e G g := by
  unfold goodAtG swP
  simp only [(swS_facts hab _ _).2 a' hd hab']

/-- Independence of a window event and an event depending on the other windows. -/
lemma indep_swap {n s a b : ℕ} (hab : a + b ≤ n) (Tp Ep : PP n s → Prop)
    (hT : ∀ f g, Tp (swP a b f g) ↔ Tp f) (hE : ∀ f g, Ep (swP a b f g) ↔ Ep g) :
    ((Finset.univ : Finset (PP n s)).filter (fun p => Tp p ∧ Ep p)).card *
        Fintype.card (PP n s) =
      ((Finset.univ : Finset (PP n s)).filter Tp).card *
        ((Finset.univ : Finset (PP n s)).filter Ep).card := by
  rw [← Finset.card_univ (α := PP n s), ← Finset.card_product, ← Finset.card_product]
  symm
  apply Finset.card_nbij' (fun fg => (swP a b fg.1 fg.2, swP a b fg.2 fg.1))
    (fun hg => (swP a b hg.1 hg.2, swP a b hg.2 hg.1))
  · intro fg hfg
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_filter, Finset.mem_univ,
      true_and, and_true] at hfg ⊢
    exact ⟨(hT _ _).mpr hfg.1, (hE _ _).mpr hfg.2⟩
  · intro hg hhg
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_filter, Finset.mem_univ,
      true_and, and_true] at hhg ⊢
    exact ⟨(hT _ _).mpr hhg.1, (hE _ _).mpr hhg.2⟩
  · intro fg _
    exact Prod.ext (swP_swP hab _ _) (swP_swP hab _ _)
  · intro hg _
    exact Prod.ext (swP_swP hab _ _) (swP_swP hab _ _)

lemma swS_cancel {n a b : ℕ} (hab : a + b ≤ n) (x₀ y x : ZMod (2 ^ n))
    (h : zmodSlice a b x₀ = zmodSlice a b x) : swS a b x₀ (swS a b y x) = x := by
  have h1 := (swS_facts hab y x).1
  have hdef : ∀ u v : ZMod (2 ^ n), swS a b u v =
      v + ((2 ^ a * zmodSlice a b u : ℕ) : ZMod (2 ^ n)) -
        ((2 ^ a * zmodSlice a b v : ℕ) : ZMod (2 ^ n)) := fun _ _ => rfl
  rw [hdef x₀ (swS a b y x), h1, h, hdef y x]
  ring

lemma zmodSlice_shift {n a b : ℕ} (hab : a + b ≤ n) (v : ℕ) (hv : v < 2 ^ b) :
    zmodSlice a b (((2 ^ a * v : ℕ)) : ZMod (2 ^ n)) = v := by
  rw [zmodSlice_natCast hab]
  unfold bitSlice
  rw [Nat.mul_div_cancel_left _ (by positivity), Nat.mod_eq_of_lt hv]

lemma slice_card {n a b : ℕ} (hab : a + b ≤ n) (v : ℕ) (hv : v < 2 ^ b) :
    ((Finset.univ : Finset (ZMod (2 ^ n))).filter (fun x => zmodSlice a b x = v)).card =
      2 ^ (n - b) := by
  have hconst : ∀ v v', v < 2 ^ b → v' < 2 ^ b →
      ((Finset.univ : Finset (ZMod (2 ^ n))).filter (fun x => zmodSlice a b x = v)).card =
      ((Finset.univ : Finset (ZMod (2 ^ n))).filter (fun x => zmodSlice a b x = v')).card := by
    intro v v' hv hv'
    set y : ZMod (2 ^ n) := ((2 ^ a * v' : ℕ) : ZMod (2 ^ n))
    set x₀ : ZMod (2 ^ n) := ((2 ^ a * v : ℕ) : ZMod (2 ^ n))
    have hy : zmodSlice a b y = v' := zmodSlice_shift hab v' hv'
    have hx₀ : zmodSlice a b x₀ = v := zmodSlice_shift hab v hv
    apply Finset.card_nbij' (fun x => swS a b y x) (fun x => swS a b x₀ x)
    · intro x hx
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hx ⊢
      rw [(swS_facts hab y x).1, hy]
    · intro x hx
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hx ⊢
      rw [(swS_facts hab x₀ x).1, hx₀]
    · intro x hx
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hx
      exact swS_cancel hab x₀ y x (by rw [hx₀, hx])
    · intro x hx
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hx
      exact swS_cancel hab y x₀ x (by rw [hy, hx])
  have hsum := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (ZMod (2 ^ n))))
    (t := Finset.range (2 ^ b)) (f := fun x => zmodSlice a b x)
    (fun x _ => Finset.mem_range.mpr (Nat.mod_lt _ (by positivity)))
  rw [Finset.card_univ, ZMod.card] at hsum
  have hall : ∀ w ∈ Finset.range (2 ^ b),
      ((Finset.univ : Finset (ZMod (2 ^ n))).filter (fun x => zmodSlice a b x = w)).card =
        ((Finset.univ : Finset (ZMod (2 ^ n))).filter (fun x => zmodSlice a b x = v)).card := by
    intro w hw
    exact hconst w v (Finset.mem_range.mp hw) hv
  rw [Finset.sum_congr rfl hall, Finset.sum_const, Finset.card_range, smul_eq_mul] at hsum
  have hn : 2 ^ n = 2 ^ b * 2 ^ (n - b) := by rw [← pow_add]; congr 1; omega
  have hpos : 0 < 2 ^ b := by positivity
  have : 2 ^ b * ((Finset.univ : Finset (ZMod (2 ^ n))).filter (fun x => zmodSlice a b x = v)).card
      = 2 ^ b * 2 ^ (n - b) := by rw [← hn]; exact hsum.symm
  exact Nat.eq_of_mul_eq_mul_left hpos this

lemma good_card {n s a e G : ℕ} (hab : a + (e + 2) ≤ n) (hsG : s * G < 2 ^ e)
    (hGb : G < 2 ^ (e + 2)) :
    ((Finset.univ : Finset (PP n s)).filter (fun p => goodAtG s a e G p)).card =
      2 * 2 ^ ((n - (e + 2)) * (s + 1)) := by
  have h1 : (2 : ℕ) ^ (e + 1) = 2 * 2 ^ e := by ring
  have hpos : 0 < 2 ^ e := by positivity
  set X : Finset (ZMod (2 ^ n)) := (Finset.univ : Finset (ZMod (2 ^ n))).filter
    (fun x => zmodSlice a (e + 2) x + s * G = 2 ^ e ∨ zmodSlice a (e + 2) x + s * G = 2 ^ (e + 1))
    with hX
  set H : Finset (ZMod (2 ^ n)) := (Finset.univ : Finset (ZMod (2 ^ n))).filter
    (fun x => zmodSlice a (e + 2) x = G) with hH
  have hfilt : (Finset.univ : Finset (PP n s)).filter (fun p => goodAtG s a e G p) =
      X ×ˢ Fintype.piFinset (fun _ : Fin s => H) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
      Fintype.mem_piFinset]
    simp only [hX, hH, goodAtG, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  have hHc : H.card = 2 ^ (n - (e + 2)) := by
    rw [hH]; exact slice_card hab G hGb
  have hXc : X.card = 2 * 2 ^ (n - (e + 2)) := by
    have hX' : X = (Finset.univ.filter (fun x : ZMod (2 ^ n) => zmodSlice a (e + 2) x = 2 ^ e - s * G)) ∪
        (Finset.univ.filter (fun x : ZMod (2 ^ n) => zmodSlice a (e + 2) x = 2 ^ (e + 1) - s * G)) := by
      ext x
      simp only [hX, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      omega
    have hdisj : Disjoint
        (Finset.univ.filter (fun x : ZMod (2 ^ n) => zmodSlice a (e + 2) x = 2 ^ e - s * G))
        (Finset.univ.filter (fun x : ZMod (2 ^ n) => zmodSlice a (e + 2) x = 2 ^ (e + 1) - s * G)) := by
      rw [Finset.disjoint_filter]
      intro x _ h1' h2'
      omega
    have hp2 : (2 : ℕ) ^ (e + 2) = 4 * 2 ^ e := by ring
    rw [hX', Finset.card_union_of_disjoint hdisj,
      slice_card hab _ (by omega), slice_card hab _ (by omega)]
    ring
  rw [hfilt, Finset.card_product, Fintype.card_piFinset, hXc, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, hHc, ← pow_mul, mul_assoc, ← pow_succ']
  ring_nf

lemma card_PP (n s : ℕ) : Fintype.card (PP n s) = 2 ^ (n * (s + 1)) := by
  unfold PP
  rw [Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin,
    ← pow_mul, ← pow_add]
  congr 1; ring

lemma card_noGood {n s e G : ℕ} (hG : s + 1 < G) (hGe : (s + 1) * G < 2 ^ e)
    (hGb : G < 2 ^ (e + 2)) (W : Finset ℕ)
    (hW_le : ∀ a ∈ W, a + e + 2 ≤ n)
    (hW_disj : ∀ a ∈ W, ∀ a' ∈ W, a ≠ a' → a + (e + 2) ≤ a' ∨ a' + (e + 2) ≤ a) :
    (((Finset.univ : Finset (PP n s)).filter
        (fun p => ∀ a ∈ W, ¬ goodAtG s a e G p)).card : ℝ) =
      (2 : ℝ) ^ (n * (s + 1)) * (1 - 2 / (2 : ℝ) ^ ((e + 2) * (s + 1))) ^ W.card := by
  have hsG : s * G < 2 ^ e := by nlinarith
  have key : ∀ W' : Finset ℕ, W' ⊆ W →
      (((Finset.univ : Finset (PP n s)).filter
        (fun p => ∀ a ∈ W', ¬ goodAtG s a e G p)).card : ℝ) =
      (2 : ℝ) ^ (n * (s + 1)) * (1 - 2 / (2 : ℝ) ^ ((e + 2) * (s + 1))) ^ W'.card := by
    intro W'
    induction W' using Finset.induction_on with
    | empty =>
      intro _
      rw [Finset.filter_true_of_mem (fun p _ => by simp), Finset.card_univ, card_PP]
      simp
    | insert a₀ W' ha₀ ih =>
      intro hsub
      have hW'sub : W' ⊆ W := fun x hx => hsub (Finset.mem_insert_of_mem hx)
      have ha₀W : a₀ ∈ W := hsub (Finset.mem_insert_self _ _)
      have hab₀ : a₀ + (e + 2) ≤ n := by have := hW_le a₀ ha₀W; omega
      have hind := indep_swap (s := s) hab₀ (fun p => ¬ goodAtG s a₀ e G p)
        (fun p => ∀ a ∈ W', ¬ goodAtG s a e G p)
        (fun f g => not_congr (goodAtG_swP_self hab₀ f g))
        (fun f g => by
          apply forall_congr'
          intro a
          apply forall_congr'
          intro ha
          have ha' : a ∈ W := hW'sub ha
          have hne : a₀ ≠ a := fun h => ha₀ (h ▸ ha)
          exact not_congr (goodAtG_swP_other hab₀ (by have := hW_le a ha'; omega)
            (hW_disj a ha' a₀ ha₀W (Ne.symm hne)) f g))
      have hset : (Finset.univ : Finset (PP n s)).filter
          (fun p => ∀ a ∈ insert a₀ W', ¬ goodAtG s a e G p) =
          (Finset.univ : Finset (PP n s)).filter
            (fun p => ¬ goodAtG s a₀ e G p ∧ ∀ a ∈ W', ¬ goodAtG s a e G p) := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          forall_eq_or_imp]
      rw [hset]
      have hsplit := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (PP n s)))
        (fun p => goodAtG s a₀ e G p)
      rw [good_card hab₀ hsG hGb, Finset.card_univ, card_PP] at hsplit
      rw [card_PP] at hind
      have hb : e + 2 ≤ n := by omega
      have hN' := ih hW'sub
      have hreal1 : (((Finset.univ : Finset (PP n s)).filter
          (fun p => ¬ goodAtG s a₀ e G p ∧ ∀ a ∈ W', ¬ goodAtG s a e G p)).card : ℝ) *
            (2 : ℝ) ^ (n * (s + 1)) =
          (((Finset.univ : Finset (PP n s)).filter
            (fun p => ¬ goodAtG s a₀ e G p)).card : ℝ) *
          (((Finset.univ : Finset (PP n s)).filter
            (fun p => ∀ a ∈ W', ¬ goodAtG s a e G p)).card : ℝ) := by
        have h := congrArg (Nat.cast : ℕ → ℝ) hind
        push_cast at h
        convert h using 3 <;> congr
      have hreal2 : (2 : ℝ) * (2 : ℝ) ^ ((n - (e + 2)) * (s + 1)) +
          (((Finset.univ : Finset (PP n s)).filter
            (fun p => ¬ goodAtG s a₀ e G p)).card : ℝ) = (2 : ℝ) ^ (n * (s + 1)) := by
        exact_mod_cast hsplit
      have hPQ : (2 : ℝ) ^ (n * (s + 1)) =
          (2 : ℝ) ^ ((n - (e + 2)) * (s + 1)) * (2 : ℝ) ^ ((e + 2) * (s + 1)) := by
        rw [← pow_add, ← add_mul, Nat.sub_add_cancel hb]
      have hBpos : (0 : ℝ) < (2 : ℝ) ^ ((e + 2) * (s + 1)) := by positivity
      have hPpos : (0 : ℝ) < (2 : ℝ) ^ (n * (s + 1)) := by positivity
      have hcneg : (((Finset.univ : Finset (PP n s)).filter
            (fun p => ¬ goodAtG s a₀ e G p)).card : ℝ) =
          (2 : ℝ) ^ (n * (s + 1)) * (1 - 2 / (2 : ℝ) ^ ((e + 2) * (s + 1))) := by
        have h2Q : (2 : ℝ) * (2 : ℝ) ^ ((n - (e + 2)) * (s + 1)) =
            (2 : ℝ) ^ (n * (s + 1)) * (2 / (2 : ℝ) ^ ((e + 2) * (s + 1))) := by
          rw [hPQ]; field_simp
        linarith
      rw [Finset.card_insert_of_notMem ha₀, pow_succ]
      apply mul_right_cancel₀ hPpos.ne'
      rw [hreal1, hcneg, hN']
      ring
  exact key W (Finset.Subset.refl _)

/-- Greedy selection of pairwise disjoint `b`-bit windows ending at elements of `A`. -/
lemma greedy_windows (b : ℕ) (hb : 1 ≤ b) (A : Finset ℕ) :
    ∃ W : Finset ℕ,
      (∀ a ∈ W, a + b - 1 ∈ A) ∧
      (∀ a ∈ W, ∀ a' ∈ W, a ≠ a' → a + b ≤ a' ∨ a' + b ≤ a) ∧
      A.card ≤ (b - 1) + b * W.card := by
  induction' hc : A.card using Nat.strong_induction_on with m ih generalizing A
  by_cases hbig : ∃ i ∈ A, b - 1 ≤ i
  · have hne : A.Nonempty := by
      obtain ⟨i, hi, _⟩ := hbig
      exact ⟨i, hi⟩
    set mx := A.max' hne with hmx
    have hmx_mem : mx ∈ A := Finset.max'_mem A hne
    have hmx_ge : b - 1 ≤ mx := by
      obtain ⟨i, hi, hle⟩ := hbig
      exact le_trans hle (Finset.le_max' A i hi)
    set a₀ := mx - (b - 1) with ha₀
    set A' : Finset ℕ := A.filter (fun i => i < a₀) with hA'
    have hlt : A'.card < m := by
      rw [← hc]
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ A)]
      exact ⟨mx, hmx_mem, by simp [hA', ha₀] <;> omega⟩
    have hdiff : (A.filter (fun i => ¬ i < a₀)).card ≤ b := by
      have hsub : A.filter (fun i => ¬ i < a₀) ⊆ Finset.Icc a₀ mx := by
        intro i hi
        rw [Finset.mem_filter] at hi
        rw [Finset.mem_Icc]
        exact ⟨by omega, Finset.le_max' A i hi.1⟩
      calc (A.filter (fun i => ¬ i < a₀)).card ≤ (Finset.Icc a₀ mx).card := Finset.card_le_card hsub
        _ = mx + 1 - a₀ := Nat.card_Icc a₀ mx
        _ = b := by omega
    have hsplit := Finset.card_filter_add_card_filter_not (s := A) (fun i => i < a₀)
    obtain ⟨W', hW'mem, hW'disj, hW'card⟩ := ih A'.card hlt A' rfl
    have hW'lt : ∀ a ∈ W', a + b ≤ a₀ := by
      intro a ha
      have := (Finset.mem_filter.mp (hW'mem a ha)).2
      omega
    have ha₀W' : a₀ ∉ W' := by
      intro h
      have := hW'lt a₀ h
      omega
    refine ⟨insert a₀ W', ?_, ?_, ?_⟩
    · intro a ha
      rcases Finset.mem_insert.mp ha with h | ha'
      · have : a + b - 1 = mx := by rw [h, ha₀]; omega
        rw [this]; exact hmx_mem
      · exact (Finset.mem_filter.mp (hW'mem a ha')).1
    · intro a ha a' ha' hne'
      rcases Finset.mem_insert.mp ha with h1 | ha1 <;>
      rcases Finset.mem_insert.mp ha' with h2 | ha2
      · exact absurd (h1.trans h2.symm) hne'
      · right; rw [h1]; exact hW'lt a' ha2
      · left; rw [h2]; exact hW'lt a ha1
      · exact hW'disj a ha1 a' ha2 hne'
    · rw [Finset.card_insert_of_notMem ha₀W']
      have : A.card = A'.card + (A.filter (fun i => ¬ i < a₀)).card := hsplit.symm
      rw [← hc]
      nlinarith
  · push_neg at hbig
    refine ⟨∅, by simp, by simp, ?_⟩
    simp only [Finset.card_empty, mul_zero, add_zero]
    rw [← hc]
    calc A.card ≤ (Finset.range (b - 1)).card :=
          Finset.card_le_card (fun i hi => Finset.mem_range.mpr (hbig i hi))
      _ = b - 1 := Finset.card_range _

/-- Explicit effective version of `lem:walsh` with primitive-recursive constants. -/
theorem lem_walsh_effective {s n : ℕ} (hs : 2 ≤ s) (_hn : 1 ≤ n) (S : Word n) :
    let w : ℕ := (Finset.univ.filter (fun i : Fin n => S i ≠ 0)).card
    cyclicGowersNorm n s (fun z => walshChar S (bits n (ZMod.val z))) ≤
      walshC s * Real.exp (-walshDecay s * (w : ℝ)) := by
  intro w
  have hb_def : walshB s = 2 * s + 3 + 2 := rfl
  have hG : s + 1 < 2 ^ (s + 1) := Nat.lt_two_pow_self
  have hpos : 0 < 2 ^ (s + 1) := by positivity
  have hGe : (s + 1) * 2 ^ (s + 1) < 2 ^ (2 * s + 3) := by
    have h2 : s + 1 < 2 ^ (s + 2) := by
      have := (Nat.lt_two_pow_self (n := s + 2)); omega
    calc (s + 1) * 2 ^ (s + 1) < 2 ^ (s + 2) * 2 ^ (s + 1) :=
          Nat.mul_lt_mul_of_pos_right h2 hpos
      _ = 2 ^ (2 * s + 3) := by rw [← pow_add]; congr 1; omega
  have hGb : 2 ^ (s + 1) < 2 ^ (2 * s + 3 + 2) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  set A' : Finset ℕ := (Finset.univ.filter (fun i : Fin n => S i ≠ 0)).image (fun i => i.val)
    with hA'
  have hA'card : A'.card = w := Finset.card_image_of_injective _ Fin.val_injective
  obtain ⟨W, hWmem, hWdisj, hWcard⟩ := greedy_windows (2 * s + 3 + 2) (by omega) A'
  have hWle : ∀ a ∈ W, a + (2 * s + 3) + 2 ≤ n := by
    intro a ha
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (hWmem a ha)
    have := i.isLt; omega
  have hWS : ∀ a (h : a + (2 * s + 3) + 2 ≤ n), a ∈ W →
      S ⟨a + (2 * s + 3) + 1, by omega⟩ ≠ 0 := by
    intro a h ha
    obtain ⟨i, hi, hi'⟩ := Finset.mem_image.mp (hWmem a ha)
    have : i = ⟨a + (2 * s + 3) + 1, by omega⟩ := Fin.ext (by simp only; omega)
    rw [← this]; exact (Finset.mem_filter.mp hi).2
  unfold cyclicGowersNorm
  dsimp only
  have hsum_eq : (∑ x : ZMod (2 ^ n), ∑ h : Fin s → ZMod (2 ^ n),
      ∏ ω : Fin s → Bool,
        conjBy (Finset.univ.filter (fun i : Fin s => ω i = true)).card
          (walshChar S (bits n (ZMod.val (x + ∑ i : Fin s, if ω i then h i else 0))))) =
      ∑ p : PP n s, walshCubeProd n s S p := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro x _
    apply Finset.sum_congr rfl; intro h _
    unfold walshCubeProd
    apply Finset.prod_congr rfl; intro ω _
    exact conjBy_walshChar _ _ _
  rw [hsum_eq, sum_noGood (G := 2 ^ (s + 1)) (by omega) hG hGe S W hWle hWdisj hWS]
  have hnorm_le : ‖(∑ p ∈ (Finset.univ : Finset (PP n s)).filter
        (fun p => ∀ a ∈ W, ¬ goodAtG s a (2 * s + 3) (2 ^ (s + 1)) p),
        walshCubeProd n s S p) / (2 : ℂ) ^ (n * (s + 1))‖ ≤
      (1 - walshProb s) ^ W.card := by
    rw [norm_div, norm_pow, Complex.norm_ofNat]
    have hcard := card_noGood (n := n) (s := s) hG hGe hGb W hWle hWdisj
    calc ‖∑ p ∈ (Finset.univ : Finset (PP n s)).filter
          (fun p => ∀ a ∈ W, ¬ goodAtG s a (2 * s + 3) (2 ^ (s + 1)) p),
          walshCubeProd n s S p‖ / (2 : ℝ) ^ (n * (s + 1))
        ≤ (∑ p ∈ (Finset.univ : Finset (PP n s)).filter
          (fun p => ∀ a ∈ W, ¬ goodAtG s a (2 * s + 3) (2 ^ (s + 1)) p),
          ‖walshCubeProd n s S p‖) / (2 : ℝ) ^ (n * (s + 1)) :=
          div_le_div_of_nonneg_right (norm_sum_le _ _) (by positivity)
      _ = ((Finset.univ : Finset (PP n s)).filter
          (fun p => ∀ a ∈ W, ¬ goodAtG s a (2 * s + 3) (2 ^ (s + 1)) p)).card /
            (2 : ℝ) ^ (n * (s + 1)) := by
          simp [norm_walshCubeProd]
      _ = (1 - walshProb s) ^ W.card := by
          rw [hcard]
          unfold walshProb
          rw [hb_def]
          field_simp
  have hbR : (walshB s : ℝ) = 2 * s + 5 := by unfold walshB; push_cast; ring
  have hq_nn : 0 ≤ walshProb s := by unfold walshProb; positivity
  have hq_le : walshProb s ≤ 1 := by
    unfold walshProb
    rw [div_le_one (by positivity)]
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ (2 : ℝ) ^ (walshB s * (s + 1)) :=
          pow_le_pow_right₀ (by norm_num) (by unfold walshB; nlinarith)
  have hexp_le : (1 - walshProb s) ^ W.card ≤ Real.exp (-walshProb s * (W.card : ℝ)) := by
    calc (1 - walshProb s) ^ W.card
        ≤ (Real.exp (-walshProb s)) ^ W.card := by
          apply pow_le_pow_left₀ (by linarith)
          have := Real.add_one_le_exp (-walshProb s)
          linarith
      _ = Real.exp ((W.card : ℝ) * (-walshProb s)) := (Real.exp_nat_mul _ _).symm
      _ = Real.exp (-walshProb s * (W.card : ℝ)) := by ring_nf
  have h2s : (0 : ℝ) < (2 : ℝ) ^ s := by positivity
  have hroot : (‖(∑ p ∈ (Finset.univ : Finset (PP n s)).filter
        (fun p => ∀ a ∈ W, ¬ goodAtG s a (2 * s + 3) (2 ^ (s + 1)) p),
        walshCubeProd n s S p) / (2 : ℂ) ^ (n * (s + 1))‖) ^ ((1 : ℝ) / (2 : ℝ) ^ s) ≤
      Real.exp (-walshProb s * (W.card : ℝ) / (2 : ℝ) ^ s) := by
    calc (‖(∑ p ∈ (Finset.univ : Finset (PP n s)).filter
            (fun p => ∀ a ∈ W, ¬ goodAtG s a (2 * s + 3) (2 ^ (s + 1)) p),
            walshCubeProd n s S p) / (2 : ℂ) ^ (n * (s + 1))‖) ^ ((1 : ℝ) / (2 : ℝ) ^ s)
        ≤ (Real.exp (-walshProb s * (W.card : ℝ))) ^ ((1 : ℝ) / (2 : ℝ) ^ s) :=
          Real.rpow_le_rpow (norm_nonneg _) (le_trans hnorm_le hexp_le) (by positivity)
      _ = Real.exp ((-walshProb s * (W.card : ℝ)) * ((1 : ℝ) / (2 : ℝ) ^ s)) :=
          (Real.exp_mul _ _).symm
      _ = Real.exp (-walshProb s * (W.card : ℝ) / (2 : ℝ) ^ s) := by ring_nf
  have hw_le : (w : ℝ) / (walshB s : ℝ) - 1 ≤ (W.card : ℝ) := by
    have hcast : (w : ℝ) ≤ (2 * (s : ℝ) + 4) + (2 * (s : ℝ) + 5) * (W.card : ℝ) := by
      have h := hWcard
      rw [hA'card] at h
      have h' : w ≤ (2 * s + 4) + (2 * s + 5) * W.card := by
        have : 2 * s + 3 + 2 - 1 = 2 * s + 4 := by omega
        rw [this] at h
        have h5 : 2 * s + 3 + 2 = 2 * s + 5 := by omega
        rw [h5] at h
        exact h
      exact_mod_cast h'
    have hb_pos : (0 : ℝ) < (walshB s : ℝ) := by rw [hbR]; positivity
    rw [sub_le_iff_le_add, div_le_iff₀ hb_pos, hbR]
    nlinarith
  calc (‖(∑ p ∈ (Finset.univ : Finset (PP n s)).filter
          (fun p => ∀ a ∈ W, ¬ goodAtG s a (2 * s + 3) (2 ^ (s + 1)) p),
          walshCubeProd n s S p) / (2 : ℂ) ^ (n * (s + 1))‖) ^ ((1 : ℝ) / (2 : ℝ) ^ s)
      ≤ Real.exp (-walshProb s * (W.card : ℝ) / (2 : ℝ) ^ s) := hroot
    _ ≤ Real.exp (-walshProb s * ((w : ℝ) / (walshB s : ℝ) - 1) / (2 : ℝ) ^ s) := by
        apply Real.exp_le_exp.mpr
        rw [div_le_div_iff_of_pos_right h2s]
        nlinarith
    _ = walshC s * Real.exp (-walshDecay s * (w : ℝ)) := by
        unfold walshC walshDecay
        rw [← Real.exp_add]
        congr 1
        have hbne : (walshB s : ℝ) ≠ 0 := by rw [hbR]; positivity
        field_simp
        ring

/-- Unconditional L1 proof of `DigitSums.H1A.InternalSpecs.lem_walsh`. -/
theorem lem_walsh_proved : DigitSums.H1A.InternalSpecs.lem_walsh := by
  intro s hs
  refine ⟨walshDecay s, ?_, walshC s, ?_, ?_⟩
  · unfold walshDecay walshProb walshB; positivity
  · unfold walshC; exact Real.exp_pos _
  · intro n hn S
    exact lem_walsh_effective hs hn S

end

end D40cWalsh
