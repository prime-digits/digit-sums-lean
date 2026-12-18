import Mathlib
import DigitSums.H1.TypeIECCarry

/-!
# Words made of cyclic binary fragments (setting of `lem:EC`)

Final text `/tmp/final/P1.tex`, l. 2600 (`lem:EC`): "Let `u ≤ j` words each be a product of
cyclic binary fragments, with `F₀` fragments in total."

A `Layout u` consists of `F₀` fragments, fragment `f` of `len f` bits belonging to word `wd f`,
and an enumeration `e` of the `n = ∑ len f` bit sites. The group is
`X = ∏_f ℤ/2^{len f}` (separate cyclic addition on each fragment) and `bitsOf : X ≃ F₂^n` reads
the binary digits. This file contains the bookkeeping: digits of binary numerals, the bijection
`bitsEquiv`, the word projections, and the pushforward of the uniform law by a surjective
homomorphism.

Rigor: everything here is proved in Lean (standard axioms).
-/

open Finset
open scoped BigOperators

noncomputable section

set_option linter.unusedSectionVars false

namespace DigitSums.H1.TypeI

/-! ## Digits of binary numerals -/

/-- A `0/1` vector `c` is the digit vector of `∑ c_u 2^u`, which is `< 2^w`. -/
lemma digits_sum {w : ℕ} (c : Fin w → ℕ) (hc : ∀ u, c u ≤ 1) :
    ∑ u, c u * 2 ^ (u : ℕ) < 2 ^ w ∧ ∀ u : Fin w, dig (∑ u, c u * 2 ^ (u : ℕ)) u = c u := by
  set c' : Fin w → Fin 2 := fun u => ⟨c u, by have := hc u; omega⟩
  have hval : ((finFunctionFinEquiv c' : Fin (2 ^ w)) : ℕ) = ∑ u, c u * 2 ^ (u : ℕ) := by
    rw [finFunctionFinEquiv_apply]
  refine ⟨hval ▸ (finFunctionFinEquiv c').isLt, fun u => ?_⟩
  have := finFunctionFinEquiv_symm_apply_val (finFunctionFinEquiv c') u
  rw [Equiv.symm_apply_apply, hval] at this
  rw [dig, ← this]

lemma dig_of_lt {N l t : ℕ} (hN : N < 2 ^ l) (ht : l ≤ t) : dig N t = 0 := by
  unfold dig
  rw [Nat.div_eq_of_lt (hN.trans_le (Nat.pow_le_pow_right (by norm_num) ht))]

/-- `N mod 2^w = ∑_{u < w} d_u(N) 2^u`. -/
lemma mod_pow_eq_sum (N w : ℕ) : N % 2 ^ w = ∑ u : Fin w, dig N u * 2 ^ (u : ℕ) := by
  have hlt : N % 2 ^ w < 2 ^ w := Nat.mod_lt _ (by positivity)
  have h := congrArg (fun a : Fin (2 ^ w) => (a : ℕ))
    (finFunctionFinEquiv.apply_symm_apply (⟨N % 2 ^ w, hlt⟩ : Fin (2 ^ w)))
  simp only at h
  rw [finFunctionFinEquiv_apply] at h
  rw [← h]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [finFunctionFinEquiv_symm_apply_val]
  simp only
  rw [← dig, dig_mod _ _ _ u.isLt]

/-- The local value of a numeral on the window `[a, a + w)`. -/
lemma local_eq_sum (N a w : ℕ) :
    N / 2 ^ a % 2 ^ w = ∑ u : Fin w, dig N (a + u) * 2 ^ (u : ℕ) := by
  rw [mod_pow_eq_sum]
  exact Finset.sum_congr rfl fun u _ => by rw [dig_div]

/-- Adding a number `K < 2^{g+1}` to a numeral with no digits at positions `≤ g`
(window `w ≥ g + 1`): no carries, the digit vectors add. -/
lemma local_add_small {w g : ℕ} (hgw : g + 1 ≤ w) (a : Fin w → ℕ) (ha : ∀ u, a u ≤ 1)
    (ha0 : ∀ u : Fin w, (u : ℕ) ≤ g → a u = 0) {K : ℕ} (hK : K < 2 ^ (g + 1)) :
    ∑ u, a u * 2 ^ (u : ℕ) + K < 2 ^ w ∧
      ∀ u : Fin w, dig (∑ u, a u * 2 ^ (u : ℕ) + K) u = a u + dig K u := by
  have hKw : K < 2 ^ w := hK.trans_le (Nat.pow_le_pow_right (by norm_num) hgw)
  have hKsum : K = ∑ u : Fin w, dig K u * 2 ^ (u : ℕ) := by
    rw [← mod_pow_eq_sum, Nat.mod_eq_of_lt hKw]
  have hdisj : ∀ u : Fin w, a u + dig K u ≤ 1 := by
    intro u
    by_cases hu : (u : ℕ) ≤ g
    · rw [ha0 u hu]; have := dig_lt_two K u; omega
    · rw [dig_of_lt hK (by omega)]; have := ha u; omega
  have hsum : ∑ u, a u * 2 ^ (u : ℕ) + K = ∑ u : Fin w, (a u + dig K u) * 2 ^ (u : ℕ) := by
    conv_lhs => rw [hKsum]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun u _ => by ring
  rw [hsum]
  exact digits_sum _ hdisj

/-- A digit of `k·v` for a bit `v`. -/
lemma dig_mul_bit (k v t : ℕ) (hv : v ≤ 1) : dig (k * v) t = dig k t * v := by
  interval_cases v <;> simp [dig]

/-- `H = 2^g` has the single digit `g`. -/
lemma dig_two_pow (g t : ℕ) : dig (2 ^ g) t = if t = g then 1 else 0 := by
  unfold dig
  rcases lt_trichotomy t g with h | h | h
  · rw [if_neg h.ne]
    obtain ⟨d, rfl⟩ : ∃ d, g = t + (d + 1) := ⟨g - t - 1, by omega⟩
    rw [pow_add, Nat.mul_div_cancel_left _ (by positivity), pow_succ]
    simp
  · subst h; simp
  · rw [if_neg h.ne', Nat.div_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) h)]

/-! ## Layouts -/

/-- `F₀` cyclic binary fragments, fragment `f` of `len f` bits in word `wd f`, and an
enumeration `e` of the bit sites (P1.tex l. 2600). -/
structure Layout (u : ℕ) where
  F₀ : ℕ
  n : ℕ
  wd : Fin F₀ → Fin u
  len : Fin F₀ → ℕ
  e : Fin n ≃ Σ f : Fin F₀, Fin (len f)

namespace Layout

variable {u : ℕ} (Λ : Layout u)

/-- The fragment of a site. -/
def frag (i : Fin Λ.n) : Fin Λ.F₀ := (Λ.e i).1

/-- The position of a site in its fragment. -/
def pos (i : Fin Λ.n) : ℕ := ((Λ.e i).2 : ℕ)

/-- The word of a site. -/
def word (i : Fin Λ.n) : Fin u := Λ.wd (Λ.frag i)

lemma pos_lt (i : Fin Λ.n) : Λ.pos i < Λ.len (Λ.frag i) := (Λ.e i).2.isLt

/-- The site at position `t` of fragment `f`. -/
def site (f : Fin Λ.F₀) (t : Fin (Λ.len f)) : Fin Λ.n := Λ.e.symm ⟨f, t⟩

@[simp] lemma frag_site (f : Fin Λ.F₀) (t : Fin (Λ.len f)) : Λ.frag (Λ.site f t) = f := by
  simp [frag, site]

@[simp] lemma pos_site (f : Fin Λ.F₀) (t : Fin (Λ.len f)) : Λ.pos (Λ.site f t) = t := by
  unfold pos site; rw [Equiv.apply_symm_apply]

lemma eq_site {i : Fin Λ.n} {f : Fin Λ.F₀} {t : Fin (Λ.len f)} (hf : Λ.frag i = f)
    (ht : Λ.pos i = t) : i = Λ.site f t := by
  rw [site, Equiv.eq_symm_apply]
  refine Sigma.ext hf ?_
  exact (Fin.heq_ext_iff (congrArg Λ.len hf)).2 ht

lemma site_frag_pos (i : Fin Λ.n) : Λ.site (Λ.frag i) ⟨Λ.pos i, Λ.pos_lt i⟩ = i :=
  (Λ.eq_site rfl rfl).symm

lemma site_inj {i i' : Fin Λ.n} (hf : Λ.frag i = Λ.frag i') (ht : Λ.pos i = Λ.pos i') :
    i = i' := by
  rw [Λ.eq_site (t := ⟨Λ.pos i', Λ.pos_lt i'⟩) hf ht, Λ.site_frag_pos]

/-- The group `X = ∏_f ℤ/2^{len f}`. -/
abbrev X := ∀ f : Fin Λ.F₀, ZMod (2 ^ Λ.len f)

/-- The binary digits of `x ∈ X`, one bit per site. -/
def bitsOf (x : Λ.X) : Fin Λ.n → ZMod 2 := fun i => (dig (x (Λ.frag i)).val (Λ.pos i) : ZMod 2)

/-- The numeral of fragment `f` with digits `β`. -/
def num (β : Fin Λ.n → ZMod 2) (f : Fin Λ.F₀) : ℕ :=
  ∑ t : Fin (Λ.len f), (β (Λ.site f t)).val * 2 ^ (t : ℕ)

lemma val_le_one (a : ZMod 2) : a.val ≤ 1 := by
  have := ZMod.val_lt a; omega

lemma num_lt (β : Fin Λ.n → ZMod 2) (f : Fin Λ.F₀) : Λ.num β f < 2 ^ Λ.len f :=
  (digits_sum (fun t : Fin (Λ.len f) => (β (Λ.site f t)).val) fun _ => val_le_one _).1

lemma dig_num (β : Fin Λ.n → ZMod 2) (f : Fin Λ.F₀) (t : Fin (Λ.len f)) :
    dig (Λ.num β f) t = (β (Λ.site f t)).val :=
  (digits_sum (fun t : Fin (Λ.len f) => (β (Λ.site f t)).val) fun _ => val_le_one _).2 t

lemma dig_num_ge (β : Fin Λ.n → ZMod 2) (f : Fin Λ.F₀) {t : ℕ} (ht : Λ.len f ≤ t) :
    dig (Λ.num β f) t = 0 := dig_of_lt (Λ.num_lt β f) ht

lemma dig_num_site (β : Fin Λ.n → ZMod 2) (i : Fin Λ.n) :
    dig (Λ.num β (Λ.frag i)) (Λ.pos i) = (β i).val := by
  have := Λ.dig_num β (Λ.frag i) ⟨Λ.pos i, Λ.pos_lt i⟩
  rw [Λ.site_frag_pos] at this
  exact this

/-- The element of `X` with digits `β`. -/
def xOf (β : Fin Λ.n → ZMod 2) : Λ.X := fun f => (Λ.num β f : ZMod (2 ^ Λ.len f))

lemma val_xOf (β : Fin Λ.n → ZMod 2) (f : Fin Λ.F₀) : (Λ.xOf β f).val = Λ.num β f := by
  simp only [xOf, ZMod.val_natCast]
  exact Nat.mod_eq_of_lt (Λ.num_lt β f)

lemma bitsOf_xOf (β : Fin Λ.n → ZMod 2) : Λ.bitsOf (Λ.xOf β) = β := by
  funext i
  simp only [bitsOf, val_xOf, dig_num_site, ZMod.natCast_val, ZMod.cast_id', id]

lemma xOf_bitsOf (x : Λ.X) : Λ.xOf (Λ.bitsOf x) = x := by
  funext f
  apply ZMod.val_injective
  rw [val_xOf]
  have h1 : Λ.num (Λ.bitsOf x) f = (x f).val % 2 ^ Λ.len f := by
    rw [mod_pow_eq_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    have key : ∀ i : Fin Λ.n, Λ.frag i = f →
        dig (x (Λ.frag i)).val (Λ.pos i) = dig (x f).val (Λ.pos i) := by
      rintro i rfl; rfl
    simp only [bitsOf]
    rw [key _ (Λ.frag_site f t), pos_site, ZMod.val_natCast,
      Nat.mod_eq_of_lt (dig_lt_two _ _)]
  rw [h1, Nat.mod_eq_of_lt (ZMod.val_lt _)]

/-- `bitsOf` as a bijection `X ≃ F₂^n`. -/
def bitsEquiv : Λ.X ≃ (Fin Λ.n → ZMod 2) where
  toFun := Λ.bitsOf
  invFun := Λ.xOf
  left_inv := Λ.xOf_bitsOf
  right_inv := Λ.bitsOf_xOf

/-- The projection of `X` onto the fragments of word `b`. -/
def wordProj (b : Fin u) : Λ.X →+ Λ.X where
  toFun x := fun f => if Λ.wd f = b then x f else 0
  map_zero' := by funext f; simp
  map_add' x y := by funext f; by_cases h : Λ.wd f = b <;> simp [h]

/-- Values of sums of numerals. -/
lemma val_xOf_add_sum {D : Type*} (s : Finset D) (β : Fin Λ.n → ZMod 2)
    (γ : D → Fin Λ.n → ZMod 2) (f : Fin Λ.F₀) :
    (Λ.xOf β f + ∑ d ∈ s, Λ.xOf (γ d) f).val =
      (Λ.num β f + ∑ d ∈ s, Λ.num (γ d) f) % 2 ^ Λ.len f := by
  simp only [xOf]
  rw [← ZMod.val_natCast, Nat.cast_add, Nat.cast_sum]

end Layout

/-! ## Pushforward of the uniform law by a surjective homomorphism -/

/-- If `φ : A → B` is a surjective homomorphism of finite abelian groups, the uniform law on `A`
pushes forward to the uniform law on `B`. -/
lemma expect_comp_surj {A B : Type*} [AddCommGroup A] [Fintype A] [AddCommGroup B] [Fintype B]
    [DecidableEq B] (φ : A →+ B) (hφ : Function.Surjective φ) (G : B → ℂ) :
    𝔼 a, G (φ a) = 𝔼 b, G b := by
  classical
  set c := (univ.filter fun a => φ a = 0).card
  have hfib : ∀ b, (univ.filter fun a => φ a = b).card = c := by
    intro b
    obtain ⟨a₀, rfl⟩ := hφ b
    refine Finset.card_nbij' (fun a => a - a₀) (fun a => a + a₀) ?_ ?_ ?_ ?_
    · intro a ha; simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_univ, true_and] at ha ⊢
      rw [map_sub, ha, sub_self]
    · intro a ha; simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_univ, true_and] at ha ⊢
      rw [map_add, ha, zero_add]
    · intro a _; simp
    · intro a _; simp
  have hsum : ∑ a, G (φ a) = ∑ b, (c : ℂ) * G b := by
    rw [← Finset.sum_fiberwise univ φ (fun a => G (φ a))]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_congr rfl (g := fun _ => G b) (fun a ha => by rw [(Finset.mem_filter.1 ha).2]),
      Finset.sum_const, hfib b, nsmul_eq_mul]
  have hcard : Fintype.card A = Fintype.card B * c := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := φ) (t := univ)
      (fun _ _ => Finset.mem_univ _)]
    simp only [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hc : (c : ℂ) ≠ 0 := by
    have : 0 < Fintype.card A := Fintype.card_pos
    rw [hcard] at this
    exact_mod_cast (Nat.pos_of_mul_pos_left this).ne'
  rw [Finset.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card, hsum, ← Finset.mul_sum,
    Finset.card_univ, Finset.card_univ, hcard]
  push_cast
  field_simp

end DigitSums.H1.TypeI
