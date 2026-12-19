import Mathlib
import DigitSums.H1.StructDecomp

/-!
# Paper 1 v4.3, `prop:struct-decomp` (ii): one-letter phases with few defects are light terms

The descent of Theorem `cor:base` ends ("Physical one-letter phases", v4.3 ll. 884-914) with
one-letter physical phases `e(∑_s f_s(ε_s(m))/r')` in radix `B = b^h` (letters `ε_s`):

> "A *defect* is a nonaffine digit function or an adjacent affine pair with slopes
> `u' ≠ bu (mod r)`. ... Let `K` count middle defects and set `K_0`. If `K > K_0` [heavy] ...
> On each defect-free run `[i,j)`, the linear exponent is constant plus
> `u_i(⌊m/b^i⌋ - b^{j-i}⌊m/b^j⌋) mod r`."

This file proves that step exactly (radix `B`, denominator `r'`): on a descent top cell
(letters `[0,L0) ∪ [L1,nB)` fixed), a one-letter phase with at most `K0` middle defects equals a
`LightTerm` with at most `K0` exceptional letters and at most `K0+1` runs, with a coefficient of
the same modulus (`oneLetter_eq_light`).  Hence the open node `DescentLightShape` reduces to the
shape of the descent's output before the defect split (`DescentOneLetterShape`), and
`prop:struct-decomp` (ii) follows from that (`struct_decomp_ii_frozen_of_oneLetter`,
`struct_decomp_ii_allWidths_of_oneLetter`).  Unconditional apart from that named node; no `sorry`.
-/

noncomputable section

namespace DigitSums.H1.StructDecomp

open scoped BigOperators Classical
open Finset DigitSums.H1.EndBlock

/-- The base-`B` letter `s` of `m`, `B = b^h`. -/
def letter (b h s m : ℕ) : ℕ := (m / (b ^ h) ^ s) % b ^ h

/-- A one-letter phase `c · e(∑_{s<nB} f_s(ε_s(m))/r')` in radix `b^h`. -/
structure OneLetterTerm where
  c : ℂ
  f : ℕ → ℕ → ℤ

def OneLetterTerm.eval (O : OneLetterTerm) (b h r' nB m : ℕ) : ℂ :=
  O.c * ee (((∑ s ∈ range nB, O.f s (letter b h s m) : ℤ) : ℝ) / (r' : ℝ))

section Defects

variable (B r' : ℕ) (f : ℕ → ℕ → ℤ)

/-- The digit function at letter `s` is affine (normalized: linear) mod `r'`. -/
def Affine (s : ℕ) : Prop := ∃ u : ℤ, ∀ d < B, (r' : ℤ) ∣ f s d - u * d

/-- A slope of an affine letter. -/
def slope (s : ℕ) : ℤ := if h : Affine B r' f s then h.choose else 0

/-- Slope break between letters `s-1` and `s`: `u_s ≢ B u_{s-1} (mod r')`. -/
def Break (s : ℕ) : Prop := ¬ (r' : ℤ) ∣ slope B r' f s - B * slope B r' f (s - 1)

/-- Middle defects in `[L0, L1)`: nonaffine letters and affine adjacent pairs with a slope break. -/
def defects (L0 L1 : ℕ) : Finset ℕ :=
  (Ico L0 L1).filter fun s => ¬ Affine B r' f s ∨
    (L0 < s ∧ Affine B r' f (s - 1) ∧ Affine B r' f s ∧ Break B r' f s)

/-- Run starts. -/
def starts (L0 L1 : ℕ) : Finset ℕ :=
  (Ico L0 L1).filter fun s => Affine B r' f s ∧ (s = L0 ∨ ¬ Affine B r' f (s - 1) ∨ Break B r' f s)

/-- Nonaffine middle letters (the exceptional letters). -/
def excL (L0 L1 : ℕ) : Finset ℕ := (Ico L0 L1).filter fun s => ¬ Affine B r' f s

lemma runEnd_exists (L0 L1 s : ℕ) :
    ∃ s', s < s' ∧ (L1 ≤ s' ∨ ¬ Affine B r' f s' ∨ s' ∈ starts B r' f L0 L1) :=
  ⟨max (s + 1) L1, by omega, Or.inl (le_max_right _ _)⟩

/-- End of the maximal run starting at `s`. -/
def runEnd (L0 L1 s : ℕ) : ℕ := Nat.find (runEnd_exists B r' f L0 L1 s)

variable {B r' f}

lemma slope_spec {s : ℕ} (h : Affine B r' f s) : ∀ d < B, (r' : ℤ) ∣ f s d - slope B r' f s * d := by
  unfold slope; rw [dif_pos h]; exact h.choose_spec

lemma lt_runEnd {L0 L1 s : ℕ} : s < runEnd B r' f L0 L1 s :=
  (Nat.find_spec (runEnd_exists B r' f L0 L1 s)).1

lemma runEnd_min {L0 L1 s s'' : ℕ} (h1 : s < s'') (h2 : s'' < runEnd B r' f L0 L1 s) :
    s'' < L1 ∧ Affine B r' f s'' ∧ s'' ∉ starts B r' f L0 L1 := by
  have := Nat.find_min (runEnd_exists B r' f L0 L1 s) h2
  push Not at this
  have h := this h1
  exact ⟨h.1, h.2.1, h.2.2⟩

lemma runEnd_le {L0 L1 s s' : ℕ} (h1 : s < s')
    (h2 : L1 ≤ s' ∨ ¬ Affine B r' f s' ∨ s' ∈ starts B r' f L0 L1) :
    runEnd B r' f L0 L1 s ≤ s' :=
  Nat.find_min' (runEnd_exists B r' f L0 L1 s) ⟨h1, h2⟩

lemma runEnd_le_L1 {L0 L1 s : ℕ} (hs : s < L1) : runEnd B r' f L0 L1 s ≤ L1 :=
  runEnd_le hs (Or.inl le_rfl)

lemma start_mem {L0 L1 s : ℕ} (hs : s ∈ starts B r' f L0 L1) :
    L0 ≤ s ∧ s < L1 ∧ Affine B r' f s := by
  simp only [starts, mem_filter, mem_Ico] at hs; exact ⟨hs.1.1, hs.1.2, hs.2.1⟩

/-- Letters of a run are affine middle letters. -/
lemma run_affine {L0 L1 s s'' : ℕ} (hs : s ∈ starts B r' f L0 L1)
    (h1 : s ≤ s'') (h2 : s'' < runEnd B r' f L0 L1 s) :
    L0 ≤ s'' ∧ s'' < L1 ∧ Affine B r' f s'' := by
  obtain ⟨a1, a2, a3⟩ := start_mem hs
  rcases eq_or_lt_of_le h1 with h | h
  · subst h; exact ⟨a1, a2, a3⟩
  · obtain ⟨b1, b2, _⟩ := runEnd_min h h2; exact ⟨by omega, b1, b2⟩

/-- Slope propagation along a run: `u_{s+k} ≡ B^k u_s (mod r')`. -/
lemma run_slope {L0 L1 s : ℕ} (hs : s ∈ starts B r' f L0 L1) :
    ∀ k, s + k < runEnd B r' f L0 L1 s →
      (r' : ℤ) ∣ slope B r' f (s + k) - slope B r' f s * (B : ℤ) ^ k := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have hk' : s + k < runEnd B r' f L0 L1 s := by omega
    have IH := ih hk'
    obtain ⟨_, hA, hnS⟩ := runEnd_min (L0 := L0) (L1 := L1) (s := s) (s'' := s + (k + 1))
      (by omega) hk
    obtain ⟨hL0, _, _⟩ := start_mem hs
    have hprev : Affine B r' f (s + k) := (run_affine hs (by omega) hk').2.2
    -- not a start, affine, not L0, previous affine ⇒ no break
    have hnb : ¬ Break B r' f (s + (k + 1)) := by
      intro hb
      apply hnS
      simp only [starts, mem_filter, mem_Ico]
      exact ⟨⟨by omega, (runEnd_min (L0 := L0) (L1 := L1) (s := s) (s'' := s + (k + 1))
        (by omega) hk).1⟩, hA, Or.inr (Or.inr hb)⟩
    unfold Break at hnb; push Not at hnb
    have e1 : s + (k + 1) - 1 = s + k := by omega
    rw [e1] at hnb
    have : slope B r' f (s + (k + 1)) - slope B r' f s * (B : ℤ) ^ (k + 1) =
        (slope B r' f (s + (k + 1)) - B * slope B r' f (s + k)) +
          B * (slope B r' f (s + k) - slope B r' f s * (B : ℤ) ^ k) := by ring
    rw [this]
    exact dvd_add hnb (dvd_mul_of_dvd_right IH _)

/-- Letter functions along a run: `f_{s+k}(d) ≡ u_s B^k d (mod r')`. -/
lemma run_f {L0 L1 s : ℕ} (hs : s ∈ starts B r' f L0 L1) {k : ℕ}
    (hk : s + k < runEnd B r' f L0 L1 s) (d : ℕ) (hd : d < B) :
    (r' : ℤ) ∣ f (s + k) d - slope B r' f s * (B : ℤ) ^ k * d := by
  have hA := (run_affine hs (by omega) hk).2.2
  have h1 := slope_spec hA d hd
  have h2 := run_slope hs k hk
  have : f (s + k) d - slope B r' f s * (B : ℤ) ^ k * d =
      (f (s + k) d - slope B r' f (s + k) * d) +
        (slope B r' f (s + k) - slope B r' f s * (B : ℤ) ^ k) * d := by ring
  rw [this]; exact dvd_add h1 (dvd_mul_of_dvd_left h2 _)

/-- Runs of distinct starts are disjoint: `s < s'` starts ⇒ `runEnd s ≤ s'`. -/
lemma runEnd_le_next {L0 L1 s s' : ℕ} (h : s < s') (hs' : s' ∈ starts B r' f L0 L1) :
    runEnd B r' f L0 L1 s ≤ s' := runEnd_le h (Or.inr (Or.inr hs'))

/-- Every affine middle letter lies in the run of some start. -/
lemma cover {L0 L1 : ℕ} : ∀ k, ∀ s'', s'' = L0 + k → s'' < L1 → Affine B r' f s'' →
    ∃ s ∈ starts B r' f L0 L1, s ≤ s'' ∧ s'' < runEnd B r' f L0 L1 s := by
  intro k
  induction k with
  | zero =>
    intro s'' hs hL1 hA
    refine ⟨s'', ?_, le_rfl, lt_runEnd⟩
    simp only [starts, mem_filter, mem_Ico]; exact ⟨⟨by omega, hL1⟩, hA, Or.inl (by omega)⟩
  | succ k ih =>
    intro s'' hs hL1 hA
    by_cases hS : s'' ∈ starts B r' f L0 L1
    · exact ⟨s'', hS, le_rfl, lt_runEnd⟩
    · have hnot : ¬ (s'' = L0 ∨ ¬ Affine B r' f (s'' - 1) ∨ Break B r' f s'') := by
        intro h; apply hS; simp only [starts, mem_filter, mem_Ico]
        exact ⟨⟨by omega, hL1⟩, hA, h⟩
      push Not at hnot
      obtain ⟨_, hprev, hnb⟩ := hnot
      obtain ⟨s, hsS, hss, hlt⟩ := ih (s'' - 1) (by omega) (by omega) hprev
      refine ⟨s, hsS, by omega, ?_⟩
      by_contra hge; push Not at hge
      have heq : runEnd B r' f L0 L1 s = s'' := by
        have := @lt_runEnd B r' f L0 L1 s
        omega
      have hspec := (Nat.find_spec (runEnd_exists B r' f L0 L1 s)).2
      change L1 ≤ runEnd B r' f L0 L1 s ∨ ¬ Affine B r' f (runEnd B r' f L0 L1 s) ∨
        runEnd B r' f L0 L1 s ∈ starts B r' f L0 L1 at hspec
      rw [heq] at hspec
      rcases hspec with h | h | h
      · omega
      · exact h hA
      · exact hS h

lemma cover' {L0 L1 s'' : ℕ} (h0 : L0 ≤ s'') (hL1 : s'' < L1) (hA : Affine B r' f s'') :
    ∃ s ∈ starts B r' f L0 L1, s ≤ s'' ∧ s'' < runEnd B r' f L0 L1 s :=
  cover (s'' - L0) s'' (by omega) hL1 hA

lemma excL_sub_defects (L0 L1 : ℕ) : excL B r' f L0 L1 ⊆ defects B r' f L0 L1 := by
  intro s hs
  simp only [excL, defects, mem_filter] at hs ⊢
  exact ⟨hs.1, Or.inl hs.2⟩

/-- `#starts ≤ #defects + 1`. -/
lemma card_starts_le (L0 L1 : ℕ) :
    (starts B r' f L0 L1).card ≤ (defects B r' f L0 L1).card + 1 := by
  have hsub : starts B r' f L0 L1 ⊆ insert L0 ((starts B r' f L0 L1).erase L0) := by
    intro s hs; by_cases h : s = L0
    · exact mem_insert.2 (Or.inl h)
    · exact mem_insert_of_mem (mem_erase.2 ⟨h, hs⟩)
  refine le_trans (card_le_card hsub) (le_trans (card_insert_le _ _) ?_)
  refine Nat.add_le_add_right ?_ 1
  let g : ℕ → ℕ := fun s => if Affine B r' f (s - 1) then s else s - 1
  refine card_le_card_of_injOn g ?_ ?_
  · intro s hs
    simp only [coe_erase, Set.mem_diff, mem_coe, Set.mem_singleton_iff] at hs
    obtain ⟨hs, hne⟩ := hs
    have hs' := hs
    simp only [starts, mem_filter, mem_Ico] at hs'
    obtain ⟨⟨h0, h1⟩, hA, hc⟩ := hs'
    simp only [mem_coe, defects, mem_filter, mem_Ico, g]
    by_cases hp : Affine B r' f (s - 1)
    · rw [if_pos hp]
      rcases hc with hc | hc | hc
      · exact absurd hc hne
      · exact absurd hp hc
      · exact ⟨⟨h0, h1⟩, Or.inr ⟨by omega, hp, hA, hc⟩⟩
    · rw [if_neg hp]
      exact ⟨⟨by omega, by omega⟩, Or.inl hp⟩
  · intro s hs s' hs' hgg
    simp only [coe_erase, Set.mem_diff, mem_coe, Set.mem_singleton_iff, starts, mem_filter,
      mem_Ico] at hs hs'
    simp only [g] at hgg
    obtain ⟨⟨⟨a0, _⟩, aA, _⟩, ane⟩ := hs
    obtain ⟨⟨⟨b0, _⟩, bA, _⟩, bne⟩ := hs'
    by_cases hp : Affine B r' f (s - 1) <;> by_cases hp' : Affine B r' f (s' - 1) <;>
      simp only [hp, hp', if_true, if_false] at hgg
    · exact hgg
    · -- s = s' - 1 with s affine but s'-1 not affine
      exfalso; apply hp'; rw [← hgg]; exact aA
    · exfalso; apply hp; rw [hgg]; exact bA
    · omega

end Defects

/-! ### The phase identity -/

lemma letter_eq_dig (b h s m : ℕ) : letter b h s m = dig (b ^ h) s m := rfl

/-- `ee` depends only on the numerator mod `r'`. -/
lemma ee_congr_mod {r' : ℕ} (hr : 0 < r') {x y : ℤ} (h : (r' : ℤ) ∣ x - y) :
    ee ((x : ℝ) / r') = ee ((y : ℝ) / r') := by
  obtain ⟨k, hk⟩ := h
  have : (x : ℝ) / r' = (y : ℝ) / r' + (k : ℝ) := by
    have hx : x = y + r' * k := by linarith
    rw [hx]; push_cast; field_simp
  rw [this, ee_add, ee_int, mul_one]

/-- The run sum is congruent to the run phase numerator. -/
lemma run_sum_congr {b h r' L0 L1 s : ℕ} {f : ℕ → ℕ → ℤ} (hB : 0 < b ^ h)
    (hs : s ∈ starts (b ^ h) r' f L0 L1) (m : ℕ) :
    (r' : ℤ) ∣ (∑ s'' ∈ Ico s (runEnd (b ^ h) r' f L0 L1 s), f s'' (letter b h s'' m)) -
      slope (b ^ h) r' f s *
        (((m / (b ^ h) ^ s) % (b ^ h) ^ (runEnd (b ^ h) r' f L0 L1 s - s) : ℕ) : ℤ) := by
  have hse : s < runEnd (b ^ h) r' f L0 L1 s := lt_runEnd
  rw [div_pow_mod_eq_bval, Nat.add_sub_cancel' hse.le, bval]
  push_cast
  rw [mul_sum, ← sum_sub_distrib]
  refine dvd_sum fun s'' hs'' => ?_
  rw [mem_Ico] at hs''
  have hk : s + (s'' - s) < runEnd (b ^ h) r' f L0 L1 s := by omega
  have h1 := run_f hs hk (letter b h s'' m) (Nat.mod_lt _ hB)
  rw [Nat.add_sub_cancel' hs''.1] at h1
  have e : f s'' (letter b h s'' m) - slope (b ^ h) r' f s * ((b : ℤ) ^ h) ^ (s'' - s) *
      (letter b h s'' m : ℤ) =
      f s'' (letter b h s'' m) - slope (b ^ h) r' f s *
        ((dig (b ^ h) s'' m : ℕ) * ((b : ℤ) ^ h) ^ (s'' - s)) := by
    rw [← letter_eq_dig]; ring
  push_cast at h1
  rw [← e]; exact h1

/-- Base-`b` positions of the descent cell's collar letters `[0,L0) ∪ [L1,nB)` (inside `[0,n)`). -/
def letterCollar (h n nB L0 L1 : ℕ) : Finset ℕ :=
  ((range L0 ∪ Ico L1 nB).biUnion fun s => Ico (h * s) (h * (s + 1))) ∩ range n

/-- The constant value of the collar letters' phase numerator on the cell with values `w`. -/
def OneLetterTerm.collarVal (O : OneLetterTerm) (b h n nB L0 L1 : ℕ) (w : ℕ → ℕ) : ℤ :=
  ∑ s ∈ range L0 ∪ Ico L1 nB,
    O.f s (∑ p ∈ Ico (h * s) (h * (s + 1)), (if p < n then w p else 0) * b ^ (p - h * s))

/-- The light term attached to a one-letter phase on a descent cell (values `w`). -/
@[reducible] def OneLetterTerm.toLight (O : OneLetterTerm) (b h r' n nB L0 L1 : ℕ) (w : ℕ → ℕ) : LightTerm where
  c := O.c * ee ((O.collarVal b h n nB L0 L1 w : ℝ) / r')
  E := excL (b ^ h) r' O.f L0 L1
  φ := fun ℓ x => ee ((O.f ℓ x : ℝ) / r')
  T := (starts (b ^ h) r' O.f L0 L1).card
  i := fun t => ((starts (b ^ h) r' O.f L0 L1).equivFin.symm t : ℕ)
  j := fun t => runEnd (b ^ h) r' O.f L0 L1 ((starts (b ^ h) r' O.f L0 L1).equivFin.symm t : ℕ)
  u := fun t => slope (b ^ h) r' O.f ((starts (b ^ h) r' O.f L0 L1).equivFin.symm t : ℕ)

namespace OneLetterTerm

variable (O : OneLetterTerm)

theorem toLight_valid (b h r' n nB L0 L1 : ℕ) (w : ℕ → ℕ) :
    (O.toLight b h r' n nB L0 L1 w).Valid where
  ij := fun t => lt_runEnd.le
  disj := by
    intro t t' htt
    set S := starts (b ^ h) r' O.f L0 L1
    have hne : ((S.equivFin.symm t : S) : ℕ) ≠ ((S.equivFin.symm t' : S) : ℕ) := by
      intro heq; apply htt; exact S.equivFin.symm.injective (Subtype.ext heq)
    rcases lt_or_gt_of_ne hne with hl | hl
    · exact Or.inl (runEnd_le_next hl (S.equivFin.symm t').2)
    · exact Or.inr (runEnd_le_next hl (S.equivFin.symm t).2)
  exc := by
    intro ℓ hℓ t ⟨h1, h2⟩
    simp only [excL, mem_filter] at hℓ h1 h2
    exact hℓ.2 (run_affine ((starts (b ^ h) r' O.f L0 L1).equivFin.symm t).2 h1 h2).2.2
  φle := fun ℓ x => by rw [norm_ee]

theorem toLight_norm_c (b h r' n nB L0 L1 : ℕ) (w : ℕ → ℕ) :
    ‖(O.toLight b h r' n nB L0 L1 w).c‖ = ‖O.c‖ := by
  rw [norm_mul, norm_ee, mul_one]

theorem toLight_card_E (b h r' n nB L0 L1 : ℕ) (w : ℕ → ℕ) :
    (O.toLight b h r' n nB L0 L1 w).E.card ≤ (defects (b ^ h) r' O.f L0 L1).card :=
  card_le_card (excL_sub_defects L0 L1)

theorem toLight_T (b h r' n nB L0 L1 : ℕ) (w : ℕ → ℕ) :
    (O.toLight b h r' n nB L0 L1 w).T ≤ (defects (b ^ h) r' O.f L0 L1).card + 1 :=
  card_starts_le L0 L1

/-- **The step "on each defect-free run the exponent is constant plus `u_i(⌊m/B^i⌋ -
B^{j-i}⌊m/B^j⌋)`"**: on the descent cell (collar letters fixed to `w`), the one-letter phase
equals the light term built from its exceptional letters and maximal defect-free runs. -/
theorem eval_eq_toLight {b h r' n nB L0 L1 : ℕ} (hb : 1 ≤ b) (hr : 0 < r') (hL : L0 ≤ L1)
    (hL1 : L1 ≤ nB) (w : ℕ → ℕ) {m : ℕ} (hm : m < b ^ n)
    (hZ : inZ b (letterCollar h n nB L0 L1) w m) :
    O.eval b h r' nB m = (O.toLight b h r' n nB L0 L1 w).eval b h r' m := by
  have hB : 0 < b ^ h := pow_pos hb h
  set S := starts (b ^ h) r' O.f L0 L1 with hSdef
  set F : ℕ → ℤ := fun s => O.f s (letter b h s m) with hF
  -- partition of the letters
  have hrange : range nB = (range L0 ∪ Ico L1 nB) ∪ Ico L0 L1 := by
    ext s; simp only [mem_range, mem_union, mem_Ico]; omega
  have hdisj : Disjoint (range L0 ∪ Ico L1 nB) (Ico L0 L1) := by
    rw [disjoint_left]; intro s h1 h2
    simp only [mem_range, mem_union, mem_Ico] at h1 h2; omega
  have haff : (Ico L0 L1).filter (fun s => Affine (b ^ h) r' O.f s) =
      S.biUnion fun s => Ico s (runEnd (b ^ h) r' O.f L0 L1 s) := by
    ext s''
    simp only [mem_filter, mem_Ico, mem_biUnion]
    constructor
    · rintro ⟨⟨h0, h1⟩, hA⟩
      obtain ⟨s, hs, hle, hlt⟩ := cover' h0 h1 hA
      exact ⟨s, hs, hle, hlt⟩
    · rintro ⟨s, hs, hle, hlt⟩
      obtain ⟨a, b', c'⟩ := run_affine hs hle hlt
      exact ⟨⟨a, b'⟩, c'⟩
  have hpd : (S : Set ℕ).PairwiseDisjoint fun s => Ico s (runEnd (b ^ h) r' O.f L0 L1 s) := by
    intro s hs s' hs' hne
    simp only [Function.onFun]
    rw [disjoint_left]; intro x hx hx'
    rw [mem_Ico] at hx hx'
    rcases lt_or_gt_of_ne hne with hl | hl
    · have := runEnd_le_next (f := O.f) (B := b ^ h) (r' := r') (L0 := L0) (L1 := L1) hl hs'
      omega
    · have := runEnd_le_next (f := O.f) (B := b ^ h) (r' := r') (L0 := L0) (L1 := L1) hl hs
      omega
  have hsum : (∑ s ∈ range nB, F s) = (∑ s ∈ range L0 ∪ Ico L1 nB, F s) +
      (∑ s ∈ excL (b ^ h) r' O.f L0 L1, F s) +
      ∑ s ∈ S, ∑ s'' ∈ Ico s (runEnd (b ^ h) r' O.f L0 L1 s), F s'' := by
    rw [hrange, sum_union hdisj, add_assoc]
    congr 1
    rw [← sum_filter_add_sum_filter_not (Ico L0 L1) (fun s => Affine (b ^ h) r' O.f s), add_comm,
      haff, sum_biUnion hpd]
    rfl
  -- collar part is the constant
  have hcol : (∑ s ∈ range L0 ∪ Ico L1 nB, F s) = O.collarVal b h n nB L0 L1 w := by
    unfold collarVal
    refine sum_congr rfl fun s hs => ?_
    simp only [hF]
    congr 1
    rw [letter, letter_eq_bval]
    apply bval_congr
    intro p hp
    by_cases hpn : p < n
    · rw [if_pos hpn]
      exact hZ p (mem_inter.2 ⟨mem_biUnion.2 ⟨s, hs, hp⟩, mem_range.2 hpn⟩)
    · rw [if_neg hpn]; exact dig_eq_zero_of_ge hb hm (by omega)
  -- run parts
  have hrun : ∀ s ∈ S, ee ((((∑ s'' ∈ Ico s (runEnd (b ^ h) r' O.f L0 L1 s), F s'') : ℤ) : ℝ) / r') =
      runPhase (b ^ h) (slope (b ^ h) r' O.f s) r' s (runEnd (b ^ h) r' O.f L0 L1 s) m := by
    intro s hs
    rw [ee_congr_mod hr (run_sum_congr hB hs m), runPhase,
      run_expr_eq_mod _ _ _ _ (lt_runEnd (B := b ^ h) (r' := r') (f := O.f) (L0 := L0)
        (L1 := L1) (s := s)).le]
    congr 1
    rw [Int.cast_mul, Int.cast_natCast]
  -- assemble
  have hee : ∀ (A : Finset ℕ) (G : ℕ → ℤ), ee ((((∑ s ∈ A, G s) : ℤ) : ℝ) / r') =
      ∏ s ∈ A, ee (((G s : ℤ) : ℝ) / r') := by
    intro A G
    rw [← ee_sum]; congr 1; push_cast; rw [sum_div]
  unfold eval LightTerm.eval
  simp only [toLight]
  rw [show (∑ s ∈ range nB, O.f s (letter b h s m)) = ∑ s ∈ range nB, F s from rfl, hsum, hcol]
  push_cast
  rw [add_div, add_div, ee_add, ee_add]
  rw [show ((∑ s ∈ excL (b ^ h) r' O.f L0 L1, (F s : ℝ)) / r') =
      (((∑ s ∈ excL (b ^ h) r' O.f L0 L1, F s : ℤ)) : ℝ) / r' by push_cast; rfl]
  rw [show ((∑ s ∈ S, ∑ s'' ∈ Ico s (runEnd (b ^ h) r' O.f L0 L1 s), (F s'' : ℝ)) / r') =
      (((∑ s ∈ S, ∑ s'' ∈ Ico s (runEnd (b ^ h) r' O.f L0 L1 s), F s'' : ℤ)) : ℝ) / r' by
        push_cast; rfl]
  rw [hee, hee]
  rw [prod_congr rfl fun s hs => hrun s hs]
  have hfin : (∏ t : Fin S.card, runPhase (b ^ h) (slope (b ^ h) r' O.f (S.equivFin.symm t : ℕ)) r'
      (S.equivFin.symm t : ℕ) (runEnd (b ^ h) r' O.f L0 L1 (S.equivFin.symm t : ℕ)) m) =
      ∏ s ∈ S, runPhase (b ^ h) (slope (b ^ h) r' O.f s) r' s
        (runEnd (b ^ h) r' O.f L0 L1 s) m := by
    rw [Equiv.prod_comp S.equivFin.symm
      (fun x : S => runPhase (b ^ h) (slope (b ^ h) r' O.f x) r' x
        (runEnd (b ^ h) r' O.f L0 L1 x) m)]
    exact prod_coe_sort S (fun s => runPhase (b ^ h) (slope (b ^ h) r' O.f s) r' s
        (runEnd (b ^ h) r' O.f L0 L1 s) m)
  rw [hfin]
  simp only [hF, letter]
  push_cast
  ring

end OneLetterTerm

/-! ### The open node in one-letter form, and `prop:struct-decomp` (ii) from it -/

/-- **Open node (descent output before the defect split).**  For every descent top cell (collar
letters `[0,L0) ∪ [L1,nB)` of radix `B = b^h` fixed to the values `w`), the light part `T`
agrees on the cell with a finite sum of one-letter phases `c · e(∑_s f_s(ε_s(m))/r')` each having
at most `K0` middle defects (the light branch `K ≤ K_0` of "Physical one-letter phases"), of
total coefficient mass `≤ Mass` (`= n^{O(k)}`: pattern count times Fourier mass). -/
def DescentOneLetterShape (b h n nB L0 L1 r' K0 : ℕ) (Mass : ℝ) (Tfun : ℕ → ℂ) : Prop :=
  ∀ w : ℕ → ℕ, ∃ (K : ℕ) (Ot : Fin K → OneLetterTerm),
    (∀ β, (defects (b ^ h) r' (Ot β).f L0 L1).card ≤ K0) ∧
    (∑ β, ‖(Ot β).c‖) ≤ Mass ∧
    ∀ m < b ^ n, inZ b (letterCollar h n nB L0 L1) w m → Tfun m = ∑ β, (Ot β).eval b h r' nB m

theorem lightShape_of_oneLetter {b h n nB L0 L1 rb r0 K0 : ℕ} (hb : 1 ≤ b) (hrb0 : 0 < rb)
    (hr0 : 0 < r0) (hL : L0 ≤ L1) (hL1 : L1 ≤ nB) {Mass : ℝ} {Tfun : ℕ → ℂ}
    (hD : DescentOneLetterShape b h n nB L0 L1 (rb * r0) K0 Mass Tfun) :
    DescentLightShape b h n rb r0 K0 (K0 + 1) (letterCollar h n nB L0 L1) Mass Tfun := by
  intro w
  obtain ⟨K, Ot, hdef, hmass, hT⟩ := hD w
  refine ⟨K, fun β => (Ot β).toLight b h (rb * r0) n nB L0 L1 w, fun β => ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · exact (Ot β).toLight_valid _ _ _ _ _ _ _ w
  · exact le_trans ((Ot β).toLight_card_E _ _ _ _ _ _ _ w) (hdef β)
  · have h1 := (Ot β).toLight_T b h (rb * r0) n nB L0 L1 w
    have h2 := hdef β
    show ((Ot β).toLight b h (rb * r0) n nB L0 L1 w).T ≤ K0 + 1
    omega
  · rw [sum_congr rfl fun β _ => (Ot β).toLight_norm_c b h (rb * r0) n nB L0 L1 w]
    exact hmass
  · intro m hm hZ
    rw [hT m hm hZ]
    exact sum_congr rfl fun β _ =>
      (Ot β).eval_eq_toLight hb (Nat.mul_pos hrb0 hr0) hL hL1 w hm hZ

lemma DescentLightShape.mono {b h n rb r0 Emax Tmax Emax' Tmax' : ℕ} {Zd : Finset ℕ}
    {Mass : ℝ} {Tfun : ℕ → ℂ} (hE : Emax ≤ Emax') (hT : Tmax ≤ Tmax')
    (hD : DescentLightShape b h n rb r0 Emax Tmax Zd Mass Tfun) :
    DescentLightShape b h n rb r0 Emax' Tmax' Zd Mass Tfun := by
  intro w
  obtain ⟨K, Lt, hv, hm, hT'⟩ := hD w
  exact ⟨K, Lt, fun β => ⟨(hv β).1, le_trans (hv β).2.1 hE, le_trans (hv β).2.2 hT⟩, hm, hT'⟩

/-- The descent cell's collar letters lie in the fine cell's base-`b` collars when
`h L0 ≤ c` and `n ≤ h L1 + c`. -/
lemma letterCollar_sub_collar {h n nB L0 L1 c : ℕ} (h0 : h * L0 ≤ c) (h1 : n ≤ h * L1 + c) :
    letterCollar h n nB L0 L1 ⊆ collar n c := by
  intro p hp
  simp only [letterCollar, mem_inter, mem_biUnion, mem_union, mem_range, mem_Ico] at hp
  obtain ⟨⟨s, hs, hp1, hp2⟩, hpn⟩ := hp
  simp only [collar, mem_union, mem_range, mem_Ico]
  rcases hs with hs | hs
  · left
    have : h * (s + 1) ≤ h * L0 := Nat.mul_le_mul_left h hs
    omega
  · right
    have : h * L1 ≤ h * s := Nat.mul_le_mul_left h hs.1
    omega

/-- **`prop:struct-decomp` (ii), repaired (every width `κ'`), from the one-letter output of the
descent.**  Hypotheses on the descent cell: collar letters `[0,L0) ∪ [L1,nB)` with
`h L0 ≤ ⌈κ'n⌉` and `n ≤ h L1 + ⌈κ'n⌉` (the descent's comparison collar inside the fine collar). -/
theorem struct_decomp_ii_allWidths_of_oneLetter {b h g n nB L0 L1 rb r0 K0 : ℕ} (hb : 1 ≤ b)
    (hrb : rb ∣ b ^ (h * g)) (hrb0 : 0 < rb) (hcop : Nat.Coprime r0 b) (hr0 : 0 < r0)
    (hL : L0 ≤ L1) (hL1 : L1 ≤ nB) {κ' : ℝ} (hκn : ⌈κ' * n⌉₊ ≤ n)
    (hc0 : h * L0 ≤ ⌈κ' * n⌉₊) (hc1 : n ≤ h * L1 + ⌈κ' * n⌉₊) {Mass : ℝ} {Tfun : ℕ → ℂ}
    (hD : DescentOneLetterShape b h n nB L0 L1 (rb * r0) K0 Mass Tfun) (w : ℕ → ℕ) :
    ∃ (ι : Type) (_ : Fintype ι) (coeff : ι → ℂ) (C : ι → TwCyl),
      (∀ m < b ^ n, (if inZ b (collar n ⌈κ' * n⌉₊) w m then Tfun m else 0) =
        ∑ α, coeff α * (C α).g b m) ∧
      (∀ α, IsEndBlockCyl b n ⌈κ' * n⌉₊ (h * K0 + h * g * (K0 + 1)) (K0 + 1) (rb * r0) (C α)) ∧
      (0 < ⌈κ' * n⌉₊ → ∀ α, (C α).dv 0 = w 0) ∧
      (∑ α, ‖coeff α‖ * (cardZ b n (C α).Z (C α).dv : ℝ)) ≤
        Mass * (cardZ b n (collar n ⌈κ' * n⌉₊) w : ℝ) :=
  terminal_partition hb hκn (letterCollar_sub_collar hc0 hc1) hrb hrb0 hcop hr0
    (lightShape_of_oneLetter hb hrb0 hr0 hL hL1 hD) w

/-- **`prop:struct-decomp` (ii), frozen statement (width `κ_*(b)`), from the one-letter output
of the descent**, with the paper's counts `≤ h(g+2)(K_0+1)` interior prescribed digits and
`≤ K_0+1` runs (both `≤ n^{0.4}` once `h(g+2)(K_0+1) ≤ n^{0.4}`).  Obtained from the
all-widths theorem at `κ' = κ_*(b)`. -/
theorem struct_decomp_ii_frozen_of_oneLetter {b h g n nB L0 L1 rb r0 K0 : ℕ} (hb : 1 ≤ b)
    (hrb : rb ∣ b ^ (h * g)) (hrb0 : 0 < rb) (hcop : Nat.Coprime r0 b) (hr0 : 0 < r0)
    (hL : L0 ≤ L1) (hL1 : L1 ≤ nB)
    (hc0 : h * L0 ≤ ⌈DigitSums.H1.FullLevel.kappaStar b * n⌉₊)
    (hc1 : n ≤ h * L1 + ⌈DigitSums.H1.FullLevel.kappaStar b * n⌉₊) {Mass : ℝ} {Tfun : ℕ → ℂ}
    (hD : DescentOneLetterShape b h n nB L0 L1 (rb * r0) K0 Mass Tfun) (w : ℕ → ℕ) :
    let c := ⌈DigitSums.H1.FullLevel.kappaStar b * n⌉₊
    ∃ (ι : Type) (_ : Fintype ι) (coeff : ι → ℂ) (C : ι → TwCyl),
      (∀ m < b ^ n, (if inZ b (collar n c) w m then Tfun m else 0) =
        ∑ α, coeff α * (C α).g b m) ∧
      (∀ α, IsEndBlockCyl b n c (h * (g + 2) * (K0 + 1)) (K0 + 1) (rb * r0) (C α)) ∧
      (0 < c → ∀ α, (C α).dv 0 = w 0) ∧
      (∑ α, ‖coeff α‖ * (cardZ b n (C α).Z (C α).dv : ℝ)) ≤
        Mass * (cardZ b n (collar n c) w : ℝ) := by
  intro c
  have hκn : c ≤ n := by
    apply Nat.ceil_le.2
    calc DigitSums.H1.FullLevel.kappaStar b * n ≤ 1 * n :=
          mul_le_mul_of_nonneg_right (kappaStar_le_one b) (Nat.cast_nonneg n)
      _ = n := one_mul _
  obtain ⟨ι, hι, coeff, C, h1, h2, h3, h4⟩ :=
    struct_decomp_ii_allWidths_of_oneLetter hb hrb hrb0 hcop hr0 hL hL1 hκn hc0 hc1 hD w
  refine ⟨ι, hι, coeff, C, h1, fun α => ?_, h3, h4⟩
  have hc := h2 α
  refine ⟨hc.Zsub, hc.collar_sub, le_trans hc.interior ?_, hc.runs, hc.disj, hc.free,
    hc.inside, hc.cop, hc.dvd, hc.pos⟩
  have : h * K0 + h * g * (K0 + 1) ≤ h * (g + 2) * (K0 + 1) := by nlinarith
  exact this

/-- Non-vacuity of the one-letter open node: any single one-letter phase with at most `K0`
middle defects satisfies it. -/
theorem descentOneLetterShape_single (b h n nB L0 L1 r' K0 : ℕ) (O : OneLetterTerm)
    (hO : (defects (b ^ h) r' O.f L0 L1).card ≤ K0) :
    DescentOneLetterShape b h n nB L0 L1 r' K0 ‖O.c‖ (fun m => O.eval b h r' nB m) :=
  fun _ => ⟨1, fun _ => O, fun _ => hO, by simp, fun m _ _ => by simp⟩

end DigitSums.H1.StructDecomp
