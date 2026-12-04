import DigitSums.D9Balance

/-!
# D9: valid carry sequences, `lem:interval` in full, and consequences

Paper: `papers/D9-carries/carries_every_base.tex`, Section 2.
Continues `DigitSums/D9Balance.lean` (which is not modified).

* `def:carry`: `Valid`, `tList`, `wOf`, `varpi` (= `ϖ`), `cnum` (= `c(ε)`), with carry lists
  `[ε_0, …, ε_{k+1}]` against `Nat.digits g M = [m_0, …, m_k]`.
* `lem:interval` in full: `carrySeq_valid` (carries form a valid sequence), `P_main` /
  `lem_interval_seq` (the pairs with carry sequence `ε` number `∏(w_i+1)`, and `s(x)-s(y)` takes
  exactly the values `|D| ≤ ϖ(ε)`, `D ≡ s(M)+(g-1)c(ε)`), `lem_interval_endpoint` (the last sentence
  with the endpoint `ϖ_π(M)`).
* `criterion_varpi`: `thm:criterion` with the paper's `ϖ_π`.
* `lem:flip`: `flip_a`, `flip_b`, `flip_c`.
* `thm:structure`(i),(ii): `structure_i`, `structure_ii`.
-/

namespace DigitSums

namespace D9

open Finset

/-! ## Valid carry sequences (`def:carry`) -/

/-- `t_i = m_i - ε_i + g ε_{i+1}` for a digit list `[m_0,…,m_k]` and a carry list
`[ε_0,…,ε_{k+1}]`. -/
def tList (g : ℕ) : List ℕ → List ℕ → List ℤ
  | m :: ds, e :: e' :: es => ((m : ℤ) - e + g * e') :: tList g ds (e' :: es)
  | _, _ => []

/-- Validity of `[ε_0,…,ε_{k+1}]` for the digits `[m_0,…,m_k]`, with `ε_0` free (it is the
incoming carry); `ε_{k+1} = 0`, entries in `{0,1}`, and for no `i ≤ k` is
`(ε_i, ε_{i+1}) = (0,1)` with `m_i = g-1`, or `(1,0)` with `m_i = 0`. -/
def validAux (g : ℕ) : List ℕ → List ℕ → Prop
  | [], [e] => e = 0
  | m :: ds, e :: e' :: es => e ≤ 1 ∧ e' ≤ 1 ∧ ¬(e = 0 ∧ e' = 1 ∧ m = g - 1) ∧
      ¬(e = 1 ∧ e' = 0 ∧ m = 0) ∧ validAux g ds (e' :: es)
  | _, _ => False

/-- `ε` is *valid for `M`* (`def:carry`): `ε ∈ {0,1}^{k+2}`, `ε_0 = ε_{k+1} = 0`, and the pair
conditions.  Here `k + 1` is the number of base-`g` digits of `M` (for `M = 0` the only valid
sequence is `[0]`, matching `ϖ_0(0) = 0`, `ϖ_1(0) = -∞`). -/
def Valid (g M : ℕ) (ε : List ℕ) : Prop := ε.head? = some 0 ∧ validAux g (Nat.digits g M) ε

/-- `w = min(t, 2g-2-t)`. -/
def wOf (g : ℕ) (t : ℤ) : ℤ := min t (2 * g - 2 - t)

/-- `ϖ(ε) = ∑_{i ≤ k} w_i`. -/
def varpi (g M : ℕ) (ε : List ℕ) : ℤ := ((tList g (Nat.digits g M) ε).map (wOf g)).sum

/-- `c(ε) = ∑_{i=1}^{k} ε_i` (`= ε.sum`, since `ε_0 = ε_{k+1} = 0`). -/
def cnum (ε : List ℕ) : ℕ := ε.sum

/-! ## The carry sequence of an addition -/

/-- The carry sequence `[ε_0, ε_1, …, ε_{k+1}]` of the addition `x + (M - c - x) + c = M`
(incoming carry `ε_0 = c`). -/
def carrySeq (g : ℕ) (M c x : ℕ) : List ℕ :=
  if _h : M = 0 ∨ g ≤ 1 then [c] else
    c :: carrySeq g (M / g) ((x % g + (M - c - x) % g + c) / g) (x / g)
termination_by M
decreasing_by exact Nat.div_lt_self (by omega) (by omega)

theorem carrySeq_zero (g c x : ℕ) : carrySeq g 0 c x = [c] := by
  rw [carrySeq]; simp

theorem carrySeq_pos {g : ℕ} (hg : 2 ≤ g) {M : ℕ} (hM : 0 < M) (c x : ℕ) :
    carrySeq g M c x = c :: carrySeq g (M / g) ((x % g + (M - c - x) % g + c) / g) (x / g) := by
  rw [carrySeq]; simp only [show ¬(M = 0 ∨ g ≤ 1) by omega, ↓reduceDIte]

theorem carrySeq_head (g M c x : ℕ) : ∃ l, carrySeq g M c x = c :: l := by
  rw [carrySeq]
  split_ifs
  · exact ⟨[], rfl⟩
  · exact ⟨_, rfl⟩

/-- Digit-level step: for `x = x_0 + g a`, the addition with incoming carry `c` and carry
`e` out of position `0` and the rest given by `es`. -/
theorem step_iff {g : ℕ} (hg : 2 ≤ g) {M : ℕ} (hM : 0 < M) {c e x0 : ℕ}
    (hx0 : x0 < g) (es : List ℕ) (a : ℕ) :
    (x0 + g * a + c ≤ M ∧ carrySeq g M c (x0 + g * a) = c :: e :: es) ↔
      (x0 + c ≤ M % g + g * e ∧ M % g + g * e < x0 + c + g ∧ a + e ≤ M / g ∧
        carrySeq g (M / g) e a = e :: es) := by
  have hgpos : 0 < g := by omega
  have hn := Nat.mod_add_div M g
  have hm0 := Nat.mod_lt M hgpos
  have hxm : (x0 + g * a) % g = x0 := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx0]
  have hxd : (x0 + g * a) / g = a := by
    rw [Nat.add_mul_div_left _ _ hgpos, Nat.div_eq_of_lt hx0, zero_add]
  constructor
  · rintro ⟨hle, hseq⟩
    obtain ⟨y0, y', hy0, hyeq⟩ : ∃ y0 y', y0 < g ∧ M - c - (x0 + g * a) = y0 + g * y' :=
      ⟨_, _, Nat.mod_lt _ hgpos, (Nat.mod_add_div _ g).symm⟩
    rw [carrySeq_pos hg hM, hxm, hxd, hyeq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hy0]
      at hseq
    have hseq' := (List.cons.inj hseq).2
    obtain ⟨l, hl⟩ := carrySeq_head g (M / g) ((x0 + y0 + c) / g) a
    have hE : (x0 + y0 + c) / g = e := by
      rw [hl] at hseq'; exact (List.cons.inj hseq').1
    have hdiv := Nat.mod_add_div (x0 + y0 + c) g
    rw [hE] at hdiv
    have hr := Nat.mod_lt (x0 + y0 + c) hgpos
    have hMeq : M = (x0 + y0 + c) + g * (a + y') := by rw [mul_add]; omega
    have hm : M % g = (x0 + y0 + c) % g := by rw [hMeq, Nat.add_mul_mod_self_left]
    have hM' : M / g = e + a + y' := by
      rw [hMeq, Nat.add_mul_div_left _ _ hgpos, hE]; ring
    refine ⟨by omega, by omega, by omega, ?_⟩
    rwa [hE] at hseq'
  · rintro ⟨h1, h2, h3, h4⟩
    have hy : M - c - (x0 + g * a) = (M % g + g * e - c - x0) + g * (M / g - e - a) := by
      have : g * (M / g) = g * (M / g - e - a) + g * e + g * a := by
        rw [← mul_add, ← mul_add]; congr 1; omega
      omega
    have hy0 : M % g + g * e - c - x0 < g := by omega
    have hle : x0 + g * a + c ≤ M := by
      have : g * (a + e) ≤ g * (M / g) := Nat.mul_le_mul_left _ h3
      rw [mul_add] at this; omega
    refine ⟨hle, ?_⟩
    rw [carrySeq_pos hg hM, hxm, hxd, hy, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hy0,
      show x0 + (M % g + g * e - c - x0) + c = M % g + g * e by omega,
      Nat.add_mul_div_left _ _ hgpos, Nat.div_eq_of_lt hm0, zero_add, h4]

theorem y_decomp {g M c e x0 a : ℕ} (h1 : x0 + c ≤ M % g + g * e) (h3 : a + e ≤ M / g) :
    M - c - (x0 + g * a) = (M % g + g * e - c - x0) + g * (M / g - e - a) := by
  have hn := Nat.mod_add_div M g
  have : g * (M / g) = g * (M / g - e - a) + g * e + g * a := by
    rw [← mul_add, ← mul_add]; congr 1; omega
  omega

/-- The `x` (equivalently the pairs `(x, M - c - x)`) whose addition has carry sequence
`c :: es`. -/
def Pset (g M c : ℕ) (es : List ℕ) : Finset ℕ :=
  (range (M + 1)).filter (fun x => x + c ≤ M ∧ carrySeq g M c x = c :: es)

/-- The values of `s(x) - s(y)` over these pairs. -/
def Vals (g M c : ℕ) (es : List ℕ) : Set ℤ :=
  {D | ∃ x ∈ Pset g M c es, (sg g x : ℤ) - sg g (M - c - x) = D}

/-- The digits `x_0` compatible with `x_0 + y_0 + c = m_0 + g e`, `0 ≤ y_0 ≤ g-1`. -/
def compat (g m0 c e x0 : ℕ) : Prop := x0 + c ≤ m0 + g * e ∧ m0 + g * e < x0 + c + g

instance (g m0 c e x0 : ℕ) : Decidable (compat g m0 c e x0) := by unfold compat; infer_instance

theorem card_Pset_step {g : ℕ} (hg : 2 ≤ g) {M : ℕ} (hM : 0 < M) (c e : ℕ) (es : List ℕ) :
    (Pset g M c (e :: es)).card =
      ((range g).filter (compat g (M % g) c e)).card * (Pset g (M / g) e es).card := by
  have hgpos : 0 < g := by omega
  have hn := Nat.mod_add_div M g
  unfold Pset
  rw [card_filter]
  have hsub : range (M + 1) ⊆ range (g * (M / g + 1)) := by
    intro x hx; simp only [mem_range] at hx ⊢; rw [mul_add]
    have := Nat.mod_lt M hgpos; omega
  rw [sum_subset hsub (fun x _ hx => by
    simp only [mem_range, not_lt] at hx
    simp only [ite_eq_right_iff]; omega)]
  rw [sum_range_mul_split, sum_comm, card_filter, sum_mul]
  refine sum_congr rfl fun x0 hx0 => ?_
  have hx0' := mem_range.mp hx0
  rw [card_filter]
  by_cases hc : compat g (M % g) c e x0
  · simp only [hc, ↓reduceIte, one_mul]
    refine sum_congr rfl fun a _ => if_congr ?_ rfl rfl
    rw [step_iff hg hM hx0' es a]
    unfold compat at hc
    constructor
    · rintro ⟨-, -, h3, h4⟩; exact ⟨h3, h4⟩
    · rintro ⟨h3, h4⟩; exact ⟨hc.1, hc.2, h3, h4⟩
  · simp only [hc, ↓reduceIte, zero_mul]
    refine sum_eq_zero fun a _ => ?_
    refine ite_eq_right_iff.mpr fun h => absurd h ?_
    rw [step_iff hg hM hx0' es a]
    rintro ⟨h1, h2, -, -⟩; exact hc ⟨h1, h2⟩

theorem vals_step {g : ℕ} (hg : 2 ≤ g) {M : ℕ} (hM : 0 < M) (c e : ℕ) (es : List ℕ) (D : ℤ) :
    D ∈ Vals g M c (e :: es) ↔ ∃ x0 < g, compat g (M % g) c e x0 ∧
      ∃ D' ∈ Vals g (M / g) e es,
        D = ((x0 : ℤ) - ((M % g + g * e - c - x0 : ℕ) : ℤ)) + D' := by
  have hgpos : 0 < g := by omega
  constructor
  · rintro ⟨x, hx, rfl⟩
    unfold Pset at hx
    rw [mem_filter] at hx
    obtain ⟨-, hx⟩ := hx
    obtain ⟨x0, a, hx0, rfl⟩ : ∃ x0 a, x0 < g ∧ x = x0 + g * a :=
      ⟨x % g, x / g, Nat.mod_lt _ hgpos, (Nat.mod_add_div x g).symm⟩
    obtain ⟨h1, h2, h3, h4⟩ := (step_iff hg hM hx0 es a).1 hx
    refine ⟨x0, hx0, ⟨h1, h2⟩, (sg g a : ℤ) - sg g (M / g - e - a), ⟨a, ?_, ?_⟩, ?_⟩
    · unfold Pset; rw [mem_filter, mem_range]; exact ⟨by omega, h3, h4⟩
    · rfl
    · rw [y_decomp h1 h3, sg_step hg hx0, sg_step hg (by omega)]
      push_cast; ring
  · rintro ⟨x0, hx0, ⟨h1, h2⟩, D', ⟨a, ha, rfl⟩, rfl⟩
    unfold Pset at ha
    rw [mem_filter, mem_range] at ha
    obtain ⟨-, h3, h4⟩ := ha
    refine ⟨x0 + g * a, ?_, ?_⟩
    · unfold Pset; rw [mem_filter, mem_range]
      have := (step_iff hg hM hx0 es a).2 ⟨h1, h2, h3, h4⟩
      exact ⟨by omega, this⟩
    · rw [y_decomp h1 h3, sg_step hg hx0, sg_step hg (by omega)]
      push_cast; ring

/-- Minkowski sum of `{-w, -w+2, …, w}` with a parity interval `{|D'| ≤ W, D' ≡ p}`. -/
theorem mink (w W p D : ℤ) (hw : 0 ≤ w) (hW : 0 ≤ W) (hWp : (W - p) % 2 = 0) :
    (∃ j : ℤ, 0 ≤ j ∧ j ≤ w ∧ ∃ D', (|D'| ≤ W ∧ (D' - p) % 2 = 0) ∧ D = 2 * j - w + D') ↔
      (|D| ≤ w + W ∧ (D - w - p) % 2 = 0) := by
  constructor
  · rintro ⟨j, hj0, hjw, D', ⟨hD', hp⟩, rfl⟩
    rw [abs_le] at hD' ⊢
    omega
  · rintro ⟨hD, hp⟩
    rw [abs_le] at hD
    by_cases hc : D + w ≤ W
    · refine ⟨0, le_refl _, hw, D + w, ⟨?_, by omega⟩, by ring⟩
      rw [abs_le]; omega
    · refine ⟨(D + w - W) / 2, by omega, by omega, D + w - 2 * ((D + w - W) / 2), ⟨?_, by omega⟩,
        by ring⟩
      rw [abs_le]; omega

theorem card_compat {g : ℕ} (hg : 2 ≤ g) (m0 c e : ℕ) (hle : c ≤ m0 + g * e)
    (hup : m0 + g * e - c ≤ 2 * g - 2) :
    (((range g).filter (compat g m0 c e)).card : ℤ) = wOf g ((m0 : ℤ) - c + g * e) + 1 := by
  have : (range g).filter (compat g m0 c e) =
      Icc (m0 + g * e - c - (g - 1)) (min (g - 1) (m0 + g * e - c)) := by
    ext x0
    simp only [mem_filter, mem_range, mem_Icc, compat]
    omega
  rw [this, Nat.card_Icc]
  unfold wOf
  have h1 : ((g * e : ℕ) : ℤ) = (g : ℤ) * e := by push_cast; ring
  omega

theorem wOf_nonneg {g : ℕ} {t : ℤ} (h0 : 0 ≤ t) (h1 : t ≤ 2 * g - 2) : 0 ≤ wOf g t := by
  unfold wOf; omega

/-- **Lemma `lem:interval`, second statement**, in the general form with incoming carry
`ε_0 = c` (the paper's case is `c = 0`).  For a valid `ε = c :: es`, the `x` with carry sequence
`ε` number `∏ (w_i + 1)`; `s(x) - s(y)` takes on them exactly the values `D` with `|D| ≤ ϖ(ε)` and
`D ≡ ∑ t_i (mod 2)`; moreover `ϖ(ε) ≥ 0` and `ϖ(ε) ≡ ∑ t_i`. -/
theorem P_main {g : ℕ} (hg : 2 ≤ g) (M : ℕ) : ∀ (c : ℕ) (es : List ℕ),
    validAux g (Nat.digits g M) (c :: es) →
      ((Pset g M c es).card : ℤ) =
          ((tList g (Nat.digits g M) (c :: es)).map (fun t => wOf g t + 1)).prod ∧
      (∀ D, D ∈ Vals g M c es ↔
          |D| ≤ ((tList g (Nat.digits g M) (c :: es)).map (wOf g)).sum ∧
          (D - (tList g (Nat.digits g M) (c :: es)).sum) % 2 = 0) ∧
      0 ≤ ((tList g (Nat.digits g M) (c :: es)).map (wOf g)).sum ∧
      (((tList g (Nat.digits g M) (c :: es)).map (wOf g)).sum -
          (tList g (Nat.digits g M) (c :: es)).sum) % 2 = 0 := by
  induction M using Nat.strong_induction_on with
  | _ M ih =>
    intro c es hv
    rcases Nat.eq_zero_or_pos M with h0 | hpos
    · subst h0
      rw [Nat.digits_zero] at hv ⊢
      rcases es with _ | ⟨e, es⟩
      · simp only [validAux] at hv
        subst hv
        have hP : Pset g 0 0 [] = {0} := by
          ext x; simp [Pset, carrySeq_zero]
        refine ⟨by simp [hP, tList], fun D => ?_, by simp [tList], by simp [tList]⟩
        simp only [tList, List.map_nil, List.sum_nil, Vals, hP, mem_singleton,
          exists_eq_left, sg_zero, Nat.sub_zero, Nat.cast_zero, sub_zero, Set.mem_ofPred_eq]
        constructor
        · rintro rfl; simp
        · rintro ⟨h, -⟩; rw [abs_le] at h; omega
      · simp [validAux] at hv
    · have hdig : Nat.digits g M = M % g :: Nat.digits g (M / g) :=
        Nat.digits_def' (by omega) hpos
      rw [hdig] at hv ⊢
      rcases es with _ | ⟨e, es⟩
      · simp [validAux] at hv
      obtain ⟨hc, he, hno1, hno2, hv'⟩ := hv
      have hlt : M / g < M := Nat.div_lt_self hpos (by omega)
      obtain ⟨ihc, ihv, ihw, ihp⟩ := ih (M / g) hlt e es hv'
      have hm0 := Nat.mod_lt M (show 0 < g by omega)
      -- t_0 in range
      have ht0 : c ≤ M % g + g * e ∧ M % g + g * e - c ≤ 2 * g - 2 := by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp he with h | h <;> subst h <;> omega
      simp only [tList, List.map_cons, List.prod_cons, List.sum_cons]
      set T' := tList g (Nat.digits g (M / g)) (e :: es)
      have ht0Z : ((M % g + g * e - c : ℕ) : ℤ) = (M % g : ℕ) - c + g * e := by
        push_cast [Nat.cast_sub ht0.1]; ring
      have hw0 := wOf_nonneg (g := g) (t := (M % g : ℕ) - c + g * e) (by omega) (by omega)
      have hwpar : (wOf g ((M % g : ℕ) - c + g * e) - ((M % g : ℕ) - c + g * e)) % 2 = 0 := by
        unfold wOf; omega
      refine ⟨?_, fun D => ?_, by omega, ?_⟩
      · rw [card_Pset_step hg hpos, Nat.cast_mul, card_compat hg _ _ _ ht0.1 ht0.2, ihc]
      · rw [vals_step hg hpos]
        have hmk := mink (wOf g ((M % g : ℕ) - c + g * e)) (T'.map (wOf g)).sum T'.sum D hw0
          ihw ihp
        constructor
        · rintro ⟨x0, hx0, ⟨h1, h2⟩, D', hD', rfl⟩
          rw [ihv] at hD'
          have := hmk.1 ⟨(x0 : ℤ) - (M % g + g * e - c - (g - 1) : ℕ), by omega, by
            unfold wOf; omega, D', hD', by unfold wOf; omega⟩
          exact ⟨this.1, by omega⟩
        · rintro ⟨hD, hp⟩
          obtain ⟨j, hj0, hjw, D', hD', hDeq⟩ := hmk.2 ⟨hD, by omega⟩
          refine ⟨(M % g + g * e - c - (g - 1)) + j.toNat, by unfold wOf at hjw; omega,
            ⟨by unfold wOf at hjw; omega, by unfold wOf at hjw; omega⟩, D', (ihv D').2 hD', ?_⟩
          rw [hDeq]
          unfold wOf at hjw ⊢
          omega
      · omega

/-- Arithmetic of one digit of the addition `x + y + c = M`. -/
theorem digit_arith {g : ℕ} (hg : 2 ≤ g) {M c x0 y0 a y' : ℕ} (hc : c ≤ 1) (hx0 : x0 < g)
    (hy0 : y0 < g) (hM : M = x0 + g * a + (y0 + g * y') + c) :
    (x0 + y0 + c) / g ≤ 1 ∧ M % g = (x0 + y0 + c) % g ∧ M / g = (x0 + y0 + c) / g + a + y' := by
  have hgpos : 0 < g := by omega
  have hMeq : M = (x0 + y0 + c) + g * (a + y') := by rw [mul_add]; omega
  refine ⟨?_, by rw [hMeq, Nat.add_mul_mod_self_left], ?_⟩
  · apply Nat.le_of_lt_succ; rw [Nat.div_lt_iff_lt_mul hgpos]; omega
  · rw [hMeq, Nat.add_mul_div_left _ _ hgpos]; ring

/-- **Lemma `lem:interval`, first statement**: the carries of an addition form a valid
sequence (general incoming carry `c ≤ 1`). -/
theorem carrySeq_valid {g : ℕ} (hg : 2 ≤ g) (M : ℕ) :
    ∀ c x, c ≤ 1 → x + c ≤ M → validAux g (Nat.digits g M) (carrySeq g M c x) := by
  induction M using Nat.strong_induction_on with
  | _ M ih =>
    intro c x hc hx
    rcases Nat.eq_zero_or_pos M with h0 | hpos
    · subst h0
      rw [Nat.digits_zero, carrySeq_zero]
      simp only [validAux]; omega
    · have hgpos : 0 < g := by omega
      obtain ⟨x0, a, hx0, rfl⟩ : ∃ x0 a, x0 < g ∧ x = x0 + g * a :=
        ⟨x % g, x / g, Nat.mod_lt _ hgpos, (Nat.mod_add_div x g).symm⟩
      obtain ⟨l, hl⟩ := carrySeq_head g M c (x0 + g * a)
      have hl' := hl
      rw [carrySeq_pos hg hpos] at hl'
      have hl'' := (List.cons.inj hl').2
      obtain ⟨l2, hl2⟩ := carrySeq_head g (M / g) (((x0 + g * a) % g + (M - c - (x0 + g * a)) % g + c) / g) ((x0 + g * a) / g)
      set e := ((x0 + g * a) % g + (M - c - (x0 + g * a)) % g + c) / g with he
      rw [hl2] at hl''
      rw [← hl''] at hl
      have he1 : e ≤ 1 := by
        rw [he]; apply Nat.le_of_lt_succ; rw [Nat.div_lt_iff_lt_mul hgpos]
        have := Nat.mod_lt (x0 + g * a) hgpos
        have := Nat.mod_lt (M - c - (x0 + g * a)) hgpos
        omega
      obtain ⟨h1, h2, h3, h4⟩ := (step_iff hg hpos hx0 l2 a).1 ⟨hx, hl⟩
      rw [hl, Nat.digits_def' (by omega) hpos]
      refine ⟨hc, he1, ?_, ?_, ?_⟩
      · rintro ⟨hc0, hee, hm⟩; rw [hee, mul_one] at h2; omega
      · rintro ⟨hc0, hee, hm⟩; rw [hee, mul_zero] at h1; omega
      · rw [← h4]; exact ih (M / g) (Nat.div_lt_self hpos (by omega)) e a he1 h3

/-- The number of carries equals `c(ε)` for the carry sequence `ε` (incoming carry included). -/
theorem cg_eq_sum {g : ℕ} (hg : 2 ≤ g) (M : ℕ) :
    ∀ c x, c ≤ 1 → x + c ≤ M → cg g x (M - c - x) c + c = (carrySeq g M c x).sum := by
  induction M using Nat.strong_induction_on with
  | _ M ih =>
    intro c x hc hx
    rcases Nat.eq_zero_or_pos M with h0 | hpos
    · subst h0
      have hx0 : x = 0 := by omega
      have hc0 : c = 0 := by omega
      subst hx0 hc0
      rw [carrySeq_zero]; simp [cg_zero_left]
    · have hgpos : 0 < g := by omega
      obtain ⟨x0, a, hx0, rfl⟩ : ∃ x0 a, x0 < g ∧ x = x0 + g * a :=
        ⟨x % g, x / g, Nat.mod_lt _ hgpos, (Nat.mod_add_div x g).symm⟩
      obtain ⟨y0, y', hy0, hyeq⟩ : ∃ y0 y', y0 < g ∧ M - c - (x0 + g * a) = y0 + g * y' :=
        ⟨_, _, Nat.mod_lt _ hgpos, (Nat.mod_add_div _ g).symm⟩
      obtain ⟨hE, -, hM'⟩ := digit_arith hg hc hx0 hy0 (M := M) (a := a) (y' := y') (by omega)
      rw [carrySeq_pos hg hpos, hyeq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx0,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hy0, Nat.add_mul_div_left _ _ hgpos,
        Nat.div_eq_of_lt hx0, zero_add, List.sum_cons, cg_step hg hx0 hy0 hc]
      have hy'eq : y' = M / g - (x0 + y0 + c) / g - a := by omega
      have := ih (M / g) (Nat.div_lt_self hpos (by omega)) ((x0 + y0 + c) / g) a hE (by omega)
      rw [← hy'eq] at this
      omega

/-- `∑ t_i = s(M) - ε_0 + (g-1)·(ε_1 + ⋯ + ε_{k+1})`. -/
theorem tList_sum (g : ℕ) (ds : List ℕ) : ∀ c es, validAux g ds (c :: es) →
    (tList g ds (c :: es)).sum = (ds.sum : ℤ) - c + ((g : ℤ) - 1) * (es.sum : ℤ) := by
  induction ds with
  | nil =>
    intro c es hv
    rcases es with _ | ⟨e, es⟩
    · simp only [validAux] at hv; subst hv; simp [tList]
    · simp [validAux] at hv
  | cons m ds ih =>
    intro c es hv
    rcases es with _ | ⟨e, es⟩
    · simp [validAux] at hv
    · obtain ⟨-, -, -, -, hv'⟩ := hv
      simp only [tList, List.sum_cons, ih e es hv']
      push_cast; ring

/-- **Lemma `lem:interval`, second statement (paper form, `ε_0 = 0`).**

Paper: D9 §2, Lemma \ref{lem:interval} (label lem:interval).  For `ε` valid for `M`, the pairs
`(x, M - x)` with carry sequence `ε` number `∏_i (w_i + 1)`, and `s(x) - s(M-x)` takes on them
exactly the values `D` with `|D| ≤ ϖ(ε)` and `D ≡ s(M) + (g-1) c(ε) (mod 2)`.
(The description "`x_i + y_i = t_i`" of these pairs is the content of `step_iff`, applied digit by
digit; it is not restated separately.) -/
theorem lem_interval_seq {g : ℕ} (hg : 2 ≤ g) (M : ℕ) (es : List ℕ) (hv : Valid g M (0 :: es)) :
    (((range (M + 1)).filter (fun x => carrySeq g M 0 x = 0 :: es)).card : ℤ) =
        ((tList g (Nat.digits g M) (0 :: es)).map (fun t => wOf g t + 1)).prod ∧
    ∀ D : ℤ, (∃ x ≤ M, carrySeq g M 0 x = 0 :: es ∧ (sg g x : ℤ) - sg g (M - x) = D) ↔
      (|D| ≤ varpi g M (0 :: es) ∧ (D - (sg g M + ((g : ℤ) - 1) * cnum (0 :: es))) % 2 = 0) := by
  obtain ⟨hc, hv⟩ := hv
  obtain ⟨h1, h2, -, -⟩ := P_main hg M 0 es hv
  have hsum := tList_sum g (Nat.digits g M) 0 es hv
  have hP : (range (M + 1)).filter (fun x => carrySeq g M 0 x = 0 :: es) = Pset g M 0 es := by
    unfold Pset
    refine filter_congr fun x hx => ?_
    have := mem_range.mp hx
    constructor
    · intro h; exact ⟨by omega, h⟩
    · intro h; exact h.2
  have hT : (tList g (Nat.digits g M) (0 :: es)).sum = (sg g M : ℤ) + ((g : ℤ) - 1) * cnum (0 :: es) := by
    rw [hsum]; simp [cnum, sg]
  refine ⟨by rw [hP]; exact h1, fun D => ?_⟩
  rw [← hT]
  unfold varpi
  rw [← h2 D]
  unfold Vals Pset
  simp only [Set.mem_ofPred_eq, mem_filter, mem_range, Nat.sub_zero]
  constructor
  · rintro ⟨x, hx, hs, hD⟩; exact ⟨x, ⟨by omega, by omega, hs⟩, hD⟩
  · rintro ⟨x, ⟨_, hx, hs⟩, hD⟩; exact ⟨x, by omega, hs, hD⟩

/-- **Lemma `lem:interval`, last statement, with the endpoint identified.**

Paper: D9 §2, Lemma \ref{lem:interval} (label lem:interval), "Consequently …".  For `π ∈ {0,1}`,
the values of `s(x) - s(M-x)` over the `x ∈ [0,M]` whose number of carries is `≡ π (mod 2)` are
exactly the `D` with `D ≡ s(M) + (g-1)π (mod 2)` and `|D| ≤ ϖ_π(M)`, where `|D| ≤ ϖ_π(M)` means:
some valid `ε` with `c(ε) ≡ π` has `|D| ≤ ϖ(ε)` (`ϖ_π(M)` is the maximum of `ϖ(ε)` over these
`ε`, `-∞` if there is none). -/
theorem lem_interval_endpoint {g : ℕ} (hg : 2 ≤ g) (M π : ℕ) (hπ : π ≤ 1) (D : ℤ) :
    D ∈ carryValues g M π ↔
      (D - (sg g M + ((g : ℤ) - 1) * π)) % 2 = 0 ∧
      ∃ ε, Valid g M ε ∧ cnum ε % 2 = π % 2 ∧ |D| ≤ varpi g M ε := by
  have h3 : ((g : ℤ) - 1) * (π : ℤ) = (((g - 1) * π : ℕ) : ℤ) := by
    push_cast [Nat.cast_sub (show 1 ≤ g by omega)]; ring
  constructor
  · intro hD
    refine ⟨(lem_interval_values g hg M π hπ).1 D hD, ?_⟩
    obtain ⟨x, hx, hpar, rfl⟩ := hD
    obtain ⟨es, hes⟩ := carrySeq_head g M 0 x
    have hvalid := carrySeq_valid hg M 0 x (by omega) (by omega)
    rw [hes] at hvalid
    have hcnt := cg_eq_sum hg M 0 x (by omega) (by omega)
    rw [Nat.sub_zero, Nat.add_zero, hes] at hcnt
    refine ⟨0 :: es, ⟨rfl, hvalid⟩, by unfold cnum; omega, ?_⟩
    exact ((lem_interval_seq hg M es ⟨rfl, hvalid⟩).2 _).1 ⟨x, hx, hes, rfl⟩ |>.1
  · rintro ⟨hpar, ε, ⟨hhead, hv⟩, hc, hD⟩
    rcases ε with _ | ⟨c, es⟩
    · simp at hhead
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    obtain ⟨q, hq⟩ : ∃ q, cnum (0 :: es) = π + 2 * q :=
      ⟨cnum (0 :: es) / 2, by have := Nat.mod_add_div (cnum (0 :: es)) 2; omega⟩
    have h4 : ((g : ℤ) - 1) * (cnum (0 :: es) : ℤ) = ((g : ℤ) - 1) * π + 2 * (((g : ℤ) - 1) * q) := by
      rw [hq]; push_cast; ring
    obtain ⟨x, hx, hs, hDx⟩ := ((lem_interval_seq hg M es ⟨rfl, hv⟩).2 D).2 ⟨hD, by omega⟩
    have hcnt := cg_eq_sum hg M 0 x (by omega) (by omega)
    rw [Nat.sub_zero, Nat.add_zero, hs] at hcnt
    refine ⟨x, hx, ?_, hDx⟩
    unfold cnum at hc
    omega

theorem varpi_clause_iff {g : ℕ} (hg : 2 ≤ g) (M π : ℕ) (hπ : π ≤ 1) (δ : ℤ)
    (hT : ((sg g M : ℤ) + ((g : ℤ) - 1) * π - δ) % 2 = 0) :
    (∃ D ∈ carryValues g M π, |δ| ≤ |D|) ↔
      ∃ ε, Valid g M ε ∧ cnum ε % 2 = π % 2 ∧ |δ| ≤ varpi g M ε := by
  constructor
  · rintro ⟨D, hD, hle⟩
    obtain ⟨-, ε, hv, hc, hDe⟩ := (lem_interval_endpoint hg M π hπ D).1 hD
    exact ⟨ε, hv, hc, hle.trans hDe⟩
  · rintro ⟨ε, hv, hc, hle⟩
    refine ⟨-δ, (lem_interval_endpoint hg M π hπ (-δ)).2 ⟨by omega, ε, hv, hc, by
      rw [abs_neg]; exact hle⟩, by rw [abs_neg]⟩

/-- **Theorem `thm:criterion` with the paper's `ϖ_π`** (closes the caveat on `criterion` in
`D9Balance.lean`).

Paper: D9 §2, Theorem \ref{thm:criterion} (label thm:criterion).  As `criterion`, with the last
condition `|δ| ≤ ϖ_π(h-e)` stated literally: some valid carry sequence `ε` for `h - e` with
`c(ε) ≡ π (mod 2)` has `|δ| ≤ ϖ(ε)`. -/
theorem criterion_varpi (g : ℕ) (hg : 2 ≤ g) (A : AdmData) (n : ℕ) :
    (Sol g A n).Nonempty ↔
      ∃ u v e π : ℕ, u ∈ A.X ∧ v ∈ A.Y ∧ u < g ^ A.r ∧ v < g ^ A.r ∧ e ≤ 1 ∧
        e ≤ n / g ^ A.r ∧ u + v = n % g ^ A.r + e * g ^ A.r ∧ π ≤ 1 ∧
        ((sg g (n / g ^ A.r - e) : ℤ) + ((g : ℤ) - 1) * π - ((sg g u : ℤ) - sg g v)) % 2 = 0 ∧
        ((sg g u : ℤ) + ((sg g (n / g ^ A.r - e) : ℤ) + ((g : ℤ) - 1) * π
            - ((sg g u : ℤ) - sg g v)) / 2) % ((g : ℤ) - 1) ∈ A.R ∧
        ∃ ε, Valid g (n / g ^ A.r - e) ε ∧ cnum ε % 2 = π % 2 ∧
          |(sg g u : ℤ) - sg g v| ≤ varpi g (n / g ^ A.r - e) ε := by
  rw [criterion g hg A n]
  constructor
  · rintro ⟨u, v, e, π, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
    exact ⟨u, v, e, π, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
      (varpi_clause_iff hg _ π h8 _ h9).1 h11⟩
  · rintro ⟨u, v, e, π, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
    exact ⟨u, v, e, π, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
      (varpi_clause_iff hg _ π h8 _ h9).2 h11⟩

/-! ## Lemma `lem:flip` -/

/-- `ϖ` for a digit list. -/
def varpiL (g : ℕ) (ds : List ℕ) (ε : List ℕ) : ℤ := ((tList g ds ε).map (wOf g)).sum

theorem wOf_le (g : ℕ) (t : ℤ) : wOf g t ≤ g - 1 := by unfold wOf; omega

theorem t_range {g m c e : ℕ} (hm : m < g) (hc : c ≤ 1) (he : e ≤ 1)
    (h1 : ¬(c = 0 ∧ e = 1 ∧ m = g - 1)) (h2 : ¬(c = 1 ∧ e = 0 ∧ m = 0)) :
    0 ≤ (m : ℤ) - c + g * e ∧ (m : ℤ) - c + g * e ≤ 2 * g - 2 := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp he with h | h <;> subst h <;>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc with h' | h' <;> subst h' <;> push_cast <;> omega

/-- The single-flip statement behind `lem:flip`(a),(b), by induction on the digits: either some
`ε_i` with `i ≥ 1` can be changed alone (flipping the parity of `c(ε)`, keeping validity, and
losing at most `2(g-1)` in `ϖ`), or `(ds, ε)` is one of two rigid shapes. -/
theorem flip_main {g : ℕ} (hg : 2 ≤ g) (ds : List ℕ) (hne : ds ≠ []) (hdig : ∀ m ∈ ds, m < g)
    (hlast : ds.getLast hne ≠ 0) : ∀ c es, validAux g ds (c :: es) →
      (∃ i, 1 ≤ i ∧ validAux g ds ((c :: es).set i (1 - (c :: es).getD i 0)) ∧
          ((c :: es).set i (1 - (c :: es).getD i 0)).sum % 2 ≠ (c :: es).sum % 2 ∧
          varpiL g ds (c :: es) - 2 * ((g : ℤ) - 1) ≤
            varpiL g ds ((c :: es).set i (1 - (c :: es).getD i 0))) ∨
      (c = 0 ∧ ∃ k d, ds = List.replicate k (g - 1) ++ [d] ∧ es = List.replicate (k + 1) 0) ∨
      (c = 1 ∧ ∃ k d, ds = List.replicate k 0 ++ [d] ∧ es = List.replicate k 1 ++ [0]) := by
  induction ds with
  | nil => exact absurd rfl hne
  | cons m ds ih =>
    intro c es hv
    rcases es with _ | ⟨e, es⟩
    · simp [validAux] at hv
    obtain ⟨hc, he, hp1, hp2, hv'⟩ := hv
    rcases ds with _ | ⟨m1, ds⟩
    · -- one digit: no flip available
      rcases es with _ | ⟨_, _⟩
      · simp only [validAux] at hv'
        subst hv'
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc with h | h <;> subst h
        · exact Or.inr (Or.inl ⟨rfl, 0, m, by simp, by simp⟩)
        · exact Or.inr (Or.inr ⟨rfl, 0, m, by simp, by simp⟩)
      · simp [validAux] at hv'
    · have hne' : m1 :: ds ≠ [] := List.cons_ne_nil _ _
      have hlast' : (m1 :: ds).getLast hne' ≠ 0 := by
        rwa [List.getLast_cons hne'] at hlast
      have hdig' : ∀ x ∈ m1 :: ds, x < g := fun x hx => hdig x (List.mem_cons_of_mem _ hx)
      have hm : m < g := hdig m List.mem_cons_self
      have hm1 : m1 < g := hdig' m1 List.mem_cons_self
      rcases es with _ | ⟨e2, es⟩
      · simp [validAux] at hv'
      obtain ⟨-, he2, hq1, hq2, hv''⟩ := hv'
      -- try flipping position 1
      by_cases hflip : validAux g (m :: m1 :: ds) (c :: (1 - e) :: e2 :: es)
      · left
        refine ⟨1, le_refl _, by simpa using hflip, by simp; omega, ?_⟩
        simp only [List.set_cons_succ, List.set_cons_zero, List.getD_cons_succ, List.getD_cons_zero]
        obtain ⟨-, -, hf1, hf2, -, -, hf3, hf4, -⟩ := hflip
        have r1 := t_range hm hc he hp1 hp2
        have r2 := t_range hm1 he he2 hq1 hq2
        have r3 := t_range hm hc (by omega) hf1 hf2
        have r4 := t_range hm1 (by omega) he2 hf3 hf4
        have a1 := wOf_le g ((m : ℤ) - c + g * e)
        have a2 := wOf_le g ((m1 : ℤ) - e + g * e2)
        have a3 := wOf_nonneg r3.1 r3.2
        have a4 := wOf_nonneg r4.1 r4.2
        unfold varpiL
        simp only [tList, List.map_cons, List.sum_cons]
        omega
      · have hvt : validAux g (m1 :: ds) (e :: e2 :: es) := ⟨he, he2, hq1, hq2, hv''⟩
        rcases ih hne' hdig' hlast' e (e2 :: es) hvt with ⟨i, hi, hvi, hpar, hw⟩ | ⟨he0, k, d, hds, hes⟩ |
            ⟨he1, k, d, hds, hes⟩
        · -- flip inside the tail
          left
          obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
          refine ⟨j + 2, by omega, ?_, ?_, ?_⟩
          · simp only [List.set_cons_succ, List.getD_cons_succ] at hvi ⊢
            exact ⟨hc, he, hp1, hp2, hvi⟩
          · simp only [List.set_cons_succ, List.getD_cons_succ, List.sum_cons] at hpar ⊢
            omega
          · simp only [List.set_cons_succ, List.getD_cons_succ] at hw ⊢
            unfold varpiL at hw ⊢
            simp only [tList, List.map_cons, List.sum_cons] at hw ⊢
            omega
        · -- tail is `0, (g-1)^k d`
          subst he0
          have hm1ne : m1 ≠ 0 := by
            rcases k with _ | k
            · simp at hds; obtain ⟨rfl, rfl⟩ := hds; simpa using hlast'
            · simp [List.replicate_succ] at hds; omega
          have he2z : e2 = 0 := by
            rcases k with _ | k <;> simp [List.replicate_succ] at hes <;> exact hes.1
          by_cases hcm : c = 0 ∧ m = g - 1
          · right; left
            refine ⟨hcm.1, k + 1, d, ?_, ?_⟩
            · rw [hcm.2, hds]; simp [List.replicate_succ]
            · rw [hes]; simp [List.replicate_succ]
          · exact absurd ⟨hc, by omega, by omega, by omega, by omega, by omega, by omega,
              by omega, hv''⟩ hflip
        · -- tail is `1, 0^k d`
          subst he1
          have he2' : e2 = 1 → m1 = 0 := by
            intro h
            rcases k with _ | k
            · simp at hes; omega
            · simp [List.replicate_succ] at hds; exact hds.1
          by_cases hcm : c = 1 ∧ m = 0
          · right; right
            refine ⟨hcm.1, k + 1, d, ?_, ?_⟩
            · rw [hcm.2, hds]; simp [List.replicate_succ]
            · rw [hes]; simp [List.replicate_succ]
          · exact absurd ⟨hc, by omega, by omega, by omega, by omega, he2, by omega,
              by omega, hv''⟩ hflip

theorem ofDigits_rep (g k : ℕ) (hg : 1 ≤ g) : Nat.ofDigits g (List.replicate k (g - 1)) = g ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, Nat.ofDigits_cons, ih, pow_succ]
    have h1 : 1 ≤ g ^ k := Nat.one_le_pow _ _ (by omega)
    have h2 : g * (g ^ k - 1) = g * g ^ k - g := Nat.mul_sub_one _ _
    have h3 : g ≤ g * g ^ k := Nat.le_mul_of_pos_right _ h1
    rw [mul_comm (g ^ k) g]; omega

theorem special_of_shape {g : ℕ} (hg : 2 ≤ g) {M : ℕ} (hM : M ≠ 0) {k d : ℕ}
    (hds : Nat.digits g M = List.replicate k (g - 1) ++ [d]) : IsSpecial g M := by
  have hlast := Nat.getLast_digit_ne_zero g hM
  have hd : d < g := Nat.digits_lt_base (by omega) (by rw [hds]; simp)
  have hd0 : d ≠ 0 := by simp only [hds, List.getLast_append_singleton] at hlast; exact hlast
  refine ⟨d, k, by omega, by omega, ?_⟩
  have := Nat.ofDigits_digits g M
  rw [hds, Nat.ofDigits_append, ofDigits_rep g k (by omega), List.length_replicate,
    Nat.ofDigits_singleton] at this
  have h1 : 1 ≤ g ^ k := Nat.one_le_pow _ _ (by omega)
  rw [← this, add_mul, one_mul, mul_comm d]; omega

/-- **Lemma `lem:flip`(b).**

Paper: D9 §2, Lemma \ref{lem:flip}(b) (label lem:flip).  If `M ≥ 1` is not special, then for
every valid `ε` there is `i ≥ 1` such that changing `ε_i` alone gives a valid `ε'`, and
`ϖ(ε') ≥ ϖ(ε) - 2(g-1)` (and `c(ε')` has the other parity). -/
theorem flip_b {g : ℕ} (hg : 2 ≤ g) {M : ℕ} (hM : 1 ≤ M) (hns : ¬ IsSpecial g M) (ε : List ℕ)
    (hv : Valid g M ε) :
    ∃ i, 1 ≤ i ∧ Valid g M (ε.set i (1 - ε.getD i 0)) ∧
      cnum (ε.set i (1 - ε.getD i 0)) % 2 ≠ cnum ε % 2 ∧
      varpi g M ε - 2 * ((g : ℤ) - 1) ≤ varpi g M (ε.set i (1 - ε.getD i 0)) := by
  obtain ⟨hh, hv⟩ := hv
  rcases ε with _ | ⟨c, es⟩
  · simp at hh
  simp only [List.head?_cons, Option.some.injEq] at hh
  subst hh
  have hM0 : M ≠ 0 := by omega
  have hne : Nat.digits g M ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hM0
  rcases flip_main hg (Nat.digits g M) hne (fun m hm => Nat.digits_lt_base (by omega) hm)
      (Nat.getLast_digit_ne_zero g hM0) 0 es hv with ⟨i, hi, hvi, hpar, hw⟩ | ⟨-, k, d, hds, -⟩ |
      ⟨h, -⟩
  · refine ⟨i, hi, ⟨?_, hvi⟩, hpar, hw⟩
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    simp
  · exact absurd (special_of_shape hg hM0 hds) hns
  · omega

theorem validAux_length (g : ℕ) (ds : List ℕ) : ∀ ε, validAux g ds ε → ε.length = ds.length + 1 := by
  induction ds with
  | nil => intro ε hv; rcases ε with _ | ⟨e, _ | _⟩ <;> simp_all [validAux]
  | cons m ds ih =>
    intro ε hv
    rcases ε with _ | ⟨e, _ | ⟨e', es⟩⟩
    · simp [validAux] at hv
    · simp [validAux] at hv
    · have := ih (e' :: es) hv.2.2.2.2
      simp only [List.length_cons] at this ⊢; omega

/-- Realization: every valid `ε` is the carry sequence of some addition `x + (M - x)`, with
`s(x) - s(M-x) = ϖ(ε)`. -/
theorem realize {g : ℕ} (hg : 2 ≤ g) {M : ℕ} (es : List ℕ) (hv : Valid g M (0 :: es)) :
    ∃ x ≤ M, carrySeq g M 0 x = 0 :: es ∧ (sg g x : ℤ) - sg g (M - x) = varpi g M (0 :: es) := by
  have hpar := (P_main hg M 0 es hv.2).2.2.2
  have hnn := (P_main hg M 0 es hv.2).2.2.1
  refine ((lem_interval_seq hg M es hv).2 _).2
    ⟨by rw [abs_of_nonneg (show 0 ≤ varpi g M (0 :: es) from hnn)], ?_⟩
  have hsum := tList_sum g (Nat.digits g M) 0 es hv.2
  unfold varpi cnum
  simp only [List.sum_cons, zero_add]
  rw [hsum] at hpar
  simp only [sg, Nat.cast_zero, sub_zero] at hpar ⊢
  exact hpar

/-- **Lemma `lem:flip`(a).**

Paper: D9 §2, Lemma \ref{lem:flip}(a) (label lem:flip).  If `M ≥ 1` is special, the only valid
sequence is `ε = 0` (so no valid `ε` has `c(ε)` odd: `ϖ_1(M) = -∞`), and `ϖ(0) = s(M)`, so
`ϖ_0(M) = s(M)`. -/
theorem flip_a {g : ℕ} (hg : 2 ≤ g) {M : ℕ} (hsp : IsSpecial g M) :
    Valid g M (List.replicate ((Nat.digits g M).length + 1) 0) ∧
    ∀ ε, Valid g M ε → ε = List.replicate ((Nat.digits g M).length + 1) 0 ∧
      varpi g M ε = sg g M := by
  obtain ⟨d, k, hd1, hd, hk⟩ := hsp
  -- every valid sequence is all zero
  have hzero : ∀ ε, Valid g M ε → ε = List.replicate ((Nat.digits g M).length + 1) 0 := by
    intro ε hv
    obtain ⟨hh, hva⟩ := hv
    rcases ε with _ | ⟨c, es⟩
    · simp at hh
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    obtain ⟨x, hx, hs, -⟩ := realize hg es ⟨rfl, hva⟩
    have hcnt := cg_eq_sum hg M 0 x (by omega) (by omega)
    rw [Nat.sub_zero, Nat.add_zero, hs] at hcnt
    have h0 : cg g x (M - x) 0 = 0 := by
      have := cg_special hg hd1 hd k x (by omega)
      rwa [← hk] at this
    rw [h0] at hcnt
    have hlen := validAux_length g _ _ hva
    apply List.eq_replicate_iff.mpr
    refine ⟨hlen, fun a ha => ?_⟩
    exact List.sum_eq_zero_iff.mp hcnt.symm a ha
  have hval0 : Valid g M (carrySeq g M 0 0) := by
    obtain ⟨l, hl⟩ := carrySeq_head g M 0 0
    exact ⟨by rw [hl]; rfl, carrySeq_valid hg M 0 0 (by omega) (by omega)⟩
  have hrep := hzero _ hval0
  refine ⟨hrep ▸ hval0, fun ε hv => ⟨hzero ε hv, ?_⟩⟩
  have hε := hzero ε hv
  obtain ⟨hh, hva⟩ := hv
  rcases ε with _ | ⟨c, es⟩
  · simp at hh
  simp only [List.head?_cons, Option.some.injEq] at hh
  subst hh
  obtain ⟨x, hx, hs, hD⟩ := realize hg es ⟨rfl, hva⟩
  have hid := sg_add_carries hg M x (M - x) 0 (by omega) (by omega)
  rw [show x + (M - x) + 0 = M by omega, Nat.add_zero] at hid
  have h0 : cg g x (M - x) 0 = 0 := by
    have := cg_special hg hd1 hd k x (by omega)
    rwa [← hk] at this
  rw [h0, mul_zero, add_zero] at hid
  -- upper bound from `x`, lower bound from `x = 0`
  have hup : varpi g M (0 :: es) ≤ sg g M := by omega
  have hlow : (sg g M : ℤ) ≤ varpi g M (0 :: es) := by
    obtain ⟨l0, hl0⟩ := carrySeq_head g M 0 0
    have hv0 : Valid g M (0 :: l0) := hl0 ▸ hval0
    have heq : 0 :: l0 = 0 :: es := by rw [hzero _ hv0, hε]
    have := ((lem_interval_seq hg M l0 hv0).2 (-(sg g M : ℤ))).1
      ⟨0, by omega, hl0, by simp [sg_zero]⟩
    rw [heq, abs_neg, abs_of_nonneg (by positivity)] at this
    exact this.1
  omega

theorem sg_pow_sub_one {g : ℕ} (hg : 2 ≤ g) (k : ℕ) : sg g (g ^ k - 1) = k * (g - 1) := by
  induction k with
  | zero => simp [sg_zero]
  | succ k ih =>
    have h1 : 1 ≤ g ^ k := Nat.one_le_pow _ _ (by omega)
    have : g ^ (k + 1) - 1 = (g - 1) + g * (g ^ k - 1) := by
      rw [pow_succ, Nat.mul_sub_one, mul_comm]
      have : g ≤ g * g ^ k := Nat.le_mul_of_pos_right _ h1
      omega
    rw [this, sg_step hg (by omega), ih]; ring

theorem sg_succ_le {g : ℕ} (hg : 2 ≤ g) (z : ℕ) : sg g (z + 1) ≤ sg g z + 1 := by
  have := sg_add_carries hg (z + 1) z 1 0 rfl (by omega)
  rw [sg_lt hg (by omega : 1 < g), show z + 1 + 0 = z + 1 from rfl, Nat.add_zero] at this
  have := Nat.zero_le ((g - 1) * cg g z 1 0)
  omega

/-- **Lemma `lem:flip`(c).**

Paper: D9 §2, Lemma \ref{lem:flip}(c) (label lem:flip).  If `M ≥ 1` is not special, then
`ϖ_π(M) ≥ (g-1)(k-4)/2` for both `π`, with `k = k(M) = ⌊log_g M⌋`: for each `π ∈ {0,1}` some valid
`ε` with `c(ε) ≡ π` has `2ϖ(ε) ≥ (g-1)(k-4)`. -/
theorem flip_c {g : ℕ} (hg : 2 ≤ g) {M : ℕ} (hM : 1 ≤ M) (hns : ¬ IsSpecial g M) (π : ℕ)
    (hπ : π ≤ 1) :
    ∃ ε, Valid g M ε ∧ cnum ε % 2 = π ∧
      ((g : ℤ) - 1) * ((Nat.log g M : ℤ) - 4) ≤ 2 * varpi g M ε := by
  set k := Nat.log g M
  have hM0 : M ≠ 0 := by omega
  have hk1 : g ^ k ≤ M := Nat.pow_log_le_self g hM0
  have hk2 : M < g ^ (k + 1) := Nat.lt_pow_succ_log_self (by omega) M
  -- a valid sequence with `2ϖ ≥ (g-1)k`
  have hbig : ∃ ε, Valid g M ε ∧ ((g : ℤ) - 1) * k ≤ 2 * varpi g M ε := by
    by_cases hs : ((g : ℤ) - 1) * k ≤ 2 * sg g M
    · -- x = 0, no carries, value `-s(M)`
      have hD : (-(sg g M : ℤ)) ∈ carryValues g M 0 :=
        ⟨0, by omega, by simp [cg_zero_left], by simp [sg_zero]⟩
      obtain ⟨-, ε, hv, -, hle⟩ := (lem_interval_endpoint hg M 0 (by omega) _).1 hD
      rw [abs_neg, abs_of_nonneg (by positivity)] at hle
      exact ⟨ε, hv, by omega⟩
    · -- x = g^k - 1
      obtain ⟨x, hxdef⟩ : ∃ x, x = g ^ k - 1 := ⟨_, rfl⟩
      have h1 : 1 ≤ g ^ k := Nat.one_le_pow _ _ (by omega)
      have hxM : x ≤ M := by omega
      have hsx : sg g x = k * (g - 1) := by rw [hxdef]; exact sg_pow_sub_one hg k
      have hsy : sg g (M - x) ≤ sg g M := by
        obtain ⟨r, q, hr, hq⟩ : ∃ r q, r < g ^ k ∧ M = r + g ^ k * q :=
          ⟨M % g ^ k, M / g ^ k, Nat.mod_lt M (pow_pos (show 0 < g by omega) k),
            (Nat.mod_add_div M _).symm⟩
        have hq1 : 1 ≤ q := by
          rcases Nat.eq_zero_or_pos q with h | h
          · rw [h, mul_zero] at hq; omega
          · exact h
        have hqg : q < g := by
          by_contra h
          have : g ^ k * g ≤ g ^ k * q := Nat.mul_le_mul_left _ (by omega)
          rw [← pow_succ] at this; omega
        have hsM : sg g M = sg g r + q := by
          rw [hq, sg_split hg k r q hr, sg_lt hg hqg]
        have hgq : g ^ k * q = g ^ k * (q - 1) + g ^ k := by
          rw [← Nat.mul_succ]; congr 1; omega
        have hMx : M - x = (r + 1) + g ^ k * (q - 1) := by omega
        rcases Nat.lt_or_ge (r + 1) (g ^ k) with hlt | hge
        · rw [hMx, sg_split hg k (r + 1) (q - 1) hlt, sg_lt hg (show q - 1 < g by omega), hsM]
          have := sg_succ_le hg r
          omega
        · have hr1 : r + 1 = g ^ k := by omega
          have : M - x = 0 + g ^ k * q := by omega
          rw [this, sg_split hg k 0 q (by positivity), sg_zero, sg_lt hg hqg, hsM]
          omega
      have hD : ((sg g x : ℤ) - sg g (M - x)) ∈ carryValues g M (cg g x (M - x) 0 % 2) :=
        ⟨x, hxM, by rw [Nat.mod_mod], rfl⟩
      obtain ⟨-, ε, hv, -, hle⟩ := (lem_interval_endpoint hg M _ (by omega) _).1 hD
      refine ⟨ε, hv, ?_⟩
      have h1 : ((g : ℤ) - 1) * k = ((k * (g - 1) : ℕ) : ℤ) := by
        push_cast [Nat.cast_sub (show 1 ≤ g by omega)]; ring
      rw [h1] at hs ⊢
      rw [hsx] at hle
      have := le_abs_self ((k * (g - 1) : ℕ) - (sg g (M - x) : ℤ))
      push_cast at hle this hs ⊢
      omega
  obtain ⟨ε, hv, hle⟩ := hbig
  by_cases hp : cnum ε % 2 = π
  · refine ⟨ε, hv, hp, ?_⟩
    have : (0 : ℤ) ≤ (g : ℤ) - 1 := by omega
    nlinarith
  · obtain ⟨i, -, hv', hpar, hw⟩ := flip_b hg hM hns ε hv
    refine ⟨_, hv', by omega, ?_⟩
    nlinarith

/-! ## Theorem `thm:structure` (i), (ii) -/

/-- The paper's "special" (`def:carry`): `M = 0` or `M = [d (g-1)^k]`. -/
def Special (g M : ℕ) : Prop := M = 0 ∨ IsSpecial g M

/-- `π ∈ Π(u,v,e)` (`thm:criterion`). -/
def PiCond (g : ℕ) (A : AdmData) (n u v e π : ℕ) : Prop :=
  ((sg g (n / g ^ A.r - e) : ℤ) + ((g : ℤ) - 1) * π - ((sg g u : ℤ) - sg g v)) % 2 = 0 ∧
  ((sg g u : ℤ) + ((sg g (n / g ^ A.r - e) : ℤ) + ((g : ℤ) - 1) * π
      - ((sg g u : ℤ) - sg g v)) / 2) % ((g : ℤ) - 1) ∈ A.R

/-- `(u,v,e)` is a low pair for `n`. -/
def LowPair (g : ℕ) (A : AdmData) (n u v e : ℕ) : Prop :=
  u ∈ A.X ∧ v ∈ A.Y ∧ u < g ^ A.r ∧ v < g ^ A.r ∧ e ≤ 1 ∧ e ≤ n / g ^ A.r ∧
    u + v = n % g ^ A.r + e * g ^ A.r

/-- Rule-solvable (`thm:structure`): a low pair with `Π ≠ ∅` such that `h - e` is not special or
`0 ∈ Π`. -/
def RuleSolvable (g : ℕ) (A : AdmData) (n : ℕ) : Prop :=
  ∃ u v e, LowPair g A n u v e ∧ (∃ π ≤ 1, PiCond g A n u v e π) ∧
    (¬ Special g (n / g ^ A.r - e) ∨ PiCond g A n u v e 0)

theorem valid_zero_iff (g : ℕ) (ε : List ℕ) : Valid g 0 ε ↔ ε = [0] := by
  constructor
  · rintro ⟨-, hv⟩
    rw [Nat.digits_zero] at hv
    rcases ε with _ | ⟨e, _ | _⟩ <;> simp_all [validAux]
  · rintro rfl; exact ⟨rfl, by simp [validAux]⟩

/-- **Theorem `thm:structure`(i).**

Paper: D9 §2, Theorem \ref{thm:structure}(i) (label thm:structure).  If `n` is not
rule-solvable, then `Sol(n) = ∅`. -/
theorem structure_i (g : ℕ) (hg : 2 ≤ g) (A : AdmData) (n : ℕ) :
    ¬ RuleSolvable g A n → Sol g A n = ∅ := by
  intro hno
  rw [Set.eq_empty_iff_forall_notMem]
  intro p hp
  obtain ⟨u, v, e, π, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, ε, hv, hc, hle⟩ :=
    (criterion_varpi g hg A n).1 ⟨p, hp⟩
  apply hno
  refine ⟨u, v, e, ⟨h1, h2, h3, h4, h5, h6, h7⟩, ⟨π, h8, h9, h10⟩, ?_⟩
  by_cases hsp : Special g (n / g ^ A.r - e)
  · right
    have hπ0 : π = 0 := by
      rcases hsp with h0 | hsp
      · rw [h0] at hv; rw [(valid_zero_iff g ε).1 hv] at hc; simp [cnum] at hc; omega
      · rw [((flip_a hg hsp).2 ε hv).1] at hc
        simp [cnum] at hc; omega
    subst hπ0; exact ⟨h9, h10⟩
  · exact Or.inl hsp

theorem sg_le_of_lt_pow {g : ℕ} (hg : 2 ≤ g) (r : ℕ) : ∀ u, u < g ^ r → sg g u ≤ r * (g - 1) := by
  induction r with
  | zero => intro u hu; simp at hu; subst hu; simp [sg_zero]
  | succ r ih =>
    intro u hu
    obtain ⟨u0, u', hu0, rfl⟩ : ∃ u0 u', u0 < g ∧ u = u0 + g * u' :=
      ⟨u % g, u / g, Nat.mod_lt _ (by omega), (Nat.mod_add_div u g).symm⟩
    have hu' : u' < g ^ r := by
      by_contra h
      have : g * g ^ r ≤ g * u' := Nat.mul_le_mul_left _ (by omega)
      rw [pow_succ'] at hu; omega
    rw [sg_step hg hu0]
    have := ih u' hu'
    rw [Nat.succ_mul]; omega

/-- **Theorem `thm:structure`(ii).**

Paper: D9 §2, Theorem \ref{thm:structure}(ii) (label thm:structure).  If `n ≥ g^{3r+5}` and `n`
is rule-solvable, then `Sol(n) ≠ ∅`. -/
theorem structure_ii (g : ℕ) (hg : 2 ≤ g) (A : AdmData) (n : ℕ) (hn : g ^ (3 * A.r + 5) ≤ n)
    (hrs : RuleSolvable g A n) : (Sol g A n).Nonempty := by
  obtain ⟨u, v, e, ⟨h1, h2, h3, h4, h5, h6, h7⟩, ⟨π, hπ, hP⟩, hsp⟩ := hrs
  set r := A.r with hrr
  set M := n / g ^ r - e with hMM
  have hgr : 0 < g ^ r := pow_pos (by omega) _
  -- size of `M`
  have hM : g ^ (2 * r + 4) ≤ M := by
    have hh : g ^ (2 * r + 5) ≤ n / g ^ r := by
      rw [Nat.le_div_iff_mul_le hgr, ← pow_add]
      exact le_trans (Nat.pow_le_pow_right (by omega) (by omega)) hn
    have : g ^ (2 * r + 5) = g * g ^ (2 * r + 4) := by rw [pow_succ']
    have h2 : 2 * g ^ (2 * r + 4) ≤ g * g ^ (2 * r + 4) := Nat.mul_le_mul_right _ hg
    have h1 : 1 ≤ g ^ (2 * r + 4) := Nat.one_le_pow _ _ (by omega)
    omega
  -- `|δ| ≤ r(g-1)`
  have hsu := sg_le_of_lt_pow hg r u h3
  have hsv := sg_le_of_lt_pow hg r v h4
  have hδ : |(sg g u : ℤ) - sg g v| ≤ ((r * (g - 1) : ℕ) : ℤ) := by
    rw [abs_le]; constructor <;> omega
  have hg1 : ((r * (g - 1) : ℕ) : ℤ) = (r : ℤ) * ((g : ℤ) - 1) := by
    push_cast [Nat.cast_sub (show 1 ≤ g by omega)]; ring
  rw [criterion_varpi g hg A n]
  by_cases hs : Special g M
  · have hP0 := hsp.resolve_left (not_not.mpr hs)
    rcases hs with h0 | ⟨d, K, hd1, hd, hK⟩
    · have : 1 ≤ g ^ (2 * r + 4) := Nat.one_le_pow _ _ (by omega)
      omega
    have hsp' : IsSpecial g M := ⟨d, K, hd1, hd, hK⟩
    obtain ⟨hv0, hall⟩ := flip_a hg hsp'
    refine ⟨u, v, e, 0, h1, h2, h3, h4, h5, h6, h7, by omega, hP0.1, hP0.2, _, hv0,
      by simp [cnum], ?_⟩
    rw [(hall _ hv0).2]
    have hKr : r ≤ K := by
      by_contra hlt
      have : M < g ^ (2 * r + 4) := by
        have hlt' : (d + 1) * g ^ K ≤ g ^ (K + 1) := by
          rw [pow_succ]; rw [mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
        have h2 : g ^ (K + 1) ≤ g ^ (2 * r + 4) := Nat.pow_le_pow_right (by omega) (by omega)
        have h3 : 0 < (d + 1) * g ^ K := Nat.mul_pos (by omega) (pow_pos (by omega) _)
        have h4 : M = (d + 1) * g ^ K - 1 := hK
        omega
      omega
    rw [hK, sg_special hg hd1 hd K]
    have : r * (g - 1) ≤ d + K * (g - 1) := by
      have := Nat.mul_le_mul_right (g - 1) hKr; omega
    calc |(sg g u : ℤ) - sg g v| ≤ ((r * (g - 1) : ℕ) : ℤ) := hδ
      _ ≤ ((d + K * (g - 1) : ℕ) : ℤ) := by exact_mod_cast this
  · have hM1 : 1 ≤ M := by
      have : 1 ≤ g ^ (2 * r + 4) := Nat.one_le_pow _ _ (by omega)
      omega
    have hns : ¬ IsSpecial g M := fun h => hs (Or.inr h)
    obtain ⟨ε, hv, hc, hle⟩ := flip_c hg hM1 hns π hπ
    refine ⟨u, v, e, π, h1, h2, h3, h4, h5, h6, h7, hπ, hP.1, hP.2, ε, hv, by omega, ?_⟩
    have hlog : 2 * r + 4 ≤ Nat.log g M := Nat.le_log_of_pow_le (by omega) hM
    have hlogZ : (2 * (r : ℤ)) ≤ (Nat.log g M : ℤ) - 4 := by omega
    have hg0 : (0 : ℤ) ≤ (g : ℤ) - 1 := by omega
    have := mul_le_mul_of_nonneg_left hlogZ hg0
    rw [hg1] at hδ
    nlinarith

end D9








end DigitSums

#print axioms DigitSums.D9.carrySeq_valid
#print axioms DigitSums.D9.P_main
#print axioms DigitSums.D9.lem_interval_seq
#print axioms DigitSums.D9.lem_interval_endpoint
#print axioms DigitSums.D9.criterion_varpi
#print axioms DigitSums.D9.flip_main
#print axioms DigitSums.D9.flip_a
#print axioms DigitSums.D9.flip_b
#print axioms DigitSums.D9.flip_c
#print axioms DigitSums.D9.structure_i
#print axioms DigitSums.D9.structure_ii
