import Mathlib
import DigitSums.H1A.ColumnPiece

/-!
# Component systems and good slopes (`ColumnSlope`, step G6)

Paper 1 v4.3 `prop:sampler`, proof, ll. 417–419: "For operand `i`, merge overlapping physical
intervals among the `≤ 2D` observed slope-block occurrences on either slope and adjoin `{0,n}`
… repeatedly merge consecutive components at gap `≤ ΓW` while replacing `W` by `(Γ+2)W`."

* `scaled_merge`: tagged intervals (tag = slope) are merged, same tag only, until all gaps
  between same-tag intervals exceed `Γ W`, where `W` grows by a factor `Γ + 2` per merger and
  always bounds the total width.
* `CompSys`, `compSys_exists`: the resulting component system of an observed-block
  configuration (interior components, bottom `l + W` bits, top `W` bits).
-/

namespace ColumnCS

open Finset DigitSums.H1A.Spec DigitSums.H1A.InternalSpecs D40dSampler
open scoped BigOperators ComplexConjugate

noncomputable section

/-! ## Scaled merging of tagged intervals -/

/-- Same-tag intervals of `M` are separated by gaps larger than `G`. -/
def TSep (G : ℕ) (M : Finset (Bool × ℕ × ℕ)) : Prop :=
  ∀ x ∈ M, ∀ y ∈ M, x ≠ y → x.1 = y.1 → x.2.2 + G < y.2.1 ∨ y.2.2 + G < x.2.1

/-- Total width. -/
def twid (S : Finset (Bool × ℕ × ℕ)) : ℕ := ∑ x ∈ S, (x.2.2 - x.2.1)

theorem scaled_merge (Γ n : ℕ) : ∀ (k : ℕ) (S : Finset (Bool × ℕ × ℕ)), S.card ≤ k →
    (∀ x ∈ S, x.2.1 ≤ x.2.2 ∧ x.2.2 ≤ n) → ∀ W₀, twid S ≤ W₀ →
    ∃ M : Finset (Bool × ℕ × ℕ), ∃ W, W₀ ≤ W ∧ W ≤ (Γ + 2) ^ k * W₀ ∧ M.card ≤ S.card ∧
      (∀ x ∈ M, x.2.1 ≤ x.2.2 ∧ x.2.2 ≤ n) ∧
      (∀ r ∈ S, ∃ x ∈ M, x.1 = r.1 ∧ x.2.1 ≤ r.2.1 ∧ r.2.2 ≤ x.2.2) ∧
      (∀ x ∈ M, ∃ r ∈ S, x.1 = r.1 ∧ x.2.1 ≤ r.2.1 ∧ r.2.2 ≤ x.2.2) ∧
      twid M ≤ W ∧ TSep (Γ * W) M := by
  intro k
  induction k with
  | zero =>
    intro S hS _ W₀ _
    have : S = ∅ := card_eq_zero.1 (by omega)
    subst this
    refine ⟨∅, W₀, le_rfl, by simp, by simp, by simp, by simp, by simp, by simp [twid],
      by simp [TSep]⟩
  | succ k ih =>
    intro S hS hwf W₀ hW₀
    by_cases hsep : TSep (Γ * W₀) S
    · refine ⟨S, W₀, le_rfl, Nat.le_mul_of_pos_left _ (by positivity), le_rfl, hwf,
        fun r hr => ⟨r, hr, rfl, le_rfl, le_rfl⟩, fun r hr => ⟨r, hr, rfl, le_rfl, le_rfl⟩,
        hW₀, hsep⟩
    · unfold TSep at hsep
      push Not at hsep
      obtain ⟨x, hx, y, hy, hxy, htag, h1, h2⟩ := hsep
      set z : Bool × ℕ × ℕ := (x.1, min x.2.1 y.2.1, max x.2.2 y.2.2) with hz
      set R := (S.erase x).erase y with hR
      have hyR : y ∈ S.erase x := mem_erase.2 ⟨hxy.symm, hy⟩
      have hcardR : R.card + 2 = S.card := by
        have e1 : R.card + 1 = (S.erase x).card := card_erase_add_one hyR
        have e2 : (S.erase x).card + 1 = S.card := card_erase_add_one hx
        omega
      have hcard' : (insert z R).card ≤ k := by
        have := card_insert_le z R; omega
      have hwf' : ∀ w ∈ insert z R, w.2.1 ≤ w.2.2 ∧ w.2.2 ≤ n := by
        intro w hw
        rcases mem_insert.1 hw with rfl | hw
        · have := hwf x hx; have := hwf y hy
          simp only [hz]; omega
        · exact hwf w (mem_of_mem_erase (mem_of_mem_erase hw))
      have hwx := hwf x hx
      have hwy := hwf y hy
      have hzw : z.2.2 - z.2.1 ≤ (x.2.2 - x.2.1) + (y.2.2 - y.2.1) + Γ * W₀ := by
        simp only [hz]; omega
      have hwidS : twid S = (x.2.2 - x.2.1) + (y.2.2 - y.2.1) + twid R := by
        unfold twid
        rw [← add_sum_erase S _ hx, ← add_sum_erase (S.erase x) _ hyR]; ring
      have hwid' : twid (insert z R) ≤ (Γ + 2) * W₀ := by
        have : twid (insert z R) ≤ (z.2.2 - z.2.1) + twid R := by
          unfold twid
          by_cases hzR : z ∈ R
          · rw [insert_eq_of_mem hzR]; omega
          · rw [sum_insert hzR]
        nlinarith
      obtain ⟨M, W, hW1, hW2, hMc, hMwf, hcov, hcont, hwidM, hsepM⟩ :=
        ih (insert z R) hcard' hwf' ((Γ + 2) * W₀) hwid'
      refine ⟨M, W, le_trans (Nat.le_mul_of_pos_left _ (by omega)) hW1,
        by rw [pow_succ]; nlinarith, ?_, hMwf, ?_, ?_, hwidM, hsepM⟩
      · have := card_insert_le z R; omega
      swap
      · intro w hw
        obtain ⟨r, hr, h1, h2, h3⟩ := hcont w hw
        rcases mem_insert.1 hr with rfl | hr
        · exact ⟨x, hx, h1, h2.trans (min_le_left _ _), (le_max_left _ _).trans h3⟩
        · exact ⟨r, mem_of_mem_erase (mem_of_mem_erase hr), h1, h2, h3⟩
      intro r hr
      by_cases hrx : r = x
      · obtain ⟨w, hw, h1, h2, h3⟩ := hcov z (mem_insert_self _ _)
        refine ⟨w, hw, ?_, ?_, ?_⟩
        · rw [h1, hrx]
        · rw [hrx]; exact h2.trans (min_le_left _ _)
        · rw [hrx]; exact (le_max_left _ _).trans h3
      · by_cases hry : r = y
        · obtain ⟨w, hw, h1, h2, h3⟩ := hcov z (mem_insert_self _ _)
          refine ⟨w, hw, ?_, ?_, ?_⟩
          · rw [h1, hry]; exact htag
          · rw [hry]; exact h2.trans (min_le_right _ _)
          · rw [hry]; exact (le_max_right _ _).trans h3
        · exact hcov r (mem_insert_of_mem (mem_erase.2 ⟨hry, mem_erase.2 ⟨hrx, hr⟩⟩))

lemma sum_image_le_nat {α β : Type*} [DecidableEq β] (s : Finset α) (f : α → β) (g : β → ℕ) :
    ∑ y ∈ s.image f, g y ≤ ∑ x ∈ s, g (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [image_insert, sum_insert ha]
    by_cases h : f a ∈ s.image f
    · rw [insert_eq_of_mem h]; omega
    · rw [sum_insert h]; omega

/-! ## Component systems -/

/-- A component system for an observed-block configuration `Obs` (blocks of slope `σ` are
`Obs σ`): interior components `[p i, q i)` of slope `σc i`, separated within a slope by gaps
`> Γ W`, of total width `≤ W`, at distance `> Γ W` from both ends; every observed block lies in a
component of its slope, in the bottom `l + W` bits, or in the top `W` bits. -/
structure CompSys (n l Γ : ℕ) {b : ℕ} (lo hi : Fin b → ℕ) (Obs : Bool → Finset (Fin b)) where
  W : ℕ
  m : ℕ
  p : Fin m → ℕ
  q : Fin m → ℕ
  σc : Fin m → Bool
  hpq : ∀ i, p i ≤ q i
  hcov : ∀ σ, ∀ j ∈ Obs σ,
    (∃ i, σc i = σ ∧ p i ≤ lo j ∧ hi j ≤ q i) ∨ hi j ≤ l + W ∨ n - W ≤ lo j
  hwid : ∑ i, (q i - p i) ≤ W
  hsep : ∀ i i', i ≠ i' → σc i = σc i' → q i + Γ * W < p i' ∨ q i' + Γ * W < p i
  hlow : ∀ i, Γ * W < p i
  hhigh : ∀ i, q i + Γ * W < n
  hobs : ∀ i, ∃ j ∈ Obs (σc i), p i ≤ lo j ∧ hi j ≤ q i

/-- The tagged intervals of a configuration: observed blocks and the two ends, per slope. -/
def cfgPt {b : ℕ} (lo hi : Fin b → ℕ) (n : ℕ) : Bool × Option (Option (Fin b)) → Bool × ℕ × ℕ
  | (σ, none) => (σ, 0, 0)
  | (σ, some none) => (σ, n, n)
  | (σ, some (some j)) => (σ, lo j, hi j)

def cfgDom {b : ℕ} (Obs : Bool → Finset (Fin b)) : Finset (Bool × Option (Option (Fin b))) :=
  (univ : Finset Bool).biUnion (fun σ =>
    {(σ, none), (σ, some none)} ∪ (Obs σ).image (fun j => (σ, some (some j))))

lemma sum_union_le_nat {α : Type*} [DecidableEq α] (s t : Finset α) (f : α → ℕ) :
    ∑ x ∈ s ∪ t, f x ≤ ∑ x ∈ s, f x + ∑ x ∈ t, f x := by
  have := sum_union_inter (f := f) (s₁ := s) (s₂ := t); omega

lemma sum_biUnion_le_nat {ι α : Type*} [DecidableEq α] (s : Finset ι) (t : ι → Finset α)
    (f : α → ℕ) : ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [biUnion_insert, sum_insert ha]
    exact (sum_union_le_nat _ _ f).trans (by omega)

theorem compSys_exists {b : ℕ} (lo hi : Fin b → ℕ) (n l Γ W₀ β : ℕ)
    (hlohi : ∀ j, lo j ≤ hi j) (hhi : ∀ j, hi j ≤ n)
    (hβ : ∀ j, hi j - lo j ≤ β) (No : ℕ) (Obs : Bool → Finset (Fin b))
    (hNo : (Obs true).card + (Obs false).card ≤ No) (hW₀ : No * β ≤ W₀) :
    ∃ C : CompSys n l Γ lo hi Obs, W₀ ≤ C.W ∧ C.W ≤ (Γ + 2) ^ (No + 4) * W₀ ∧
      C.m ≤ No + 4 := by
  classical
  set S := (cfgDom Obs).image (cfgPt lo hi n) with hS
  have hcard : S.card ≤ No + 4 := by
    refine card_image_le.trans (card_biUnion_le.trans ?_)
    have : ∀ σ : Bool, ({(σ, none), (σ, some none)} ∪ (Obs σ).image (fun j => (σ, some (some j))) :
        Finset (Bool × Option (Option (Fin b)))).card ≤ 2 + (Obs σ).card := by
      intro σ
      refine (card_union_le _ _).trans (add_le_add (card_le_two) card_image_le)
    calc ∑ σ : Bool, ({(σ, none), (σ, some none)} ∪ (Obs σ).image (fun j => (σ, some (some j))) :
          Finset (Bool × Option (Option (Fin b)))).card
        ≤ ∑ σ : Bool, (2 + (Obs σ).card) := sum_le_sum fun σ _ => this σ
      _ ≤ No + 4 := by simp only [Fintype.sum_bool]; omega
  have hwf : ∀ x ∈ S, x.2.1 ≤ x.2.2 ∧ x.2.2 ≤ n := by
    intro x hx
    obtain ⟨d, _, rfl⟩ := mem_image.1 hx
    rcases d with ⟨σ, _ | _ | j⟩
    · simp [cfgPt]
    · simp [cfgPt]
    · exact ⟨hlohi j, hhi j⟩
  have hwid : twid S ≤ W₀ := by
    unfold twid
    refine (sum_image_le_nat _ _ (fun x : Bool × ℕ × ℕ => x.2.2 - x.2.1)).trans ?_
    refine (sum_biUnion_le_nat _ _ _).trans ?_
    have : ∀ σ : Bool, ∑ d ∈ ({(σ, none), (σ, some none)} ∪
        (Obs σ).image (fun j => (σ, some (some j))) : Finset (Bool × Option (Option (Fin b)))),
          ((cfgPt lo hi n d).2.2 - (cfgPt lo hi n d).2.1) ≤ (Obs σ).card * β := by
      intro σ
      refine (sum_union_le_nat _ _ _).trans ?_
      have h0 : ∑ d ∈ ({(σ, none), (σ, some none)} : Finset (Bool × Option (Option (Fin b)))),
          ((cfgPt lo hi n d).2.2 - (cfgPt lo hi n d).2.1) = 0 := by
        rw [sum_pair (by simp)]; simp [cfgPt]
      rw [h0, zero_add]
      refine (sum_image_le_nat _ _ _).trans ?_
      calc ∑ j ∈ Obs σ, ((cfgPt lo hi n (σ, some (some j))).2.2 -
            (cfgPt lo hi n (σ, some (some j))).2.1)
          ≤ ∑ _j ∈ Obs σ, β := sum_le_sum fun j _ => by simp only [cfgPt]; exact hβ j
        _ = (Obs σ).card * β := by rw [sum_const, smul_eq_mul]
    calc _ ≤ ∑ σ : Bool, (Obs σ).card * β := sum_le_sum fun σ _ => this σ
      _ = ((Obs true).card + (Obs false).card) * β := by simp only [Fintype.sum_bool]; ring
      _ ≤ No * β := Nat.mul_le_mul_right _ hNo
      _ ≤ W₀ := hW₀
  obtain ⟨M, W, hW1, hW2, hMc, hMwf, hcov, hcont, hwidM, hsepM⟩ :=
    scaled_merge Γ n (No + 4) S hcard hwf W₀ hwid
  -- interior components
  set I := M.filter (fun x => 0 < x.2.1 ∧ x.2.2 < n) with hI
  set e := I.equivFin
  -- width of each element of `M` is at most `W`
  have hwM : ∀ x ∈ M, x.2.2 - x.2.1 ≤ W := by
    intro x hx
    exact le_trans (single_le_sum (f := fun x : Bool × ℕ × ℕ => x.2.2 - x.2.1)
      (fun _ _ => Nat.zero_le _) hx) hwidM
  have hbot : ∀ σ, ∃ B ∈ M, B.1 = σ ∧ B.2.1 = 0 := by
    intro σ
    obtain ⟨B, hB, h1, h2, -⟩ := hcov (σ, 0, 0) (mem_image.2 ⟨(σ, none), by simp [cfgDom], rfl⟩)
    exact ⟨B, hB, h1, by simpa using h2⟩
  have htop : ∀ σ, ∃ T ∈ M, T.1 = σ ∧ T.2.2 = n := by
    intro σ
    obtain ⟨T, hT, h1, -, h3⟩ := hcov (σ, n, n) (mem_image.2 ⟨(σ, some none), by simp [cfgDom], rfl⟩)
    exact ⟨T, hT, h1, le_antisymm (hMwf T hT).2 (by simpa using h3)⟩
  have hIlow : ∀ x ∈ I, Γ * W < x.2.1 := by
    intro x hx
    obtain ⟨hxM, hx0, -⟩ := mem_filter.1 hx
    obtain ⟨B, hB, hB1, hB2⟩ := hbot x.1
    have hne : B ≠ x := fun h => by rw [← h] at hx0; omega
    rcases hsepM B hB x hxM hne hB1 with h | h
    · omega
    · omega
  have hIhigh : ∀ x ∈ I, x.2.2 + Γ * W < n := by
    intro x hx
    obtain ⟨hxM, -, hxn⟩ := mem_filter.1 hx
    obtain ⟨T, hT, hT1, hT2⟩ := htop x.1
    have hne : T ≠ x := fun h => by rw [← h] at hxn; omega
    rcases hsepM T hT x hxM hne hT1 with h | h
    · have := hMwf x hxM; omega
    · have := hMwf T hT; omega
  refine ⟨⟨W, I.card, fun i => (e.symm i).1.2.1, fun i => (e.symm i).1.2.2,
    fun i => (e.symm i).1.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hW1, hW2, ?_⟩
  · intro i; exact (hMwf _ (mem_filter.1 (e.symm i).2).1).1
  · intro σ j hj
    obtain ⟨x, hx, h1, h2, h3⟩ := hcov (σ, lo j, hi j)
      (mem_image.2 ⟨(σ, some (some j)), by cases σ <;> simp [cfgDom, hj], rfl⟩)
    simp only at h1 h2 h3
    by_cases hxI : x ∈ I
    · left
      refine ⟨e ⟨x, hxI⟩, ?_, ?_, ?_⟩ <;> simp [h1, h2, h3]
    · right
      have hxw := hwM x hx
      have hxwf := hMwf x hx
      simp only [hI, mem_filter, not_and, not_lt] at hxI
      by_cases h0 : x.2.1 = 0
      · left; have := hlohi j; omega
      · right; have := hxI hx (Nat.pos_of_ne_zero h0); omega
  · calc ∑ i, ((e.symm i).1.2.2 - (e.symm i).1.2.1) = ∑ x ∈ I, (x.2.2 - x.2.1) := by
          rw [← sum_coe_sort I]
          exact Fintype.sum_equiv e.symm _ (fun x : I => x.1.2.2 - x.1.2.1) (fun _ => rfl)
      _ ≤ twid M := sum_le_sum_of_subset (filter_subset _ _)
      _ ≤ W := hwidM
  · intro i i' hii' hσ
    have hne : (e.symm i).1 ≠ (e.symm i').1 := by
      intro h; apply hii'; apply e.symm.injective; exact Subtype.ext h
    exact hsepM _ (mem_filter.1 (e.symm i).2).1 _ (mem_filter.1 (e.symm i').2).1 hne hσ
  · intro i; exact hIlow _ (e.symm i).2
  · intro i; exact hIhigh _ (e.symm i).2
  · intro i
    obtain ⟨hxM, hx0, hxn⟩ := mem_filter.1 (e.symm i).2
    obtain ⟨r, hr, h1, h2, h3⟩ := hcont _ hxM
    obtain ⟨d, hd, rfl⟩ := mem_image.1 hr
    rcases d with ⟨σ, _ | _ | j⟩
    · simp [cfgPt] at h2; omega
    · simp [cfgPt] at h3; have := (hMwf _ hxM).2; omega
    · simp only [cfgPt] at h1 h2 h3
      have hj : j ∈ Obs σ := by
        simp only [cfgDom, mem_biUnion, mem_univ, true_and, mem_union, mem_insert,
          mem_singleton, mem_image] at hd
        obtain ⟨σ', h⟩ := hd
        rcases h with (h | h) | ⟨j', hj', h⟩
        · simp at h
        · simp at h
        · simp only [Prod.mk.injEq, Option.some.injEq] at h
          obtain ⟨rfl, rfl⟩ := h; exact hj'
      exact ⟨j, h1 ▸ hj, h2, h3⟩
  · exact (card_filter_le _ _).trans (hMc.trans hcard)

/-! ## Global column geometry, chosen component systems, good slopes -/

/-- The fixed geometry of a column bound: the partition, the exterior width `l`, the merge
parameter `Γ`, the base scale `W₀` and the block width bound `β`. -/
structure ColGeom where
  b : ℕ
  lo : Fin b → ℕ
  hi : Fin b → ℕ
  n : ℕ
  l : ℕ
  Γ : ℕ
  W₀ : ℕ
  β : ℕ
  hlohi : ∀ j, lo j ≤ hi j
  hhi : ∀ j, hi j ≤ n
  hβ : ∀ j, hi j - lo j ≤ β
  No : ℕ
  hW₀ : No * β ≤ W₀

/-- The component system chosen for a configuration (configurations of more than `No` observed
blocks get an arbitrary system). -/
def chosenSys (P : ColGeom) (Obs : Bool → Finset (Fin P.b)) :
    CompSys P.n P.l P.Γ P.lo P.hi Obs :=
  if h : (Obs true).card + (Obs false).card ≤ P.No then
    Classical.choose (compSys_exists P.lo P.hi P.n P.l P.Γ P.W₀ P.β P.hlohi P.hhi P.hβ P.No Obs
      h P.hW₀)
  else
    Classical.choose (compSys_exists P.lo P.hi P.n P.l P.Γ
      (((Obs true).card + (Obs false).card) * P.β) P.β P.hlohi P.hhi P.hβ _ Obs le_rfl le_rfl)

/-- The largest scale a chosen component system can have. -/
def ColGeom.Wmax (P : ColGeom) : ℕ := (P.Γ + 2) ^ (P.No + 4) * P.W₀

lemma chosenSys_W (P : ColGeom) (Obs : Bool → Finset (Fin P.b))
    (h : (Obs true).card + (Obs false).card ≤ P.No) :
    P.W₀ ≤ (chosenSys P Obs).W ∧ (chosenSys P Obs).W ≤ P.Wmax ∧
      (chosenSys P Obs).m ≤ P.No + 4 := by
  unfold chosenSys
  rw [dif_pos h]
  exact Classical.choose_spec
    (compSys_exists P.lo P.hi P.n P.l P.Γ P.W₀ P.β P.hlohi P.hhi P.hβ P.No Obs h P.hW₀)

/-- Slopes `a` (per word) are good for the component system `C` at level `ε₀`. -/
def CompSys.good {n l Γ : ℕ} {b : ℕ} {lo hi : Fin b → ℕ} {Obs : Bool → Finset (Fin b)}
    (C : CompSys n l Γ lo hi Obs) (a : Bool → ℕ) (ε₀ : ℝ) : Prop :=
  ∀ d : Fin C.m → ℤ, d ≠ 0 → (∀ i, |d i| < 2 ^ (2 * (C.q i - C.p i) + 3 * C.W + 3)) →
    ε₀ ≤ distInt (((2 ^ C.W : ℕ) : ℝ) *
      ∑ i, (d i : ℝ) * ((a (C.σc i) * 2 ^ l : ℕ) : ℝ) / 2 ^ C.q i)

/-- The uniform variation level of one operand. -/
def opDelta (P : ColGeom) : ℝ := 2 ^ (3 * P.No + 20) / 2 ^ P.W₀

/-- The exponent of the goodness level: a configuration of scale `W` is tested at level
`2^{(3 No + 20) W} / Lpmin`. -/
def ColGeom.X (P : ColGeom) : ℕ := 3 * P.No + 20

/-- Goodness level of the chosen system of `Obs` for pieces of length `≥ Lpmin`. -/
def goodLevel (P : ColGeom) (Obs : Bool → Finset (Fin P.b)) (Lpmin : ℕ) : ℝ :=
  (2 : ℝ) ^ (P.X * (chosenSys P Obs).W) / Lpmin

/-- The observed configuration of operand `i` (nuisances first, then dummies). -/
def opObs (P : ColGeom) (G : BlockTable P.lo P.hi) {k : ℕ} (T : Fin k → BlockTable P.lo P.hi)
    (σ : Fin k → Bool) (i : Fin (k + G.t * 2)) : Bool → Finset (Fin P.b) :=
  fun σ' => (if σ' = true then univ.image G.idx else ∅) ∪
    Sum.elim (fun q => if σ q = σ' then univ.image (T q).idx else ∅) (fun _ => ∅)
      (finSumFinEquiv.symm i)

lemma opObs_card (P : ColGeom) (G : BlockTable P.lo P.hi) {k : ℕ}
    (T : Fin k → BlockTable P.lo P.hi) (σ : Fin k → Bool) (hNoG : G.t ≤ P.No)
    (hNo : ∀ q, G.t + (T q).t ≤ P.No) (i : Fin (k + G.t * 2)) :
    (opObs P G T σ i true).card + (opObs P G T σ i false).card ≤ P.No := by
  classical
  have hG : (univ.image G.idx).card ≤ G.t := card_image_le.trans (by simp)
  unfold opObs
  rcases hs : finSumFinEquiv.symm i with q | p
  · have hT : (univ.image (T q).idx).card ≤ (T q).t := card_image_le.trans (by simp)
    have := hNo q
    cases hσ : σ q
    · simp only [Sum.elim_inl, hσ, ite_true, ite_false, Bool.false_eq_true, union_empty,
        empty_union]
      omega
    · simp only [Sum.elim_inl, hσ, ite_true, ite_false, Bool.false_eq_true, empty_union]
      have := card_union_le (univ.image G.idx) (univ.image (T q).idx)
      rw [if_neg (by decide), card_empty, add_zero]
      omega
  · simp only [Sum.elim_inr, ite_true, ite_false, Bool.false_eq_true, union_empty, card_empty]
    omega

/-- **One product on one progression piece (G7a).**  For slopes good for every operand
configuration (only second-word-free configurations are needed when all nuisances are on the
first word), the column progression bound holds with the uniform level `opDelta`. -/
theorem product_piece_bound (P : ColGeom)
    (hdisj : ∀ j j', j ≠ j' → P.lo j < P.hi j → P.lo j' < P.hi j' →
      P.hi j ≤ P.lo j' ∨ P.hi j' ≤ P.lo j)
    (hΓ : 6 ≤ P.Γ) (hW₀4 : 4 ≤ P.W₀)
    (G : BlockTable P.lo P.hi) (hGt : 1 ≤ G.t) (hG : ∀ Y, ‖G.val Y‖ ≤ 1)
    (hGinj : Function.Injective G.idx)
    (hGpos : ∀ r, P.l + P.Wmax < P.lo (G.idx r) ∧ P.lo (G.idx r) < P.hi (G.idx r) ∧
      P.hi (G.idx r) + P.Wmax < P.n)
    (k : ℕ) (T : Fin k → BlockTable P.lo P.hi) (hT : ∀ q Y, ‖(T q).val Y‖ ≤ 1)
    (hNoG : G.t ≤ P.No) (hNo : ∀ q, G.t + (T q).t ≤ P.No)
    (σ : Fin k → Bool) (asgN : Fin k → Fin G.t)
    (homit : ∀ q, σ q = true → ∀ r, (T q).idx r ≠ G.idx (asgN q))
    (smax : ℕ) (hsmax : k + 2 ≤ smax) (u : ℝ)
    (hu : ∀ s : Fin G.t → ℕ, (∀ r, 2 ≤ s r ∧ s r ≤ smax) →
      cartesianBoxNorm (fun r => P.hi (G.idx r) - P.lo (G.idx r)) s G.val ≤ u)
    (a x : Bool → ℕ) (Lpmin Lp : ℕ) (hLpmin : 2 ^ (4 * P.Wmax + 1) ≤ Lpmin) (hLp : Lpmin ≤ Lp)
    (hrange : ∀ σ', a σ' * 2 ^ P.l * Lp ≤ 4 * 2 ^ P.n)
    (hgood : ∀ Obs : Bool → Finset (Fin P.b), (Obs true).card + (Obs false).card ≤ P.No →
      ((∀ q, σ q = true) → Obs false = ∅) → (chosenSys P Obs).good a (goodLevel P Obs Lpmin)) :
    ‖∑ t ∈ range Lp, evalBlockTable G (x true + a true * 2 ^ P.l * t) *
        ∏ q, evalBlockTable (T q) (x (σ q) + a (σ q) * 2 ^ P.l * t)‖ ≤
      Lp * progMass P.b P.n Lp (k + G.t * 2) *
        (u + (2 * (((k + G.t * 2 : ℕ) : ℝ) * opDelta P)) ^
          ((1 : ℝ) / (2 : ℝ) ^ (k + G.t * 2))) := by
  classical
  have hLp0 : 0 < Lp := lt_of_lt_of_le (lt_of_lt_of_le (by positivity) hLpmin) hLp
  -- per-operand labels
  have hop : ∀ i : Fin (k + G.t * 2), ∃ Z : ℕ → ℕ,
      (∀ σ', ∀ j ∈ opObs P G T σ i σ', (σ' = true → j ≠ G.idx (opAsg asgN i)) → ∀ t t',
        Z t = Z t' → blockWord P.lo P.hi j (a σ' * 2 ^ P.l * t) =
          blockWord P.lo P.hi j (a σ' * 2 ^ P.l * t')) ∧
      condTV (range Lp) Z (fun t => blockWord P.lo P.hi (G.idx (opAsg asgN i))
        (a true * 2 ^ P.l * t)) ≤ opDelta P := by
    intro i
    set Obs := opObs P G T σ i with hObs
    have hcardO := opObs_card P G T σ hNoG hNo i
    obtain ⟨hW1, hW2, hCm⟩ := chosenSys_W P Obs hcardO
    have hgd0 := hgood Obs hcardO
    unfold goodLevel at hgd0
    obtain ⟨C, hC⟩ : ∃ C, chosenSys P Obs = C := ⟨_, rfl⟩
    rw [hC] at hW1 hW2 hCm hgd0
    set j₀ := G.idx (opAsg asgN i)
    have hj₀ : j₀ ∈ Obs true := by
      simp only [hObs, opObs]; exact mem_union_left _ (by simp [j₀])
    have hpos := hGpos (opAsg asgN i)
    have hWmax : C.W ≤ P.Wmax := hW2
    obtain ⟨i₀, hi₀⟩ : ∃ i₀, C.σc i₀ = true ∧ C.p i₀ ≤ P.lo j₀ ∧ P.hi j₀ ≤ C.q i₀ := by
      rcases C.hcov true j₀ hj₀ with h | h | h
      · exact h
      · exfalso; simp only [j₀] at h; omega
      · exfalso; simp only [j₀] at h; omega
    have hwi : ∀ i', C.q i' - C.p i' ≤ C.W := fun i' =>
      le_trans (single_le_sum (f := fun i'' => C.q i'' - C.p i'') (fun _ _ => Nat.zero_le _)
        (mem_univ i')) C.hwid
    have hgd := hgd0 (by
      intro hall
      simp only [hObs, opObs]
      rcases hs : finSumFinEquiv.symm i with q | p
      · simp [hall q]
      · simp)
    -- configuration-dependent short-class threshold and level
    set W := C.W with hWdef
    set Lmin := Lpmin / 2 ^ (4 * W) with hLmin
    have h4W : 2 ^ (4 * W + 1) ≤ Lpmin :=
      le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hLpmin
    have hLmin2 : 2 * 2 ^ (4 * W) ≤ Lpmin := by rw [pow_succ] at h4W; linarith
    have hLmin1 : 2 ≤ Lmin := by
      rw [hLmin, Nat.le_div_iff_mul_le (by positivity)]; linarith
    have hLminR : (Lpmin : ℝ) / 2 ^ (4 * W + 1) ≤ Lmin := by
      have h1 : Lpmin < (Lmin + 1) * 2 ^ (4 * W) := by
        have := Nat.lt_div_mul_add (a := Lpmin) (show 0 < 2 ^ (4 * W) by positivity)
        rw [hLmin]; linarith
      have h1' : (Lpmin : ℝ) < ((Lmin : ℝ) + 1) * 2 ^ (4 * W) := by exact_mod_cast h1
      have h2 : (2 : ℝ) ≤ Lmin := by exact_mod_cast hLmin1
      rw [div_le_iff₀ (by positivity), pow_succ]
      nlinarith [show (0 : ℝ) < 2 ^ (4 * W) by positivity]
    have hLminR2 : (Lmin : ℝ) * 2 ^ (4 * W) ≤ Lp := by
      have : Lmin * 2 ^ (4 * W) ≤ Lpmin := Nat.div_mul_le_self _ _
      have : Lmin * 2 ^ (4 * W) ≤ Lp := this.trans hLp
      exact_mod_cast this
    set ε₀ : ℝ := (2 : ℝ) ^ (P.X * W) / Lpmin with hε₀
    have hLpminR : (0 : ℝ) < Lpmin := by
      have : 0 < Lpmin := lt_of_lt_of_le (by positivity) hLpmin
      exact_mod_cast this
    have hε₀pos : 0 < ε₀ := by positivity
    obtain ⟨Z, hZ1, hZ2⟩ := operand_label P.lo P.hi P.n P.hhi P.hlohi hdisj a P.l W
      (by have := hpos.2.2; omega) Obs j₀ hpos.2.1 C.p C.q C.σc i₀ C.hcov hi₀ C.hpq W
      (fun i' => by have := hwi i'; have := C.hlow i'; nlinarith)
      Lp hLp0 Lmin (by omega) ε₀ hε₀pos (fun d hd hdH => hgd d hd hdH) hrange
    refine ⟨Z, hZ1, hZ2.trans ?_⟩
    -- uniform level
    have hX4 : P.X - 4 = 3 * P.No + 16 := by unfold ColGeom.X; omega
    have hX : P.X = 3 * P.No + 20 := rfl
    have hW2pos : (0 : ℝ) < 2 ^ W := by positivity
    have hε : 1 / (2 * (Lmin : ℝ) * ε₀) ≤ 1 / 2 ^ ((P.X - 4) * W) := by
      apply one_div_le_one_div_of_le (by positivity)
      have e1 : (2 : ℝ) ^ ((P.X - 4) * W) * 2 ^ (4 * W + 1) = 2 * 2 ^ (P.X * W) := by
        rw [← pow_add, ← pow_succ', hX4, hX]; congr 1; ring
      have : (2 : ℝ) ^ ((P.X - 4) * W) = 2 * ((Lpmin : ℝ) / 2 ^ (4 * W + 1)) * ε₀ := by
        rw [hε₀]; field_simp; linarith [e1]
      rw [this]
      gcongr
    have hεW : (1 : ℝ) / 2 ^ ((P.X - 4) * W) ≤ 1 / 2 ^ W :=
      one_div_le_one_div_of_le hW2pos (pow_le_pow_right₀ (by norm_num)
        (by rw [hX4]; exact Nat.le_mul_of_pos_left W (by omega)))
    have hm : (C.m : ℝ) ≤ P.No + 4 := by exact_mod_cast hCm
    have hsum : ∑ i', (2 * (C.q i' - C.p i') + 3 * W + 3) + W ≤
        (P.X - 4) * W + (3 * P.No + 12) := by
      rw [sum_add_distrib, sum_add_distrib, ← mul_sum]
      simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
      have := C.hwid
      have h3 : C.m * (3 * W) ≤ (P.No + 4) * (3 * W) := Nat.mul_le_mul_right _ hCm
      have h4 : C.m * 3 ≤ (P.No + 4) * 3 := Nat.mul_le_mul_right _ hCm
      have e1 : (P.No + 4) * (3 * W) = 3 * (P.No * W) + 12 * W := by ring
      have e2 : (3 * P.No + 16) * W = 3 * (P.No * W) + 16 * W := by ring
      rw [hX4, e2]; rw [e1] at h3; omega
    have hpS : (2 : ℝ) ^ (∑ i', (2 * (C.q i' - C.p i') + 3 * W + 3)) *
        (1 / 2 ^ ((P.X - 4) * W)) ≤ 2 ^ (3 * P.No + 12) / 2 ^ W := by
      generalize ∑ i', (2 * (C.q i' - C.p i') + 3 * W + 3) = S0 at hsum ⊢
      generalize (P.X - 4) * W = E0 at hsum ⊢
      rw [mul_one_div, div_le_div_iff₀ (by positivity) hW2pos, ← pow_add, ← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have hshort : 25 * (2 : ℝ) ^ (3 * W) * Lmin / Lp ≤ 25 / 2 ^ W := by
      rw [div_le_div_iff₀ (by exact_mod_cast hLp0) hW2pos]
      have e : (2 : ℝ) ^ (3 * W) * 2 ^ W = 2 ^ (4 * W) := by rw [← pow_add]; congr 1; ring
      calc 25 * (2 : ℝ) ^ (3 * W) * Lmin * 2 ^ W = 25 * (Lmin * 2 ^ (4 * W)) := by
            rw [← e]; ring
        _ ≤ 25 * Lp := by gcongr
    have hε0 : (0 : ℝ) ≤ 1 / (2 * Lmin * ε₀) := by positivity
    have hA : (C.m : ℝ) * (10 / 2 ^ W + 8 * (1 / (2 * Lmin * ε₀))) ≤
        (P.No + 4) * (18 / 2 ^ W) := by
      apply mul_le_mul hm _ (by positivity) (by positivity)
      have : 8 * (1 / (2 * (Lmin : ℝ) * ε₀)) ≤ 8 / 2 ^ W := by
        have h8 := mul_le_mul_of_nonneg_left (hε.trans hεW) (show (0 : ℝ) ≤ 8 by norm_num)
        rw [mul_one_div, mul_one_div] at h8; rw [mul_one_div]; exact h8
      linarith [show (10 : ℝ) / 2 ^ W + 8 / 2 ^ W = 18 / 2 ^ W by ring]
    have hB : (2 : ℝ) ^ (∑ i', (2 * (C.q i' - C.p i') + 3 * W + 3)) * (1 / (2 * Lmin * ε₀)) ≤
        2 ^ (3 * P.No + 12) / 2 ^ W :=
      (mul_le_mul_of_nonneg_left hε (by positivity)).trans hpS
    have hfin : 2 * ((P.No + 4 : ℝ) * (18 / 2 ^ W) + 2 ^ (3 * P.No + 12) / 2 ^ W) +
        2 * (25 / 2 ^ W) ≤ opDelta P := by
      unfold opDelta
      have hNo4 : (P.No : ℝ) + 4 ≤ 2 ^ (P.No + 4) := by
        have := Nat.lt_two_pow_self (n := P.No + 4); exact_mod_cast this.le
      have hp1 : (2 : ℝ) ^ (P.No + 4) * 2 ^ 7 ≤ 2 ^ (3 * P.No + 19) := by
        rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
      have hp2 : (2 : ℝ) ^ (3 * P.No + 12) * 2 ^ 7 = 2 ^ (3 * P.No + 19) := by
        rw [← pow_add]
      have hp3 : (2 : ℝ) ^ (3 * P.No + 20) = 2 * 2 ^ (3 * P.No + 19) := by
        rw [← pow_succ']
      have hWW : (2 : ℝ) ^ P.W₀ ≤ 2 ^ W := pow_le_pow_right₀ (by norm_num) hW1
      calc _ = (36 * ((P.No : ℝ) + 4) + 2 * 2 ^ (3 * P.No + 12) + 50) / 2 ^ W := by ring
        _ ≤ 2 ^ (3 * P.No + 20) / 2 ^ W := by
            apply div_le_div_of_nonneg_right _ hW2pos.le
            nlinarith
        _ ≤ 2 ^ (3 * P.No + 20) / 2 ^ P.W₀ :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hWW
    linarith
  choose Z hZ1 hZ2 using hop
  refine column_progression_bound P.lo P.hi P.n (fun j => (P.hlohi j).trans (P.hhi j)) P.hhi
    (fun σ' => a σ' * 2 ^ P.l) x Lp hLp0 G hGt hG k T hT σ asgN smax hsmax u hu Z ?_ ?_ _ hZ2
  · intro i r hr t t' hz
    refine hZ1 i true (G.idx r) ?_ (fun _ h => hr (hGinj h).symm) t t' hz
    simp only [opObs]; exact mem_union_left _ (by simp)
  · intro q r t t' hz
    refine hZ1 (Fin.castAdd (G.t * 2) q) (σ q) ((T q).idx r) ?_ ?_ t t' hz
    · simp only [opObs, finSumFinEquiv_symm_apply_castAdd, Sum.elim_inl]
      exact mem_union_right _ (by simp)
    · intro hσ
      simp only [opAsg, finSumFinEquiv_symm_apply_castAdd, Sum.elim_inl]
      exact homit q hσ r

end

end ColumnCS
