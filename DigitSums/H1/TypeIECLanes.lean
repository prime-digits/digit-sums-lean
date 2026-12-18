import Mathlib
import DigitSums.H1.TypeIECSites

/-!
# Special sites, lanes, tiles and units (proof of `lem:EC`)

Final text `/tmp/final/P1.tex`, ll. 2616–2620 (proof of `lem:EC`): "In each word pick one special
residue in `T` following a cyclic gap …, and in each fragment keep selected sites starting at the
first special site `i ≥ 2L` … For each retained special site `i'` reserve the lane `[i'-g, i']`,
which contains no other selected site. … Tile each surviving fragment from `i-g` upwards in
lengths `B` (last truncated), prepending one full tile below `i-g`. Each lane lies in one tile
since `B ∣ L`, and no tile holds two lanes."

An `ECChoice` records `g`, `L`, the special residues `r_b` and the retained sites; `ECChoice.Good`
records the properties used (first special site at `L + r_b`, the gap below special residues,
`B = 2g + 4 ∣ L`). Tile `k` of fragment `f` is `tileOf B σ_f` with `σ_f = (L + r - g) mod B`
(tile `0` is the prepended tile); the unit of a site is the pair (fragment, tile).

Rigor: everything here is proved in Lean (standard axioms).
-/

open Finset
open scoped BigOperators

noncomputable section

set_option linter.unusedSectionVars false

namespace DigitSums.H1.TypeI

namespace Layout

variable {u : ℕ} (Λ : Layout u)

lemma site_injective (f : Fin Λ.F₀) : Function.Injective (Λ.site f) := by
  intro a b h
  have := Λ.e.symm.injective h
  simpa using this

lemma len_le (f : Fin Λ.F₀) : Λ.len f ≤ Λ.n := by
  simpa using Fintype.card_le_of_injective _ (Λ.site_injective f)

lemma pos_lt_n (i : Fin Λ.n) : Λ.pos i < Λ.n := (Λ.pos_lt i).trans_le (Λ.len_le _)

@[simp] lemma word_site (f : Fin Λ.F₀) (t : Fin (Λ.len f)) : Λ.word (Λ.site f t) = Λ.wd f := by
  simp [word]

end Layout

/-- The choices made in the proof of `lem:EC`: `g`, `L`, a special residue `r_b` per word and
the retained sites. -/
structure ECChoice {u : ℕ} (Λ : Layout u) where
  g : ℕ
  L : ℕ
  r : Fin u → ℕ
  ret : Fin Λ.n → Bool

namespace ECChoice

variable {u : ℕ} {Λ : Layout u} (c : ECChoice Λ)

/-- `B = 2g + 4`. -/
def B : ℕ := 2 * c.g + 4

/-- `H = 2^g`. -/
def H : ℕ := 2 ^ c.g

/-- Offset of the tiles of fragment `f`. -/
def σ (f : Fin Λ.F₀) : ℕ := (c.L + c.r (Λ.wd f) - c.g) % c.B

/-- Properties of the choices. -/
structure Good : Prop where
  hg : 1 ≤ c.g
  hL : 0 < c.L
  hBL : c.B ∣ c.L
  hr : ∀ b, c.r b < c.L
  ge : ∀ i, c.ret i = true → c.L + c.r (Λ.word i) ≤ Λ.pos i
  gap : ∀ i, c.ret i = true → ∀ o, 1 ≤ o → o ≤ c.g → (Λ.pos i + o) % c.L ≠ c.r (Λ.word i)
  sp : ∀ i, Λ.pos i % c.L = c.r (Λ.word i) → c.L + c.r (Λ.word i) ≤ Λ.pos i → c.ret i = true

/-- Retained special sites. -/
def special (i : Fin Λ.n) : Bool := c.ret i && decide (Λ.pos i % c.L = c.r (Λ.word i))

/-- Retained ordinary sites. -/
def retOrd (i : Fin Λ.n) : Bool := c.ret i && !decide (Λ.pos i % c.L = c.r (Λ.word i))

/-- Starts of lanes `[i' - g, i']` of special sites `i'`. -/
def laneStart (i : Fin Λ.n) : Bool :=
  decide ((Λ.pos i + c.g) % c.L = c.r (Λ.word i) ∧ c.L + c.r (Λ.word i) ≤ Λ.pos i + c.g ∧
    Λ.pos i + c.g < Λ.len (Λ.frag i))

/-- The tile of a site. -/
def tile (i : Fin Λ.n) : ℕ := tileOf c.B (c.σ (Λ.frag i)) (Λ.pos i)

lemma B_pos : 0 < c.B := by unfold B; omega

lemma σ_lt (f : Fin Λ.F₀) : c.σ f < c.B := Nat.mod_lt _ c.B_pos

lemma tile_le (i : Fin Λ.n) : c.tile i ≤ Λ.pos i + 1 := by
  unfold tile tileOf
  have hB := c.B_pos
  calc (Λ.pos i + c.B - c.σ (Λ.frag i)) / c.B ≤ (Λ.pos i + c.B) / c.B :=
        Nat.div_le_div_right (by omega)
    _ = Λ.pos i / c.B + 1 := by rw [Nat.add_div_right _ hB]
    _ ≤ Λ.pos i + 1 := by have := Nat.div_le_self (Λ.pos i) c.B; omega

lemma tile_lt (i : Fin Λ.n) : c.tile i < Λ.n + 2 := by
  have := c.tile_le i; have := Λ.pos_lt_n i; omega

lemma unit_lt {F N k : ℕ} (f : Fin F) (hk : k < N) : f.val * N + k < F * N := by
  calc f.val * N + k < f.val * N + N := by omega
    _ = (f.val + 1) * N := by ring
    _ ≤ F * N := Nat.mul_le_mul_right _ f.isLt

/-- The unit (fragment, tile) of a site. -/
def unitOf (i : Fin Λ.n) : Fin (Λ.F₀ * (Λ.n + 2)) :=
  ⟨(Λ.frag i).val * (Λ.n + 2) + c.tile i, unit_lt _ (c.tile_lt i)⟩

lemma unitOf_eq_iff {i i' : Fin Λ.n} :
    c.unitOf i = c.unitOf i' ↔ Λ.frag i = Λ.frag i' ∧ c.tile i = c.tile i' := by
  constructor
  · intro h
    have h' := congrArg Fin.val h
    simp only [unitOf] at h'
    have h1 := c.tile_lt i
    have h2 := c.tile_lt i'
    have hd : ∀ a k : ℕ, k < Λ.n + 2 → (a * (Λ.n + 2) + k) / (Λ.n + 2) = a := by
      intro a k hk
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hk, zero_add]
    have hm : ∀ a k : ℕ, k < Λ.n + 2 → (a * (Λ.n + 2) + k) % (Λ.n + 2) = k := by
      intro a k hk
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hk]
    refine ⟨Fin.ext ?_, ?_⟩
    · rw [← hd (Λ.frag i).val _ h1, h', hd _ _ h2]
    · rw [← hm (Λ.frag i).val _ h1, h', hm _ _ h2]
  · rintro ⟨h1, h2⟩
    simp only [unitOf, h1, h2]

lemma tlo_tile_le (i : Fin Λ.n) : tlo c.B (c.σ (Λ.frag i)) (c.tile i) ≤ Λ.pos i :=
  tlo_tileOf_le c.B_pos (c.σ_lt _) _

lemma lt_tlo_tile_succ (i : Fin Λ.n) : Λ.pos i < tlo c.B (c.σ (Λ.frag i)) (c.tile i + 1) :=
  lt_tlo_tileOf_succ c.B_pos (c.σ_lt _) _

lemma twid_le (f : Fin Λ.F₀) (k : ℕ) : twid c.B (c.σ f) k ≤ c.B := by
  rcases Nat.eq_zero_or_pos k with h | h
  · subst h; unfold twid tlo; simp; exact (c.σ_lt f).le
  · rw [twid_pos_eq k h]

/-- `tileOf t = k` on `[tlo k, tlo (k+1))`. -/
lemma tileOf_eq {B σ : ℕ} (hB : 0 < B) (hσ : σ < B) {k t : ℕ} (h1 : tlo B σ k ≤ t)
    (h2 : t < tlo B σ (k + 1)) : tileOf B σ t = k := by
  have a := le_tileOf_of_tlo_le hB hσ h1
  by_contra hne
  have h3 := tlo_mono (B := B) (σ := σ) hσ.le (show k + 1 ≤ tileOf B σ t by omega)
  have h4 := tlo_tileOf_le hB hσ t
  omega

/-- A position `t ≡ σ (mod B)` starts its tile. -/
lemma tlo_tileOf_of_mod {B σ t : ℕ} (hB : 0 < B) (hσ : σ < B) (ht : t % B = σ) :
    tlo B σ (tileOf B σ t) = t ∧ 1 ≤ tileOf B σ t := by
  obtain ⟨q, hq⟩ : ∃ q, q = t / B := ⟨_, rfl⟩
  have ht' : t = B * q + σ := by have := Nat.div_add_mod t B; rw [ht, ← hq] at this; omega
  clear hq ht
  subst ht'
  have htile : tileOf B σ (B * q + σ) = q + 1 := by
    unfold tileOf
    rw [show B * q + σ + B - σ = B * (q + 1) by rw [Nat.mul_add, mul_one]; omega,
      Nat.mul_div_cancel_left _ hB]
  refine ⟨?_, by omega⟩
  rw [htile]
  unfold tlo
  rw [if_neg (by omega), Nat.add_sub_cancel, mul_comm]
  omega

variable {c}

/-- Lane starts lie at `σ` modulo `B`. -/
lemma pos_mod_of_laneStart (hc : c.Good) {i : Fin Λ.n} (h : c.laneStart i = true) :
    Λ.pos i % c.B = c.σ (Λ.frag i) := by
  simp only [laneStart, decide_eq_true_eq] at h
  obtain ⟨h1, h2, -⟩ := h
  have hr := hc.hr (Λ.word i)
  have hgL : c.g < c.L := by
    obtain ⟨m, hm⟩ := hc.hBL
    have : c.B ≤ c.L := Nat.le_of_dvd hc.hL hc.hBL
    unfold B at this; omega
  have e1 : Λ.pos i + c.g ≡ (c.L + c.r (Λ.word i) - c.g) + c.g [MOD c.L] := by
    unfold Nat.ModEq
    rw [h1, show c.L + c.r (Λ.word i) - c.g + c.g = c.r (Λ.word i) + c.L by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hr]
  have e2 := Nat.ModEq.add_right_cancel' c.g (e1.of_dvd hc.hBL)
  exact e2

/-- A lane start starts its tile, which is not the prepended tile. -/
lemma tlo_tile_of_laneStart (hc : c.Good) {i : Fin Λ.n} (h : c.laneStart i = true) :
    tlo c.B (c.σ (Λ.frag i)) (c.tile i) = Λ.pos i ∧ 1 ≤ c.tile i :=
  tlo_tileOf_of_mod c.B_pos (c.σ_lt _) (pos_mod_of_laneStart hc h)

/-- No tile holds two lane starts. -/
lemma laneStart_unique (hc : c.Good) {i i' : Fin Λ.n} (h : c.laneStart i = true)
    (h' : c.laneStart i' = true) (hu : c.unitOf i = c.unitOf i') : i = i' := by
  obtain ⟨hf, ht⟩ := c.unitOf_eq_iff.1 hu
  have a := (tlo_tile_of_laneStart hc h).1
  have b := (tlo_tile_of_laneStart hc h').1
  rw [hf, ht] at a
  exact Λ.site_inj hf (a.symm.trans b)

/-- Retained sites are not lane starts. -/
lemma laneStart_of_ret (hc : c.Good) {i : Fin Λ.n} (h : c.ret i = true) :
    c.laneStart i = false := by
  have := hc.gap i h c.g hc.hg le_rfl
  simp only [laneStart, decide_eq_false_iff_not, not_and]
  intro h1; exact absurd h1 this

variable (c)

/-- The site starting the tile of `i`. -/
def tss (i : Fin Λ.n) : Fin Λ.n :=
  Λ.site (Λ.frag i) ⟨tlo c.B (c.σ (Λ.frag i)) (c.tile i), (c.tlo_tile_le i).trans_lt (Λ.pos_lt i)⟩

@[simp] lemma frag_tss (i : Fin Λ.n) : Λ.frag (c.tss i) = Λ.frag i := by simp [tss]

@[simp] lemma pos_tss (i : Fin Λ.n) :
    Λ.pos (c.tss i) = tlo c.B (c.σ (Λ.frag i)) (c.tile i) := by simp [tss]

@[simp] lemma word_tss (i : Fin Λ.n) : Λ.word (c.tss i) = Λ.word i := by
  simp [Layout.word]

/-- The special site of a lane start. -/
def spOf (i : Fin Λ.n) : Fin Λ.n :=
  if h : Λ.pos i + c.g < Λ.len (Λ.frag i) then Λ.site (Λ.frag i) ⟨Λ.pos i + c.g, h⟩ else i

variable {c}

/-- A special site lies at offset `g` of a lane starting its tile. -/
lemma special_lane (hc : c.Good) {i : Fin Λ.n} (h : c.special i = true) :
    c.laneStart (c.tss i) = true ∧ Λ.pos i = Λ.pos (c.tss i) + c.g := by
  simp only [special, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hret, hmod⟩ := h
  have hge := hc.ge i hret
  have hlen := Λ.pos_lt i
  -- the lane start below `i`
  have hgr : c.g ≤ Λ.pos i := by
    have : c.g < c.L := by
      have : c.B ≤ c.L := Nat.le_of_dvd hc.hL hc.hBL
      unfold B at this; omega
    omega
  set s₀ := Λ.site (Λ.frag i) ⟨Λ.pos i - c.g, by omega⟩
  have hs₀ : c.laneStart s₀ = true := by
    simp only [laneStart, decide_eq_true_eq, s₀, Λ.pos_site, Λ.frag_site, Λ.word_site]
    refine ⟨?_, ?_, ?_⟩
    · rw [Nat.sub_add_cancel hgr]; exact hmod
    · rw [Nat.sub_add_cancel hgr]; exact hge
    · rw [Nat.sub_add_cancel hgr]; exact hlen
  obtain ⟨ht₀, hk₀⟩ := tlo_tile_of_laneStart hc hs₀
  have hfs₀ : Λ.frag s₀ = Λ.frag i := by simp [s₀]
  have hps₀ : Λ.pos s₀ = Λ.pos i - c.g := by simp [s₀]
  have ht₀' : tlo c.B (c.σ (Λ.frag i)) (c.tile s₀) = Λ.pos s₀ := by rw [← hfs₀]; exact ht₀
  -- `i` lies in the tile of `s₀`
  have htile : c.tile i = c.tile s₀ := by
    show tileOf c.B (c.σ (Λ.frag i)) (Λ.pos i) = c.tile s₀
    apply tileOf_eq c.B_pos (c.σ_lt _)
    · rw [ht₀', hps₀]; omega
    · rw [tlo_succ_eq (c.σ_lt _).le, twid_pos_eq _ hk₀, ht₀', hps₀]; unfold B; omega
  have htss : c.tss i = s₀ := by
    symm
    apply Λ.site_inj
    · simp [hfs₀]
    · rw [pos_tss, htile, ht₀']
  rw [htss]
  exact ⟨hs₀, by rw [hps₀]; omega⟩

/-- Conversely, offset `g` of a lane starting the tile is special. -/
lemma special_of_lane (hc : c.Good) {i : Fin Λ.n} (h : c.laneStart (c.tss i) = true)
    (hp : Λ.pos i = Λ.pos (c.tss i) + c.g) : c.special i = true := by
  simp only [laneStart, decide_eq_true_eq, frag_tss, word_tss] at h
  obtain ⟨h1, h2, -⟩ := h
  rw [← hp] at h1 h2
  simp only [special, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨hc.sp i h1 h2, h1⟩

lemma special_iff (hc : c.Good) (i : Fin Λ.n) :
    c.special i = true ↔ c.laneStart (c.tss i) = true ∧ Λ.pos i = Λ.pos (c.tss i) + c.g :=
  ⟨special_lane hc, fun h => special_of_lane hc h.1 h.2⟩

lemma spOf_tss (hc : c.Good) {i : Fin Λ.n} (h : c.special i = true) : c.spOf (c.tss i) = i := by
  obtain ⟨-, hp⟩ := special_lane hc h
  unfold spOf
  rw [dif_pos (by rw [frag_tss, ← hp]; exact Λ.pos_lt i)]
  symm
  apply Λ.site_inj
  · simp
  · simp [hp]

lemma ret_of_special {i : Fin Λ.n} (h : c.special i = true) : c.ret i = true := by
  simp only [special, Bool.and_eq_true] at h; exact h.1

lemma retOrd_eq (i : Fin Λ.n) : c.retOrd i = (c.ret i && !c.special i) := by
  simp only [retOrd, special]
  cases c.ret i <;> simp

/-- Units contain at most `B` sites. -/
lemma card_unit_le (c : ECChoice Λ) (τ : Fin (Λ.F₀ * (Λ.n + 2))) :
    (univ.filter fun i => c.unitOf i = τ).card ≤ c.B := by
  classical
  rcases (univ.filter fun i => c.unitOf i = τ).eq_empty_or_nonempty with h | ⟨i₀, hi₀⟩
  · rw [h]; simp
  have hi₀' : c.unitOf i₀ = τ := (Finset.mem_filter.1 hi₀).2
  have hmap : ∀ i ∈ univ.filter (fun i => c.unitOf i = τ),
      Λ.pos i - tlo c.B (c.σ (Λ.frag i₀)) (c.tile i₀) ∈ Finset.range c.B := by
    intro i hi
    have hu : c.unitOf i = c.unitOf i₀ := (Finset.mem_filter.1 hi).2.trans hi₀'.symm
    obtain ⟨hf, ht⟩ := c.unitOf_eq_iff.1 hu
    have h1 := c.tlo_tile_le i
    have h2 := c.lt_tlo_tile_succ i
    rw [hf, ht] at h1 h2
    rw [tlo_succ_eq (c.σ_lt _).le] at h2
    have h3 := c.twid_le (Λ.frag i₀) (c.tile i₀)
    rw [Finset.mem_range]
    omega
  have hinj : Set.InjOn (fun i => Λ.pos i - tlo c.B (c.σ (Λ.frag i₀)) (c.tile i₀))
      (univ.filter (fun i => c.unitOf i = τ)) := by
    intro i hi i' hi' h
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hi hi'
    obtain ⟨hf, ht⟩ := c.unitOf_eq_iff.1 (hi.trans hi'.symm)
    obtain ⟨hf₀, ht₀⟩ := c.unitOf_eq_iff.1 (hi.trans hi₀'.symm)
    have h1 := c.tlo_tile_le i
    have h1' := c.tlo_tile_le i'
    rw [hf₀, ht₀] at h1
    rw [← hf, ← ht, hf₀, ht₀] at h1'
    simp only at h
    exact Λ.site_inj hf (by omega)
  calc _ ≤ (Finset.range c.B).card := Finset.card_le_card_of_injOn _ hmap hinj
    _ = c.B := Finset.card_range _

/-- Units contain at most one lane start. -/
lemma card_unit_laneStart_le (hc : c.Good) (τ : Fin (Λ.F₀ * (Λ.n + 2))) :
    (univ.filter fun i => c.unitOf i = τ ∧ c.laneStart i = true).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro i hi i' hi'
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hi'
  exact laneStart_unique hc hi.2 hi'.2 (hi.1.trans hi'.1.symm)

end ECChoice

end DigitSums.H1.TypeI
