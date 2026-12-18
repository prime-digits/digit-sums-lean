import Mathlib
import DigitSums.H1.TypeIECLanes
import DigitSums.H1.TypeIECPhase

/-!
# Vertices of the switched cube (proof of `lem:EC`)

Final text `/tmp/final/P1.tex`, ll. 2622–2625 (proof of `lem:EC`): "Every marked run starts after
a reset or prepended tile, killing incoming carries `≤ H`; each marked lane displays `kv` at a
vertex taking `k` second endpoints, fitting even for `k = H`, and no carry leaves a marked run.
Condition on all coins and unmarked data. Every vertex is affine in the remaining switches over
`F₂` …"

The independent data of the endpoint cube are, per site `i`, a base bit and, at a lane start, the
two endpoint bits of each of the `H` directions of its word (`Γ i`). For a vertex `ω` the bits of
`x + ∑_d (endpoint of d selected by ω)` are `vb γ ω`. On the switch law (`fillSite`: fair base
bits at retained ordinary sites, at a lane start one fair bit copied into all second endpoints)
on the marked units `S`, with arbitrary data `d` on the other units and reset (zero) data on a
unit below a marked one, we prove (`vb_fill`)
`vb (fill y) ω = vb (fill 0) ω + Lin_{k(ω)} y`, where `Lin_κ` is `F₂`-linear in the switches `y`
and depends on `ω` only through the counts `k(ω)` of second endpoints per word.

Rigor: everything here is proved in Lean (standard axioms).
-/

open Finset
open scoped BigOperators

noncomputable section

set_option linter.unusedSectionVars false

namespace DigitSums.H1.TypeI

/-! ## Local sums on a tile -/

/-- On a window `[a, a + w)`, if the digit sums are `A + K·[u = 0]` with `A` a `0/1` vector
vanishing on `[a, a + g]` when `K ≠ 0` and `K < 2^{g+1}`, then the local sum does not carry out
and its digits are `A + digits(K)`. -/
lemma local_sum_struct {κ : Type*} [Fintype κ] (n : κ → ℕ) (a w g K : ℕ) (A : ℕ → ℕ)
    (hE : ∀ u < w, ∑ o, dig (n o) (a + u) = A (a + u) + if u = 0 then K else 0)
    (hA : ∀ u < w, A (a + u) ≤ 1)
    (hgap : K ≠ 0 → g + 1 ≤ w ∧ ∀ u ≤ g, A (a + u) = 0)
    (hK : K < 2 ^ (g + 1)) :
    ∑ o, n o / 2 ^ a % 2 ^ w < 2 ^ w ∧
      ∀ u < w, dig (∑ o, n o / 2 ^ a % 2 ^ w) u = A (a + u) + dig K u := by
  have hsum : ∑ o, n o / 2 ^ a % 2 ^ w =
      ∑ u : Fin w, A (a + u) * 2 ^ (u : ℕ) + K := by
    simp_rw [local_eq_sum]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul]
    have h1 : ∀ u : Fin w, (∑ o, dig (n o) (a + u)) * 2 ^ (u : ℕ) =
        A (a + u) * 2 ^ (u : ℕ) + (if (u : ℕ) = 0 then K else 0) := by
      intro u
      rw [hE u u.isLt, add_mul]
      congr 1
      split_ifs with h <;> simp [h]
    rw [Finset.sum_congr rfl fun u _ => h1 u, Finset.sum_add_distrib]
    congr 1
    rcases Nat.eq_zero_or_pos K with hK0 | hK0
    · simp [hK0]
    · obtain ⟨hw, -⟩ := hgap hK0.ne'
      rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin w)]
      · simp
      · intro b _ hb
        rw [if_neg]; intro h; exact hb (Fin.ext h)
      · simp
  rw [hsum]
  rcases Nat.eq_zero_or_pos K with hK0 | hK0
  · subst hK0
    have := digits_sum (fun u : Fin w => A (a + u)) (fun u => hA u u.isLt)
    simp only [add_zero]
    refine ⟨this.1, fun u hu => ?_⟩
    have := this.2 ⟨u, hu⟩
    simp only at this
    rw [this]; simp [dig]
  · obtain ⟨hw, hz⟩ := hgap hK0.ne'
    have := local_add_small hw (fun u : Fin w => A (a + u)) (fun u => hA u u.isLt)
      (fun u hu => hz u hu) hK
    exact ⟨this.1, fun u hu => this.2 ⟨u, hu⟩⟩

namespace Layout

variable {u : ℕ} (Λ : Layout u)

/-- The marked tiles of fragment `f`. -/
def Mset (S : Finset (Fin (Λ.F₀ * (Λ.n + 2)))) (f : Fin Λ.F₀) : Finset ℕ :=
  (Finset.range (Λ.n + 2)).filter fun k => ∃ τ ∈ S, τ.val = f.val * (Λ.n + 2) + k

/-- The value at a position `t` of fragment `f` of a function of sites (`0` beyond the end). -/
def atPos (f : Fin Λ.F₀) (t : ℕ) (P : Fin Λ.n → ℕ) : ℕ :=
  if h : t < Λ.len f then P (Λ.site f ⟨t, h⟩) else 0

lemma atPos_site (i : Fin Λ.n) (P : Fin Λ.n → ℕ) : Λ.atPos (Λ.frag i) (Λ.pos i) P = P i := by
  unfold atPos
  rw [dif_pos (Λ.pos_lt i), Λ.site_frag_pos]

end Layout

namespace ECChoice

variable {u : ℕ} {Λ : Layout u} (c : ECChoice Λ)

/-! ## Site data and vertices -/

/-- Number of endpoint slots at a site: `H` at a lane start, `0` elsewhere. -/
def hc (i : Fin Λ.n) : ℕ := if c.laneStart i then c.H else 0

/-- The independent data at a site: a base bit and the endpoint pairs of a lane start. -/
abbrev Γ (i : Fin Λ.n) := ZMod 2 × (Fin (c.hc i) → ZMod 2 × ZMod 2)

/-- The endpoint pair of direction `ℓ` at a site. -/
def epAt (i : Fin Λ.n) (γ : c.Γ i) (ℓ : Fin c.H) : ZMod 2 × ZMod 2 :=
  if h : (ℓ : ℕ) < c.hc i then γ.2 ⟨ℓ, h⟩ else 0

/-- The lane-start bits of the endpoint of direction `d` on side `side`. -/
def laneVec (γ : ∀ i, c.Γ i) (d : Σ _b : Fin u, Fin c.H) (side : Bool) : Fin Λ.n → ZMod 2 :=
  fun i => if c.laneStart i = true ∧ Λ.word i = d.1 then
    (if side then (c.epAt i (γ i) d.2).2 else (c.epAt i (γ i) d.2).1) else 0

/-- The base bits. -/
def baseOf (γ : ∀ i, c.Γ i) : Fin Λ.n → ZMod 2 := fun i => (γ i).1

/-- The bits of the vertex `ω`. -/
def vb (γ : ∀ i, c.Γ i) (ω : (Σ _b : Fin u, Fin c.H) → Bool) : Fin Λ.n → ZMod 2 :=
  Λ.bitsOf (Λ.xOf (c.baseOf γ) + ∑ d, Λ.xOf (c.laneVec γ d (ω d)))

/-- The summands on fragment `f`: base, and the `H` directions of its word. -/
def nfam (γ : ∀ i, c.Γ i) (ω : (Σ _b : Fin u, Fin c.H) → Bool) (f : Fin Λ.F₀) :
    Option (Fin c.H) → ℕ
  | none => Λ.num (c.baseOf γ) f
  | some ℓ => Λ.num (c.laneVec γ ⟨Λ.wd f, ℓ⟩ (ω ⟨Λ.wd f, ℓ⟩)) f

lemma vb_eq (γ : ∀ i, c.Γ i) (ω : (Σ _b : Fin u, Fin c.H) → Bool) (i : Fin Λ.n) :
    c.vb γ ω i = (dig (∑ o, c.nfam γ ω (Λ.frag i) o) (Λ.pos i) : ZMod 2) := by
  unfold vb Layout.bitsOf
  rw [Pi.add_apply, Finset.sum_apply, Λ.val_xOf_add_sum, dig_mod _ _ _ (Λ.pos_lt i)]
  have key : Λ.num (c.baseOf γ) (Λ.frag i) +
      ∑ d, Λ.num (c.laneVec γ d (ω d)) (Λ.frag i) = ∑ o, c.nfam γ ω (Λ.frag i) o := by
    rw [Fintype.sum_option]
    congr 1
    rw [Fintype.sum_sigma, Finset.sum_eq_single (Λ.wd (Λ.frag i))]
    · rfl
    · intro b _ hb
      refine Finset.sum_eq_zero fun ℓ _ => ?_
      unfold Layout.num
      refine Finset.sum_eq_zero fun t _ => ?_
      simp only [laneVec, Λ.word_site]
      rw [if_neg (by rintro ⟨-, h⟩; exact hb h.symm)]
      simp
    · simp
  rw [key]

/-! ## The switch law -/

/-- The switch value at a site: base bit `y` at a retained ordinary site, `0` elsewhere; at a lane
start the bit `y` in every second endpoint. -/
def fillSite (i : Fin Λ.n) (y : ZMod 2) : c.Γ i := (if c.retOrd i then y else 0, fun _ => (0, y))

/-- Switch data on the units of `S`, the data `d` elsewhere. -/
def fillS (S : Finset (Fin (Λ.F₀ * (Λ.n + 2)))) (d : ∀ i, c.Γ i) (y : Fin Λ.n → ZMod 2) :
    ∀ i, c.Γ i :=
  fun i => if c.unitOf i ∈ S then c.fillSite i (y i) else d i

lemma unit_mem_iff (S : Finset (Fin (Λ.F₀ * (Λ.n + 2)))) (i : Fin Λ.n) :
    c.unitOf i ∈ S ↔ c.tile i ∈ Λ.Mset S (Λ.frag i) := by
  simp only [Layout.Mset, Finset.mem_filter, Finset.mem_range]
  constructor
  · intro h; exact ⟨c.tile_lt i, _, h, rfl⟩
  · rintro ⟨-, τ, hτ, he⟩
    have : τ = c.unitOf i := Fin.ext he
    rwa [← this]

lemma val_ite_zero (p : Prop) [Decidable p] (y : ZMod 2) :
    (if p then y else 0).val = if p then y.val else 0 := by
  split_ifs <;> simp

/-- Digit sums of the summands at a switched site. -/
lemma sum_dig_fill (S : Finset (Fin (Λ.F₀ * (Λ.n + 2)))) (d : ∀ i, c.Γ i)
    (y : Fin Λ.n → ZMod 2) (ω : (Σ _b : Fin u, Fin c.H) → Bool) (s : Fin Λ.n)
    (hs : c.unitOf s ∈ S) :
    ∑ o, dig (c.nfam (c.fillS S d y) ω (Λ.frag s) o) (Λ.pos s) =
      (if c.retOrd s then (y s).val else 0) +
        (if c.laneStart s then kvec ω (Λ.word s) * (y s).val else 0) := by
  rw [Fintype.sum_option]
  congr 1
  · simp only [nfam, Λ.dig_num_site, baseOf, fillS, if_pos hs, fillSite, val_ite_zero]
  · simp only [nfam, Λ.dig_num_site]
    by_cases hl : c.laneStart s = true
    · rw [if_pos hl]
      have hlt : ∀ ℓ : Fin c.H, (ℓ : ℕ) < c.hc s := by
        intro ℓ; simp only [hc, hl, if_true]; exact ℓ.isLt
      have : ∀ ℓ : Fin c.H, (c.laneVec (c.fillS S d y) ⟨Λ.wd (Λ.frag s), ℓ⟩
          (ω ⟨Λ.wd (Λ.frag s), ℓ⟩) s).val = if ω ⟨Λ.word s, ℓ⟩ = true then (y s).val else 0 := by
        intro ℓ
        simp only [laneVec, epAt, dif_pos (hlt ℓ), fillS, if_pos hs, fillSite]
        rw [if_pos ⟨hl, rfl⟩]
        unfold Layout.word
        cases ω ⟨Λ.wd (Λ.frag s), ℓ⟩ <;> simp
      rw [Finset.sum_congr rfl fun ℓ _ => this ℓ, Finset.sum_ite, Finset.sum_const_zero,
        add_zero, Finset.sum_const, smul_eq_mul]
      rfl
    · rw [if_neg hl]
      refine Finset.sum_eq_zero fun ℓ _ => ?_
      simp only [laneVec]
      rw [if_neg (by rintro ⟨h, -⟩; exact hl h)]
      simp

/-! ## Carries -/

variable {c}

lemma H_lt_pow (hc : c.Good) : c.H + 1 ≤ 2 ^ c.B := by
  unfold H B
  have : 2 ^ c.g ≤ 2 ^ (2 * c.g + 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have := Nat.one_le_two_pow (n := 2 * c.g + 3)
  rw [pow_succ]; omega

/-- Digit sums on a marked tile: retained ordinary bits plus `k(ω) y` at the lane start. -/
lemma sum_dig_tile (hc : c.Good) (S : Finset (Fin (Λ.F₀ * (Λ.n + 2)))) (d : ∀ i, c.Γ i)
    (y : Fin Λ.n → ZMod 2) (ω : (Σ _b : Fin u, Fin c.H) → Bool) (f : Fin Λ.F₀) (k : ℕ)
    (hk : k ∈ Λ.Mset S f) (v : ℕ) (hv : v < twid c.B (c.σ f) k) :
    ∑ o, dig (c.nfam (c.fillS S d y) ω f o) (tlo c.B (c.σ f) k + v) =
      Λ.atPos f (tlo c.B (c.σ f) k + v) (fun s => if c.retOrd s then (y s).val else 0) +
        if v = 0 then Λ.atPos f (tlo c.B (c.σ f) k)
          (fun s => if c.laneStart s then kvec ω (Λ.wd f) * (y s).val else 0) else 0 := by
  set t := tlo c.B (c.σ f) k + v
  by_cases ht : t < Λ.len f
  · set s := Λ.site f ⟨t, ht⟩
    have hfs : Λ.frag s = f := by simp [s]
    have hps : Λ.pos s = t := by simp [s]
    have htile : c.tile s = k := by
      unfold tile
      rw [hfs, hps]
      apply tileOf_eq c.B_pos (c.σ_lt f) (by omega)
      rw [tlo_succ_eq (c.σ_lt f).le]; omega
    have hsS : c.unitOf s ∈ S := by rw [c.unit_mem_iff, htile, hfs]; exact hk
    have h1 := c.sum_dig_fill S d y ω s hsS
    rw [hfs, hps] at h1
    rw [h1]
    have hA : Λ.atPos f t (fun s => if c.retOrd s then (y s).val else 0) =
        if c.retOrd s then (y s).val else 0 := by
      rw [← hfs, ← hps, Λ.atPos_site]
    rw [hA]
    have hws : Λ.word s = Λ.wd f := by simp [Layout.word, hfs]
    suffices hB : (if v = 0 then Λ.atPos f (tlo c.B (c.σ f) k)
        (fun s => if c.laneStart s then kvec ω (Λ.wd f) * (y s).val else 0) else 0) =
        (if c.laneStart s then kvec ω (Λ.word s) * (y s).val else 0) by rw [hB]
    by_cases hl : c.laneStart s = true
    · obtain ⟨hlo, -⟩ := tlo_tile_of_laneStart hc hl
      rw [htile, hfs, hps] at hlo
      have hv0 : v = 0 := by omega
      rw [if_pos hl, if_pos hv0]
      have : tlo c.B (c.σ f) k = Λ.pos s := by rw [hps]; omega
      rw [this, ← hfs, Λ.atPos_site, if_pos hl, hws, hfs]
    · rw [if_neg hl]
      split_ifs with hv0
      · have : tlo c.B (c.σ f) k = Λ.pos s := by rw [hps]; omega
        rw [this, ← hfs, Λ.atPos_site, if_neg hl]
      · rfl
  · have h0 : ∀ o, dig (c.nfam (c.fillS S d y) ω f o) t = 0 := by
      intro o
      cases o <;> exact Λ.dig_num_ge _ _ (by omega)
    simp only [h0, Finset.sum_const_zero]
    unfold Layout.atPos
    rw [dif_neg ht]
    by_cases hv0 : v = 0
    · rw [if_pos hv0, dif_neg (by intro h; apply ht; simp only [t]; omega)]; rfl
    · rw [if_neg hv0]; rfl

variable (c)

/-- The digit at a site depends only on the data at that site. -/
lemma dig_nfam_congr {γ γ' : ∀ i, c.Γ i} (ω : (Σ _b : Fin u, Fin c.H) → Bool) (s : Fin Λ.n)
    (h : γ s = γ' s) (o : Option (Fin c.H)) :
    dig (c.nfam γ ω (Λ.frag s) o) (Λ.pos s) = dig (c.nfam γ' ω (Λ.frag s) o) (Λ.pos s) := by
  cases o <;> simp only [nfam, Λ.dig_num_site, baseOf, laneVec, h]

lemma dig_nfam_zero {γ : ∀ i, c.Γ i} (ω : (Σ _b : Fin u, Fin c.H) → Bool) (s : Fin Λ.n)
    (h : γ s = 0) (o : Option (Fin c.H)) : dig (c.nfam γ ω (Λ.frag s) o) (Λ.pos s) = 0 := by
  cases o
  · simp [nfam, Λ.dig_num_site, baseOf, h]
  · simp only [nfam, Λ.dig_num_site, laneVec, epAt, h]
    split_ifs <;> simp

lemma atPos_le_one (f : Fin Λ.F₀) (t : ℕ) (P : Fin Λ.n → ℕ) (hP : ∀ s, P s ≤ 1) :
    Λ.atPos f t P ≤ 1 := by
  unfold Layout.atPos; split_ifs
  · exact hP _
  · omega

variable {c}

/-- The structure of the local sums on a marked tile. -/
lemma local_fill (hc : c.Good) (S : Finset (Fin (Λ.F₀ * (Λ.n + 2)))) (d : ∀ i, c.Γ i)
    (y : Fin Λ.n → ZMod 2) (ω : (Σ _b : Fin u, Fin c.H) → Bool) (f : Fin Λ.F₀) (k : ℕ)
    (hk : k ∈ Λ.Mset S f) (hw : 0 < twid c.B (c.σ f) k) :
    ∑ o, c.nfam (c.fillS S d y) ω f o / 2 ^ tlo c.B (c.σ f) k % 2 ^ twid c.B (c.σ f) k <
        2 ^ twid c.B (c.σ f) k ∧
      ∀ v < twid c.B (c.σ f) k, dig (∑ o, c.nfam (c.fillS S d y) ω f o /
          2 ^ tlo c.B (c.σ f) k % 2 ^ twid c.B (c.σ f) k) v =
        Λ.atPos f (tlo c.B (c.σ f) k + v) (fun s => if c.retOrd s then (y s).val else 0) +
          dig (Λ.atPos f (tlo c.B (c.σ f) k)
            (fun s => if c.laneStart s then kvec ω (Λ.wd f) * (y s).val else 0)) v := by
  have hy1 : ∀ s, (y s).val ≤ 1 := fun s => Layout.val_le_one _
  refine local_sum_struct (c.nfam (c.fillS S d y) ω f) (tlo c.B (c.σ f) k)
    (twid c.B (c.σ f) k) c.g (Λ.atPos f (tlo c.B (c.σ f) k)
      (fun s => if c.laneStart s then kvec ω (Λ.wd f) * (y s).val else 0))
    (fun t => Λ.atPos f t (fun s => if c.retOrd s then (y s).val else 0))
    (fun v hv => sum_dig_tile hc S d y ω f k hk v hv)
    (fun v _ => atPos_le_one f _ _ fun s => by split_ifs <;> simp [hy1]) ?_ ?_
  · intro hK
    unfold Layout.atPos at hK
    by_cases ht : tlo c.B (c.σ f) k < Λ.len f
    · rw [dif_pos ht] at hK
      set s₀ := Λ.site f ⟨tlo c.B (c.σ f) k, ht⟩
      have hl : c.laneStart s₀ = true := by
        by_contra hl; apply hK; simp only [hl]; rfl
      have hfs₀ : Λ.frag s₀ = f := by simp [s₀]
      have hps₀ : Λ.pos s₀ = tlo c.B (c.σ f) k := by simp [s₀]
      obtain ⟨hlo, hk1⟩ := tlo_tile_of_laneStart hc hl
      have htile : c.tile s₀ = k := by
        unfold tile; rw [hfs₀, hps₀]
        exact tileOf_eq c.B_pos (c.σ_lt f) le_rfl (by rw [tlo_succ_eq (c.σ_lt f).le]; omega)
      rw [htile] at hk1
      refine ⟨by rw [twid_pos_eq k hk1]; unfold B; omega, fun v hv => ?_⟩
      unfold Layout.atPos
      split_ifs with ht'
      · set s' := Λ.site f ⟨tlo c.B (c.σ f) k + v, ht'⟩
        have hfs' : Λ.frag s' = f := by simp [s']
        have hps' : Λ.pos s' = tlo c.B (c.σ f) k + v := by simp [s']
        show (if c.retOrd s' = true then (y s').val else 0) = 0
        rw [if_neg]
        intro hro
        simp only [retOrd, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hro
        have hl' := hl
        simp only [laneStart, decide_eq_true_eq] at hl'
        have hw' : Λ.word s' = Λ.word s₀ := by simp [Layout.word, hfs', hfs₀]
        rcases Nat.lt_or_ge v c.g with hvg | hvg
        · apply hc.gap s' hro.1 (c.g - v) (by omega) (by omega)
          rw [hw', hps', show tlo c.B (c.σ f) k + v + (c.g - v) = Λ.pos s₀ + c.g by omega]
          exact hl'.1
        · apply hro.2
          rw [hw', hps', show tlo c.B (c.σ f) k + v = Λ.pos s₀ + c.g by omega]
          exact hl'.1
      · rfl
    · rw [dif_neg ht] at hK; exact absurd rfl hK
  · unfold Layout.atPos
    have : c.H < 2 ^ (c.g + 1) := by
      unfold H; rw [pow_succ]; have := Nat.one_le_two_pow (n := c.g); omega
    split_ifs with ht
    · show (if c.laneStart _ = true then kvec ω (Λ.wd f) * _ else 0) < _
      split_ifs
      · have h1 := kvec_le ω (Λ.wd f)
        have h2 := hy1 (Λ.site f ⟨tlo c.B (c.σ f) k, ht⟩)
        calc kvec ω (Λ.wd f) * _ ≤ c.H * 1 := Nat.mul_le_mul h1 h2
          _ < _ := by simpa using this
      · positivity
    · positivity

/-- The marked-tile hypotheses of the carry lemmas hold for switched data. -/
lemma tileHyp_fill (hc : c.Good) (S : Finset (Fin (Λ.F₀ * (Λ.n + 2)))) (d : ∀ i, c.Γ i)
    (hd : ∀ i, ∀ h : (c.unitOf i).val + 1 < Λ.F₀ * (Λ.n + 2), c.unitOf i ∉ S →
      (⟨(c.unitOf i).val + 1, h⟩ : Fin (Λ.F₀ * (Λ.n + 2))) ∈ S → d i = 0)
    (y : Fin Λ.n → ZMod 2) (ω : (Σ _b : Fin u, Fin c.H) → Bool) (f : Fin Λ.F₀) :
    TileHyp (B := c.B) (σ := c.σ f) univ (Λ.Mset S f) (c.nfam (c.fillS S d y) ω f) := by
  constructor
  · intro k hk
    rcases Nat.eq_zero_or_pos (twid c.B (c.σ f) k) with hw | hw
    · rw [hw]; simp [Nat.mod_one]
    · exact (local_fill hc S d y ω f k hk hw).1
  · intro k hk hk1 hkm o _
    rw [local_eq_sum]
    refine Finset.sum_eq_zero fun v _ => ?_
    set t := tlo c.B (c.σ f) (k - 1) + v
    by_cases ht : t < Λ.len f
    · set s := Λ.site f ⟨t, ht⟩
      have hfs : Λ.frag s = f := by simp [s]
      have hps : Λ.pos s = t := by simp [s]
      have htile : c.tile s = k - 1 := by
        unfold tile; rw [hfs, hps]
        apply tileOf_eq c.B_pos (c.σ_lt f) (by omega)
        rw [tlo_succ_eq (c.σ_lt f).le]; omega
      have hsS : c.unitOf s ∉ S := by rw [c.unit_mem_iff, htile, hfs]; exact hkm
      obtain ⟨τ, hτS, hτ⟩ := (Finset.mem_filter.1 hk).2
      have hτ' : τ.val = (c.unitOf s).val + 1 := by
        rw [hτ]; simp only [unitOf, hfs, htile]; omega
      have hds : d s = 0 := by
        refine hd s (by rw [← hτ']; exact τ.isLt) hsS ?_
        rwa [show (⟨(c.unitOf s).val + 1, by rw [← hτ']; exact τ.isLt⟩ :
          Fin (Λ.F₀ * (Λ.n + 2))) = τ from Fin.ext hτ'.symm]
      have hfill : c.fillS S d y s = 0 := by simp only [fillS, if_neg hsS, hds]
      have := c.dig_nfam_zero ω s hfill o
      rw [hfs, hps] at this
      rw [this, zero_mul]
    · have h0 : ∀ o', dig (c.nfam (c.fillS S d y) ω f o') t = 0 := by
        intro o'; cases o' <;> exact Λ.dig_num_ge _ _ (by omega)
      rw [h0, zero_mul]

variable (c)

/-- The part of a vertex that is linear in the switches `y`; it depends on the vertex only
through the counts `κ` of second endpoints per word. -/
def Lin (S : Finset (Fin (Λ.F₀ * (Λ.n + 2)))) (κ : Fin u → ℕ) :
    (Fin Λ.n → ZMod 2) →+ (Fin Λ.n → ZMod 2) where
  toFun y i := if c.unitOf i ∈ S then (if c.retOrd i then y i else 0) +
      (if c.laneStart (c.tss i) then y (c.tss i) *
        ((dig (κ (Λ.word i)) (Λ.pos i - Λ.pos (c.tss i)) : ℕ) : ZMod 2) else 0) else 0
  map_zero' := by funext i; simp
  map_add' y y' := by funext i; simp only [Pi.add_apply]; split_ifs <;> ring

variable {c}

/-- **Vertices are affine in the switches** (P1.tex ll. 2622–2624): with switch data on the
marked units `S`, data `d` elsewhere and reset data below every marked run,
`vb (fill y) ω = vb (fill 0) ω + Lin_{k(ω)} y`. Rigor: proved in Lean (standard axioms). -/
theorem vb_fill (hc : c.Good) (S : Finset (Fin (Λ.F₀ * (Λ.n + 2)))) (d : ∀ i, c.Γ i)
    (hd : ∀ i, ∀ h : (c.unitOf i).val + 1 < Λ.F₀ * (Λ.n + 2), c.unitOf i ∉ S →
      (⟨(c.unitOf i).val + 1, h⟩ : Fin (Λ.F₀ * (Λ.n + 2))) ∈ S → d i = 0)
    (y : Fin Λ.n → ZMod 2) (ω : (Σ _b : Fin u, Fin c.H) → Bool) (i : Fin Λ.n) :
    c.vb (c.fillS S d y) ω i = c.vb (c.fillS S d 0) ω i + c.Lin S (kvec ω) y i := by
  rw [c.vb_eq, c.vb_eq]
  have hB := c.B_pos
  have hσ := c.σ_lt (Λ.frag i)
  have hcard : (univ : Finset (Option (Fin c.H))).card ≤ 2 ^ c.B := by
    rw [Finset.card_univ, Fintype.card_option, Fintype.card_fin]; exact H_lt_pow hc
  by_cases hS : c.unitOf i ∈ S
  · have hk : tileOf c.B (c.σ (Λ.frag i)) (Λ.pos i) ∈ Λ.Mset S (Λ.frag i) :=
      (c.unit_mem_iff S i).1 hS
    have key : ∀ y' : Fin Λ.n → ZMod 2,
        (dig (∑ o, c.nfam (c.fillS S d y') ω (Λ.frag i) o) (Λ.pos i) : ZMod 2) =
          (if c.retOrd i then y' i else 0) + (if c.laneStart (c.tss i) then y' (c.tss i) *
            ((dig (kvec ω (Λ.word i)) (Λ.pos i - Λ.pos (c.tss i)) : ℕ) : ZMod 2) else 0) := by
      intro y'
      rw [dig_marked univ hB hσ hcard (tileHyp_fill hc S d hd y' ω _) hk]
      have h1 := c.tlo_tile_le i
      have h2 := c.lt_tlo_tile_succ i
      rw [tlo_succ_eq hσ.le] at h2
      unfold tile at h1 h2
      have hw : 0 < twid c.B (c.σ (Λ.frag i)) (tileOf c.B (c.σ (Λ.frag i)) (Λ.pos i)) := by
        omega
      rw [(local_fill hc S d y' ω _ _ hk hw).2 _ (by omega),
        show tlo c.B (c.σ (Λ.frag i)) (tileOf c.B (c.σ (Λ.frag i)) (Λ.pos i)) +
          (Λ.pos i - tlo c.B (c.σ (Λ.frag i)) (tileOf c.B (c.σ (Λ.frag i)) (Λ.pos i))) =
            Λ.pos i by omega, Λ.atPos_site]
      have hK : Λ.atPos (Λ.frag i) (tlo c.B (c.σ (Λ.frag i)) (tileOf c.B (c.σ (Λ.frag i))
          (Λ.pos i))) (fun s => if c.laneStart s then kvec ω (Λ.wd (Λ.frag i)) * (y' s).val
            else 0) = if c.laneStart (c.tss i) then kvec ω (Λ.word i) * (y' (c.tss i)).val
              else 0 := by
        unfold Layout.atPos
        rw [dif_pos (h1.trans_lt (Λ.pos_lt i))]
        rfl
      rw [hK, pos_tss]
      unfold tile
      rw [Nat.cast_add]
      congr 1
      · split_ifs <;> simp
      · split_ifs
        · rw [dig_mul_bit _ _ _ (Layout.val_le_one _), Nat.cast_mul, ZMod.natCast_zmod_val,
            mul_comm]
        · simp [dig]
    rw [key y, key 0]
    simp only [Lin, AddMonoidHom.coe_mk, ZeroHom.coe_mk, if_pos hS, Pi.zero_apply, ite_self,
      zero_mul, add_zero, zero_add]
  · have hk : tileOf c.B (c.σ (Λ.frag i)) (Λ.pos i) ∉ Λ.Mset S (Λ.frag i) := by
      intro h; exact hS ((c.unit_mem_iff S i).2 h)
    have hagree : ∀ o ∈ (univ : Finset (Option (Fin c.H))), ∀ t,
        tileOf c.B (c.σ (Λ.frag i)) t ∉ Λ.Mset S (Λ.frag i) →
          dig (c.nfam (c.fillS S d y) ω (Λ.frag i) o) t =
            dig (c.nfam (c.fillS S d 0) ω (Λ.frag i) o) t := by
      intro o _ t ht
      by_cases htl : t < Λ.len (Λ.frag i)
      · set s := Λ.site (Λ.frag i) ⟨t, htl⟩
        have hfs : Λ.frag s = Λ.frag i := by simp [s]
        have hps : Λ.pos s = t := by simp [s]
        have hsS : c.unitOf s ∉ S := by
          rw [c.unit_mem_iff]; unfold tile; rw [hfs, hps]; exact ht
        have h : c.fillS S d y s = c.fillS S d 0 s := by simp only [fillS, if_neg hsS]
        have := c.dig_nfam_congr ω s h o
        rw [hfs, hps] at this
        exact this
      · have h0 : ∀ (γ : ∀ i, c.Γ i) (o : Option (Fin c.H)),
            dig (c.nfam γ ω (Λ.frag i) o) t = 0 := by
          intro γ o; cases o <;> exact Λ.dig_num_ge _ _ (by omega)
        rw [h0, h0]
    rw [dig_unmarked univ hB hσ hcard (tileHyp_fill hc S d hd y ω _) (tileHyp_fill hc S d hd 0 ω _)
      hagree hk]
    simp [Lin, hS]

end ECChoice

end DigitSums.H1.TypeI
