import Mathlib
import DigitSums.H1.TypeIECVertex
import DigitSums.H1.TypeIRestriction

/-!
# The conditional average of the switched cube (proof of `lem:EC`)

Final text `/tmp/final/P1.tex`, ll. 2624–2626 (proof of `lem:EC`): "Condition on all coins and
unmarked data. Every vertex is affine in the remaining switches over `F₂`; modulo degree below
`j` translations drop out and twice any degree-`≤ j` phase vanishes. For each word, intermediate
counts `0 < k < H` have even multiplicity `binom(H, k)`, while `k = 0` and `k = H` respectively
zero and retain the special bits with matching ordinary bits. Hence modulo lower degree the
alternating phase is `R_S`, where `R` is `Q` restricted to retained sites and differenced between
keeping and zeroing the special class in every word, and `S` retains marked tiles. … The
conditional average is at most `exp(-L_j(R_S))`."

Here `R(z) = ∏_{E ⊆ words} C^{|E|} q(ζ_E z)` with `ζ_E` keeping the retained sites except the
special sites of the words outside `E` (`Rfun`), and `cond_bound` is the displayed conditional
estimate in the form required by `chain_coupling_sites`.

Rigor: everything here is proved in Lean (standard axioms).
-/

open Finset
open scoped BigOperators ComplexConjugate

noncomputable section

set_option linter.unusedSectionVars false

namespace DigitSums.H1.TypeI

namespace ECChoice

variable {u : ℕ} {Λ : Layout u} (c : ECChoice Λ)

/-- `ζ_E`: keep the retained sites, except the special sites of words outside `E`. -/
def zeta (E : Finset (Fin u)) : (Fin Λ.n → ZMod 2) →+ (Fin Λ.n → ZMod 2) where
  toFun z i := if c.ret i = true ∧ (c.special i = true → Λ.word i ∈ E) then z i else 0
  map_zero' := by funext i; simp
  map_add' z z' := by funext i; simp only [Pi.add_apply]; split_ifs <;> simp

/-- `R = ∏_{E} C^{|E|} q ∘ ζ_E`: `q` restricted to the retained sites and differenced between
keeping and zeroing the special class in every word. -/
def Rfun (q : (Fin Λ.n → ZMod 2) → ℂ) : (Fin Λ.n → ZMod 2) → ℂ :=
  fun z => ∏ E : Finset (Fin u), cjPow E.card (q (c.zeta E z))

/-- Moving the lane-start switch onto the special site. -/
def Tmap : (Fin Λ.n → ZMod 2) →+ (Fin Λ.n → ZMod 2) where
  toFun y i := if c.special i = true then y (c.tss i) else y i
  map_zero' := by funext i; simp
  map_add' y y' := by funext i; simp only [Pi.add_apply]; split_ifs <;> simp

/-- Moving the special bit back to the lane start. -/
def Tback : (Fin Λ.n → ZMod 2) →+ (Fin Λ.n → ZMod 2) where
  toFun z i := if c.laneStart i = true then z (c.spOf i) else z i
  map_zero' := by funext i; simp
  map_add' z z' := by funext i; simp only [Pi.add_apply]; split_ifs <;> simp

lemma degLT_Rfun {k : ℕ} {q : (Fin Λ.n → ZMod 2) → ℂ} (hq : DegLT k q) : DegLT k (c.Rfun q) := by
  refine degLT_prod univ _ fun E _ => ?_
  have := (hq.comp_affine (c.zeta E) 0).cjPow E.card
  simpa using this

lemma norm_Rfun {q : (Fin Λ.n → ZMod 2) → ℂ} (hq : ∀ x, ‖q x‖ = 1) (z : Fin Λ.n → ZMod 2) :
    ‖c.Rfun q z‖ = 1 := by
  unfold Rfun
  rw [norm_prod]
  exact Finset.prod_eq_one fun E _ => by rw [norm_cjPow, hq]

variable {c}

/-- The count vector `H·1_E` gives `ζ_E ∘ restr_S ∘ T`. -/
lemma Lin_binVec (hc : c.Good) (S : Finset (Fin (Λ.F₀ * (Λ.n + 2)))) (E : Finset (Fin u))
    (y : Fin Λ.n → ZMod 2) :
    c.Lin S (binVec c.H E) y = c.zeta E (restr c.unitOf S (c.Tmap y)) := by
  funext i
  simp only [Lin, zeta, Tmap, restr, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  by_cases hS : c.unitOf i ∈ S
  · simp only [if_pos hS]
    have hdig : ∀ o, dig (binVec c.H E (Λ.word i)) o =
        if Λ.word i ∈ E ∧ o = c.g then 1 else 0 := by
      intro o
      unfold binVec
      by_cases hE : Λ.word i ∈ E
      · rw [if_pos hE, H, dig_two_pow]; simp [hE]
      · rw [if_neg hE]; simp [hE, dig]
    by_cases hsp : c.special i = true
    · obtain ⟨hl, hp⟩ := special_lane hc hsp
      have hret := ret_of_special hsp
      have hro : c.retOrd i = false := by rw [retOrd_eq, hret, hsp]; rfl
      rw [if_pos hl, hdig, hp, Nat.add_sub_cancel_left]
      simp only [hro, hsp, hret, true_implies, true_and, if_true]
      by_cases hE : Λ.word i ∈ E <;> simp [hE]
    · have hsp' : c.special i = false := by simpa using hsp
      have hro : c.retOrd i = c.ret i := by rw [retOrd_eq, hsp']; simp
      have h2 : (if c.laneStart (c.tss i) = true then y (c.tss i) *
          ((dig (binVec c.H E (Λ.word i)) (Λ.pos i - Λ.pos (c.tss i)) : ℕ) : ZMod 2) else 0) =
          0 := by
        split_ifs with hl
        · rw [hdig, if_neg, Nat.cast_zero, mul_zero]
          rintro ⟨-, ho⟩
          apply hsp
          refine special_of_lane hc hl ?_
          have := c.tlo_tile_le i
          rw [pos_tss]
          rw [pos_tss] at ho
          omega
        · rfl
      rw [h2, add_zero, hro]
      simp only [hsp', Bool.false_eq_true, false_implies, and_true, if_false]
  · simp [hS]

/-- `R_S ∘ T ∘ T' = R_S`. -/
lemma Rfun_Tmap_Tback (hc : c.Good) (q : (Fin Λ.n → ZMod 2) → ℂ)
    (S : Finset (Fin (Λ.F₀ * (Λ.n + 2)))) (z : Fin Λ.n → ZMod 2) :
    c.Rfun q (restr c.unitOf S (c.Tmap (c.Tback z))) = c.Rfun q (restr c.unitOf S z) := by
  unfold Rfun
  refine Finset.prod_congr rfl fun E _ => ?_
  congr 2
  funext i
  simp only [zeta, Tmap, Tback, restr, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  by_cases h : c.ret i = true ∧ (c.special i = true → Λ.word i ∈ E)
  · rw [if_pos h, if_pos h]
    by_cases hS : c.unitOf i ∈ S
    · rw [if_pos hS, if_pos hS]
      by_cases hsp : c.special i = true
      · obtain ⟨hl, -⟩ := special_lane hc hsp
        rw [if_pos hsp, if_pos hl, spOf_tss hc hsp]
      · rw [if_neg hsp, if_neg (by rw [laneStart_of_ret hc h.1]; simp)]
    · rw [if_neg hS, if_neg hS]
  · rw [if_neg h, if_neg h]

/-! ## The switch and reset laws -/

variable (c)

/-- The switch law at a site: the pushforward of a fair bit by `fillSite`. -/
def swS (i : Fin Λ.n) (γ : c.Γ i) : ℝ := ∑ y : ZMod 2, (1 / 2 : ℝ) * if c.fillSite i y = γ then 1 else 0

/-- The reset law: all data zero. -/
def rsS (i : Fin Λ.n) (γ : c.Γ i) : ℝ := if γ = 0 then 1 else 0

lemma swS_nonneg (i : Fin Λ.n) (γ : c.Γ i) : 0 ≤ c.swS i γ := by
  unfold swS; positivity

lemma swS_sum (i : Fin Λ.n) : ∑ γ, c.swS i γ = 1 := by
  unfold swS
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, Finset.sum_ite_eq, Finset.mem_univ, if_true, mul_one,
    Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  norm_num

lemma swS_le_one (i : Fin Λ.n) (γ : c.Γ i) : c.swS i γ ≤ 1 := by
  calc c.swS i γ ≤ ∑ γ, c.swS i γ :=
        Finset.single_le_sum (fun γ _ => c.swS_nonneg i γ) (Finset.mem_univ γ)
    _ = 1 := c.swS_sum i

lemma rsS_nonneg (i : Fin Λ.n) (γ : c.Γ i) : 0 ≤ c.rsS i γ := by unfold rsS; split_ifs <;> norm_num

lemma rsS_sum (i : Fin Λ.n) : ∑ γ, c.rsS i γ = 1 := by
  unfold rsS; simp

lemma rsS_le_one (i : Fin Λ.n) (γ : c.Γ i) : c.rsS i γ ≤ 1 := by unfold rsS; split_ifs <;> norm_num

/-- The phase of the switched cube as a function of the site data. -/
def Gfun (q : (Fin Λ.n → ZMod 2) → ℂ) (γ : ∀ i, c.Γ i) : ℂ :=
  ∏ ω : (Σ _b : Fin u, Fin c.H) → Bool, cjPow (bwt ω) (q (c.vb γ ω))

/-- Averaging against the switch law on `S` and the point mass `d` elsewhere is averaging over
the switches. -/
lemma sum_switch (S : Finset (Fin (Λ.F₀ * (Λ.n + 2)))) (d : ∀ i, c.Γ i)
    (G : (∀ i, c.Γ i) → ℂ) :
    ∑ e : ∀ i, c.Γ i, ((∏ i, (if c.unitOf i ∈ S then c.swS i (e i) else
        if e i = d i then 1 else 0) : ℝ) : ℂ) * G e =
      ∑ y : Fin Λ.n → ZMod 2, (1 / 2 : ℂ) ^ Λ.n * G (c.fillS S d y) := by
  classical
  have hw : ∀ e : ∀ i, c.Γ i, ((∏ i, (if c.unitOf i ∈ S then c.swS i (e i) else
      if e i = d i then 1 else 0) : ℝ) : ℂ) =
      ∑ y : Fin Λ.n → ZMod 2, (1 / 2 : ℂ) ^ Λ.n * if c.fillS S d y = e then 1 else 0 := by
    intro e
    have h1 : ∀ i, ((if c.unitOf i ∈ S then c.swS i (e i) else
        if e i = d i then 1 else 0 : ℝ) : ℂ) =
        ∑ y : ZMod 2, (1 / 2 : ℂ) * if c.fillS S d (fun _ => y) i = e i then 1 else 0 := by
      intro i
      by_cases hS : c.unitOf i ∈ S
      · simp only [if_pos hS, swS, fillS]
        push_cast
        refine Finset.sum_congr rfl fun x _ => ?_
        split_ifs <;> simp
      · simp only [if_neg hS, fillS]
        rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
        split_ifs with h1 h2 h2
        · norm_num
        · exact absurd h1.symm h2
        · exact absurd h2.symm h1
        · simp
    rw [Complex.ofReal_prod]
    simp_rw [h1]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    by_cases hy : c.fillS S d y = e
    · rw [if_pos hy]
      refine Finset.prod_eq_one fun i _ => ?_
      rw [if_pos]
      rw [← hy]; simp only [fillS]
    · rw [if_neg hy]
      obtain ⟨i, hi⟩ : ∃ i, c.fillS S d y i ≠ e i := by
        by_contra h; push Not at h; exact hy (funext h)
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      rw [if_neg]
      simpa [fillS] using hi
  simp_rw [hw, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp_rw [mul_assoc, ite_mul, one_mul, zero_mul]
  rw [← Finset.mul_sum, Finset.sum_ite_eq]
  simp

variable {c}

lemma two_nsmul_bits (h : Fin Λ.n → ZMod 2) : h + h = 0 := by
  funext i
  simp only [Pi.add_apply, Pi.zero_apply]
  generalize h i = a
  fin_cases a <;> rfl

/-- **Conditional estimate** (P1.tex ll. 2624–2626): given the marked units `S` and the unmarked
data `d` (reset below every marked run), the average of the cube phase over the switches is at
most `exp(-L_j(R_S))`. Rigor: proved in Lean (standard axioms). -/
theorem cond_bound (hc : c.Good) {j : ℕ} (hj : 2 ≤ j) {q : (Fin Λ.n → ZMod 2) → ℂ}
    (hq : DegLT (j + 1) q) (S : Finset (Fin (Λ.F₀ * (Λ.n + 2)))) (d : ∀ i, c.Γ i)
    (hd : ∀ i, ∀ h : (c.unitOf i).val + 1 < Λ.F₀ * (Λ.n + 2), c.unitOf i ∉ S →
      (⟨(c.unitOf i).val + 1, h⟩ : Fin (Λ.F₀ * (Λ.n + 2))) ∈ S → c.rsS i (d i) ≠ 0) :
    ‖∑ e : ∀ i, c.Γ i, ((∏ i, (if c.unitOf i ∈ S then c.swS i (e i) else
        if e i = d i then 1 else 0) : ℝ) : ℂ) * c.Gfun q e‖ ≤
      Real.exp (- Lj j (restrict c.unitOf (c.Rfun q) S)) := by
  classical
  have hd' : ∀ i, ∀ h : (c.unitOf i).val + 1 < Λ.F₀ * (Λ.n + 2), c.unitOf i ∉ S →
      (⟨(c.unitOf i).val + 1, h⟩ : Fin (Λ.F₀ * (Λ.n + 2))) ∈ S → d i = 0 := by
    intro i h h1 h2
    have := hd i h h1 h2
    unfold rsS at this
    by_contra h'
    exact this (if_neg h')
  rw [c.sum_switch S d]
  set κ : ((Σ _b : Fin u, Fin c.H) → Bool) → Fin Λ.n → ZMod 2 :=
    fun ω => c.vb (c.fillS S d 0) ω
  have hvb : ∀ y ω, c.vb (c.fillS S d y) ω = c.Lin S (kvec ω) y + κ ω := by
    intro y ω; funext i
    rw [vb_fill hc S d hd' y ω i, Pi.add_apply, add_comm]
  obtain ⟨Λc, hΛc, hcube⟩ := cube_group (u := u) (H := c.H) (Y := Fin Λ.n → ZMod 2) hc.hg rfl
    (j := j) (fun κ' y => q (c.Lin S κ' y)) (fun _ _ => hq.1 _) (fun κ' => by
      have := (DegLT.sq_of_two two_nsmul_bits (by omega) hq).comp_affine (c.Lin S κ') 0
      simpa using this)
  have hcube' : ∀ y, ∏ ω : (Σ _b : Fin u, Fin c.H) → Bool,
      cjPow (bwt ω) (q (c.Lin S (kvec ω) y)) =
        (∏ E : Finset (Fin u), cjPow E.card (q (c.Lin S (binVec c.H E) y))) * Λc y := hcube
  set Λ₁ : (Fin Λ.n → ZMod 2) → ℂ := fun y => ∏ ω : (Σ _b : Fin u, Fin c.H) → Bool,
    cjPow (bwt ω) (TypeI.mder (κ ω) q (c.Lin S (kvec ω) y))
  have hΛ₁ : DegLT j Λ₁ := by
    refine degLT_prod univ _ fun ω _ => ?_
    have := ((hq.mder (κ ω)).comp_affine (c.Lin S (kvec ω)) 0).cjPow (bwt ω)
    simpa using this
  set p : (Fin Λ.n → ZMod 2) → ℂ := fun y => restrict c.unitOf (c.Rfun q) S (c.Tmap y)
  have hG : ∀ y, c.Gfun q (c.fillS S d y) = p y * (Λc y * Λ₁ y) := by
    intro y
    unfold Gfun
    have : ∀ ω, cjPow (bwt ω) (q (c.vb (c.fillS S d y) ω)) =
        cjPow (bwt ω) (q (c.Lin S (kvec ω) y)) *
          cjPow (bwt ω) (TypeI.mder (κ ω) q (c.Lin S (kvec ω) y)) := by
      intro ω; rw [hvb y ω, mul_mder_eq hq.1, cjPow_mul]
    rw [Finset.prod_congr rfl fun ω _ => this ω, Finset.prod_mul_distrib, hcube' y]
    simp only [p, restrict, Rfun, Lin_binVec hc, Λ₁]
    ring
  have hp : DegLT (j + 1) p := by
    have := (degLT_restrict c.unitOf (c.degLT_Rfun hq) S).comp_affine c.Tmap 0
    simpa using this
  have hb : DegLT j (fun y => conj ((Λc * Λ₁) y)) := (hΛc.mul hΛ₁).conj
  have hip : ∑ y : Fin Λ.n → ZMod 2, (1 / 2 : ℂ) ^ Λ.n * c.Gfun q (c.fillS S d y) =
      ip p (fun y => conj ((Λc * Λ₁) y)) := by
    unfold ip
    simp_rw [hG, Complex.conj_conj, Pi.mul_apply]
    rw [← Finset.mul_sum]
    congr 1
    simp [Fintype.card_fun, ZMod.card]
  have hR : restrict c.unitOf (c.Rfun q) S = fun z => p (c.Tback z + 0) := by
    funext z
    simp only [p, restrict, add_zero, Rfun_Tmap_Tback hc]
  calc _ = ‖ip p (fun y => conj ((Λc * Λ₁) y))‖ := by rw [hip]
    _ ≤ corr j p := le_corr p hb
    _ = Real.exp (- Lj j p) := by
        unfold Lj; rw [neg_neg, Real.exp_log (corr_pos_of_unimod hj hp.1)]
    _ ≤ _ := by
        refine Real.exp_le_exp.2 (neg_le_neg ?_)
        rw [hR]
        exact Lj_comp_affine hj hp c.Tback 0

end ECChoice

end DigitSums.H1.TypeI
