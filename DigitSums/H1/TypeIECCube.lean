import Mathlib
import DigitSums.H1.TypeIECCond
import DigitSums.H1.TypeIECChain
import DigitSums.H1.TypeIBoxNorm

/-!
# The endpoint cube of `lem:EC` and its coupling estimate

Final text `/tmp/final/P1.tex`, ll. 2618–2626 (proof of `lem:EC`): "In every direction of its
word use independent endpoints having independent fair bits at the starts of all lanes and zero
elsewhere … Put `η = 2^{-1-B-2H}`. The sum of these two laws times `η` is dominated pointwise by
the input law. … Lemma `lem:restriction` with units of size `≤ B` and retention probability
`p = η²` gives mean at most `2 exp(-c_* L_j(R))`."

`psi d` maps `y ∈ X` to the element whose bits are those of `y` at the lane starts of word `d.1`
(and zero elsewhere); its pushforward of the uniform law is the endpoint law. `cube_bound`:
`‖𝔼_{a,x} ∏_ω C^{|ω|} e(Q)(x + ∑_d psi_d(a_d^{ω_d}))‖ ≤ 2 exp(-c L_j(R))` with
`c = restrConst j B η²`.

Rigor: everything here is proved in Lean (standard axioms).
-/

open Finset
open scoped BigOperators ComplexConjugate

noncomputable section

set_option linter.unusedSectionVars false

namespace DigitSums.H1.TypeI

namespace ECChoice

variable {u : ℕ} {Λ : Layout u} (c : ECChoice Λ)

/-- Keep the bits at the lane starts of word `b`. -/
def laneMask (b : Fin u) (β : Fin Λ.n → ZMod 2) : Fin Λ.n → ZMod 2 :=
  fun i => if c.laneStart i = true ∧ Λ.word i = b then β i else 0

/-- The endpoint map of direction `d`: the lane-start bits of word `d.1`. -/
def psi (d : Σ _b : Fin u, Fin c.H) (y : Λ.X) : Λ.X := Λ.xOf (c.laneMask d.1 (Λ.bitsOf y))

lemma psi_mem (d : Σ _b : Fin u, Fin c.H) (y : Λ.X) :
    ∃ h, c.psi d y = Λ.wordProj d.1 h := by
  refine ⟨c.psi d y, ?_⟩
  funext f
  simp only [Layout.wordProj, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  split_ifs with hf
  · rfl
  · simp only [psi, Layout.xOf]
    have : Λ.num (c.laneMask d.1 (Λ.bitsOf y)) f = 0 := by
      unfold Layout.num
      refine Finset.sum_eq_zero fun t _ => ?_
      simp only [laneMask, Λ.word_site]
      rw [if_neg (by rintro ⟨-, h⟩; exact hf h)]
      simp
    rw [this, Nat.cast_zero]

lemma hc_le (i : Fin Λ.n) : c.hc i ≤ c.H := by unfold hc; split_ifs <;> omega

/-- The site data read off the base point and the endpoints. -/
def dataOf : ((Fin Λ.n → ZMod 2) × ((Σ _b : Fin u, Fin c.H) →
    (Fin Λ.n → ZMod 2) × (Fin Λ.n → ZMod 2))) →+ (∀ i, c.Γ i) where
  toFun p i := (p.1 i, fun ℓ => ((p.2 ⟨Λ.word i, Fin.castLE (c.hc_le i) ℓ⟩).1 i,
    (p.2 ⟨Λ.word i, Fin.castLE (c.hc_le i) ℓ⟩).2 i))
  map_zero' := by funext i; rfl
  map_add' p p' := by funext i; rfl

lemma dataOf_surj : Function.Surjective c.dataOf := by
  intro γ
  refine ⟨(fun i => (γ i).1, fun d => (fun i => if h : (d.2 : ℕ) < c.hc i ∧ Λ.word i = d.1 then
    ((γ i).2 ⟨d.2, h.1⟩).1 else 0, fun i => if h : (d.2 : ℕ) < c.hc i ∧ Λ.word i = d.1 then
    ((γ i).2 ⟨d.2, h.1⟩).2 else 0)), ?_⟩
  funext i
  simp only [dataOf, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  refine Prod.ext rfl (funext fun ℓ => ?_)
  simp only [Fin.coe_castLE, ℓ.isLt, true_and, dif_pos]

lemma laneVec_dataOf (p : (Fin Λ.n → ZMod 2) × ((Σ _b : Fin u, Fin c.H) →
    (Fin Λ.n → ZMod 2) × (Fin Λ.n → ZMod 2))) (d : Σ _b : Fin u, Fin c.H) (side : Bool) :
    c.laneVec (c.dataOf p) d side = c.laneMask d.1 (if side then (p.2 d).2 else (p.2 d).1) := by
  funext i
  simp only [laneVec, laneMask]
  by_cases h : c.laneStart i = true ∧ Λ.word i = d.1
  · rw [if_pos h, if_pos h]
    obtain ⟨b, ℓ⟩ := d
    obtain ⟨hl, hw⟩ := h
    simp only at hw
    subst hw
    have hlt : (ℓ : ℕ) < c.hc i := by simp only [hc, hl, if_true]; exact ℓ.isLt
    simp only [epAt, dif_pos hlt, dataOf, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    have : (⟨Λ.word i, Fin.castLE (c.hc_le i) ⟨ℓ, hlt⟩⟩ : Σ _b : Fin u, Fin c.H) = ⟨Λ.word i, ℓ⟩ :=
      rfl
    rw [this]
    cases side <;> rfl
  · rw [if_neg h, if_neg h]

/-- **Pushforward to the site data.** -/
lemma cubeAvgS_eq_sites (q : (Fin Λ.n → ZMod 2) → ℂ) :
    cubeAvgS (univ : Finset (Σ _b : Fin u, Fin c.H)) c.psi (fun x => q (Λ.bitsOf x)) =
      ∑ γ : ∀ i, c.Γ i, ((∏ i, (1 / (Fintype.card (c.Γ i) : ℝ)) : ℝ) : ℂ) * c.Gfun q γ := by
  classical
  have hset : cubeSet (univ : Finset (Σ _b : Fin u, Fin c.H)) = univ := by
    unfold cubeSet; simp
  set P := (Fin Λ.n → ZMod 2) × ((Σ _b : Fin u, Fin c.H) →
    (Fin Λ.n → ZMod 2) × (Fin Λ.n → ZMod 2))
  let E : P ≃ ((Σ _b : Fin u, Fin c.H) → Λ.X × Λ.X) × Λ.X :=
    (Equiv.prodCongr Λ.bitsEquiv.symm (Equiv.piCongrRight fun _ =>
      Equiv.prodCongr Λ.bitsEquiv.symm Λ.bitsEquiv.symm)).trans (Equiv.prodComm _ _)
  have h1 : cubeAvgS (univ : Finset (Σ _b : Fin u, Fin c.H)) c.psi (fun x => q (Λ.bitsOf x)) =
      𝔼 p : P, c.Gfun q (c.dataOf p) := by
    unfold cubeAvgS
    rw [← Finset.expect_product' univ univ (fun a x => cubeProdS univ c.psi
      (fun x => q (Λ.bitsOf x)) a x), Finset.univ_product_univ]
    symm
    refine Fintype.expect_equiv E _ _ fun p => ?_
    obtain ⟨β, α⟩ := p
    have hE1 : (E (β, α)).1 = fun d => (Λ.xOf (α d).1, Λ.xOf (α d).2) := rfl
    have hE2 : (E (β, α)).2 = Λ.xOf β := rfl
    rw [hE1, hE2]
    unfold cubeProdS Gfun vb
    rw [hset]
    refine Finset.prod_congr rfl fun ω _ => ?_
    have key : Λ.xOf (c.baseOf (c.dataOf (β, α))) +
        ∑ d, Λ.xOf (c.laneVec (c.dataOf (β, α)) d (ω d)) =
        Λ.xOf β + ∑ d ∈ univ, c.psi d (esel ((fun d => (Λ.xOf (α d).1, Λ.xOf (α d).2)) d)
          (ω d)) := by
      congr 1
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [laneVec_dataOf]
      simp only [psi, esel]
      cases ω d <;> simp [Λ.bitsOf_xOf]
    rw [key]
  rw [h1, expect_comp_surj c.dataOf c.dataOf_surj, Finset.expect_eq_sum_div_card,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [Finset.card_univ, Fintype.card_pi]
  push_cast
  rw [Finset.prod_div_distrib, Finset.prod_const_one]
  ring

/-- `η = 2^{-1-B-2H}`. -/
def eta : ℝ := 1 / (2 * 2 ^ c.B * 4 ^ c.H)

lemma eta_pos : 0 < c.eta := by unfold eta; positivity

lemma eta_lt_one : c.eta < 1 := by
  unfold eta
  rw [div_lt_one (by positivity)]
  have : (1 : ℝ) ≤ 2 ^ c.B * 4 ^ c.H := one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num))
  nlinarith

lemma card_Γ (i : Fin Λ.n) : Fintype.card (c.Γ i) = 2 * 4 ^ c.hc i := by
  simp [Fintype.card_prod, Fintype.card_fun, ZMod.card]

variable {c}

/-- **Domination**: `η (switch + reset) ≤ input` on every unit. -/
lemma dom (hc : c.Good) (τ : Fin (Λ.F₀ * (Λ.n + 2)))
    (ω : TileData (Γ := c.Γ) c.unitOf τ) :
    c.eta * ((∏ i, c.swS i.1 (ω i)) + ∏ i, c.rsS i.1 (ω i)) ≤
      ∏ i : {i // c.unitOf i = τ}, (1 / (Fintype.card (c.Γ i.1) : ℝ)) := by
  classical
  have h1 : (∏ i, c.swS i.1 (ω i)) + ∏ i, c.rsS i.1 (ω i) ≤ 2 := by
    have a := Finset.prod_le_one₀ (s := univ) (fun i _ => c.swS_nonneg i.1 (ω i))
      (fun i _ => c.swS_le_one i.1 (ω i))
    have b := Finset.prod_le_one₀ (s := univ) (fun i _ => c.rsS_nonneg i.1 (ω i))
      (fun i _ => c.rsS_le_one i.1 (ω i))
    linarith
  set N : ℕ := ∏ i : {i // c.unitOf i = τ}, 2 * 4 ^ c.hc i.1
  have hN : N ≤ 2 ^ c.B * 4 ^ c.H := by
    show ∏ i : {i // c.unitOf i = τ}, 2 * 4 ^ c.hc i.1 ≤ _
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_pow_eq_pow_sum]
    apply Nat.mul_le_mul
    · apply Nat.pow_le_pow_right (by norm_num)
      rw [Finset.card_univ, Fintype.card_subtype]
      exact card_unit_le c τ
    · apply Nat.pow_le_pow_right (by norm_num)
      have : ∑ i : {i // c.unitOf i = τ}, c.hc i.1 =
          ∑ i ∈ univ.filter (fun i => c.unitOf i = τ), c.hc i :=
        (Finset.sum_subtype _ (fun i => by simp) c.hc).symm
      rw [this]
      unfold ECChoice.hc
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul,
        Finset.filter_filter]
      have := card_unit_laneStart_le hc τ
      calc _ ≤ 1 * c.H := Nat.mul_le_mul_right _ this
        _ = c.H := one_mul _
  have hrhs : ∏ i : {i // c.unitOf i = τ}, (1 / (Fintype.card (c.Γ i.1) : ℝ)) = 1 / (N : ℝ) := by
    simp only [N, c.card_Γ]
    push_cast
    rw [Finset.prod_div_distrib, Finset.prod_const_one]
  rw [hrhs]
  have hNpos : (0 : ℝ) < N := by
    simp only [N]; push_cast; exact Finset.prod_pos fun i _ => by positivity
  have hN' : (N : ℝ) ≤ 2 ^ c.B * 4 ^ c.H := by exact_mod_cast hN
  calc c.eta * _ ≤ c.eta * 2 := mul_le_mul_of_nonneg_left h1 c.eta_pos.le
    _ = 1 / (2 ^ c.B * 4 ^ c.H) := by unfold eta; field_simp
    _ ≤ 1 / (N : ℝ) := one_div_le_one_div_of_le hNpos hN'

/-- **Coupling estimate for the endpoint cube** (P1.tex ll. 2620–2626):
`‖𝔼_{a,x} ∏_ω C^{|ω|} q(x + ∑_d psi_d(a_d^{ω_d}))‖ ≤ 2 exp(-c L_j(R))`, `c = restrConst j B η²`.
Rigor: proved in Lean (standard axioms). -/
theorem cube_bound (hc : c.Good) {j : ℕ} (hj : 2 ≤ j) {q : (Fin Λ.n → ZMod 2) → ℂ}
    (hq : DegLT (j + 1) q) :
    ‖cubeAvgS (univ : Finset (Σ _b : Fin u, Fin c.H)) c.psi (fun x => q (Λ.bitsOf x))‖ ≤
      2 * Real.exp (- restrConst j c.B (c.eta ^ 2) * Lj j (c.Rfun q)) := by
  classical
  rw [c.cubeAvgS_eq_sites q]
  have hch := chain_coupling_sites c.unitOf c.eta_pos c.eta_lt_one c.swS c.rsS c.swS_nonneg
    c.swS_sum c.rsS_nonneg c.rsS_sum (dom hc) (c.Gfun q)
    (fun S => Real.exp (- Lj j (restrict c.unitOf (c.Rfun q) S)))
    (fun S d hd => cond_bound hc hj hq S d hd)
  refine hch.trans ?_
  have hη2 : 0 < c.eta ^ 2 := pow_pos c.eta_pos 2
  exact lem_restriction c.unitOf hj (by unfold B; omega) hη2 (card_unit_le c)
    (fun _ => c.eta ^ 2) (fun _ => ⟨le_rfl, pow_le_one₀ c.eta_pos.le c.eta_lt_one.le⟩)
    (c.degLT_Rfun hq)

end ECChoice

end DigitSums.H1.TypeI
