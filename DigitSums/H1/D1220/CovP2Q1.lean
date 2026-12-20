import Mathlib
import DigitSums.H1.CoveringSpec
import DigitSums.H1A.Spec

/-!
# Paper 1 v4.3, `thm:covering` (P2), clause 1 (`q = 1`) (seat D1220)

**Spec mismatch.** The frozen clause `Covering.Spec_thm_covering_P2_q1` has the envelope
`exp(-c Zexp n)` with `Zexp n = n^{1/3}` (`CoveringSpec.lean`). Paper v4.3 (l. 69) defines
`Z(n) = n^{1/4} / (log 2n)^{7/4}`, and the (P2) bullet 1 (l. 99) and `cor:base` (l. 130) use this
`Z(n)`. Since `n^{1/3} / Z(n) → ∞`, the frozen clause is strictly stronger than the paper, and
it does not follow from `cor:base`. `Spec_thm_covering_P2_q1_v43` below is the clause with the
v4.3 `Z(n)` (`DigitSums.H1A.Spec.Z`, same formula), and we prove it from the frozen `cor:base`
cell clause `DigitSums.H1A.Spec.cor_base_part_cells` (row 1.2 (a)).

Glue proved here: (i) cells → single interval (triangle inequality over the cell partition);
(ii) the cell indicator `1_S` is removed by additive orthogonality mod `r`:
`1_S(m) e(Q/r) = r^{-t} ∑_{k ∈ (ℤ/r)^t} e((Q + ∑_j k_j (Q_j - v_j))/r)`, every phase of degree `≤ d`.
-/

open Finset
open scoped BigOperators

noncomputable section

namespace DigitSums.H1.CovP2

open DigitSums.H1.Spec

/-- **Corrected (P2) clause 1** (v4.3 `Z(n) = n^{1/4}/(log 2n)^{7/4}`). Identical to the frozen
`Covering.Spec_thm_covering_P2_q1` except `Zexp n` ↦ `DigitSums.H1A.Spec.Z n`. -/
def Spec_thm_covering_P2_q1_v43 : Prop :=
  ∀ (b r d : ℕ), 2 ≤ b → 2 ≤ r → 1 ≤ d →
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ (n : ℕ), 1 ≤ n →
    ∀ (t : ℕ) (Q : MvPolynomial (Fin n) ℤ) (Qs : Fin t → MvPolynomial (Fin n) ℤ)
      (v : Fin t → ℤ), Q.totalDegree ≤ d → (∀ j, (Qs j).totalDegree ≤ d) →
    ∀ (L U : ℕ), 1 ≤ L → U < b ^ n →
    ∀ f ∈ ({moebiusC, liouville} : Set (ℕ → ℂ)),
      ‖∑ m ∈ Finset.Icc L U, f m * digitF b r n t Q Qs v m‖
        ≤ C * (b : ℝ) ^ n * Real.exp (-c * DigitSums.H1A.Spec.Z n)

/-- **Corrected (P2)**: the four clauses with clause 1 as in v4.3. -/
def Spec_thm_covering_P2_v43 : Prop :=
  Spec_thm_covering_P2_q1_v43 ∧ Covering.Spec_thm_covering_P2_third ∧
  Covering.Spec_thm_covering_P2_wf ∧ Covering.Spec_thm_covering_P2_typeI

/-! ## 1. Additive orthogonality mod `r` -/

lemma e_add (x y : ℝ) : e (x + y) = e x * e y := by
  unfold e; push_cast; rw [mul_add, Complex.exp_add]

lemma e_int (k : ℤ) : e k = 1 := by
  unfold e
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (k : ℝ) = k * (2 * Real.pi * Complex.I) by
    push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I k

lemma e_nat_mul (k : ℕ) (y : ℝ) : e (k * y) = e y ^ k := by
  unfold e
  rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring

lemma e_sum {ι : Type*} (s : Finset ι) (x : ι → ℝ) : e (∑ i ∈ s, x i) = ∏ i ∈ s, e (x i) := by
  unfold e; push_cast; rw [Finset.mul_sum, Complex.exp_sum]

lemma orth (r : ℕ) (hr : 1 ≤ r) (x : ℤ) :
    ∑ k : Fin r, e (((k : ℕ) : ℝ) * ((x : ℝ) / r)) = if (r : ℤ) ∣ x then (r : ℂ) else 0 := by
  have hr0 : (r : ℝ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
  simp_rw [e_nat_mul]
  rw [Fin.sum_univ_eq_sum_range (fun k => e ((x : ℝ) / r) ^ k) r]
  split_ifs with hdiv
  · obtain ⟨m, hm⟩ := hdiv
    have : e ((x : ℝ) / r) = 1 := by
      rw [hm]; push_cast; rw [mul_div_cancel_left₀ _ hr0]; exact e_int m
    simp [this]
  · have hne : e ((x : ℝ) / r) ≠ 1 := by
      intro h
      unfold e at h
      obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.1 h
      have hm' : ((x : ℝ) / r : ℂ) = m := by
        have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
          simp [Real.pi_ne_zero, Complex.I_ne_zero]
        have := hm
        rw [show (m : ℂ) * (2 * Real.pi * Complex.I) = 2 * Real.pi * Complex.I * m by ring]
          at this
        exact_mod_cast mul_left_cancel₀ hpi this
      have hm'' : (x : ℝ) / r = m := by exact_mod_cast hm'
      apply hdiv
      refine ⟨m, ?_⟩
      have : (x : ℝ) = r * m := by rw [← hm'']; field_simp
      exact_mod_cast this
    have hpow : e ((x : ℝ) / r) ^ r = 1 := by
      rw [← e_nat_mul, mul_div_cancel₀ _ hr0]; exact e_int x
    rw [geom_sum_eq hne, hpow, sub_self, zero_div]

/-! ## 2. The cell indicator as an average of phases -/

/-- The twisted polynomial `Q + ∑_j k_j (Q_j - v_j)`. -/
def twistPoly {n t : ℕ} (r : ℕ) (Q : MvPolynomial (Fin n) ℤ) (Qs : Fin t → MvPolynomial (Fin n) ℤ)
    (v : Fin t → ℤ) (k : Fin t → Fin r) : MvPolynomial (Fin n) ℤ :=
  Q + ∑ j, MvPolynomial.C (((k j : ℕ) : ℤ)) * (Qs j - MvPolynomial.C (v j))

lemma twistPoly_deg {n t d r : ℕ} (Q : MvPolynomial (Fin n) ℤ)
    (Qs : Fin t → MvPolynomial (Fin n) ℤ) (v : Fin t → ℤ) (k : Fin t → Fin r)
    (hQ : Q.totalDegree ≤ d) (hQs : ∀ j, (Qs j).totalDegree ≤ d) :
    (twistPoly r Q Qs v k).totalDegree ≤ d := by
  unfold twistPoly
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le hQ ?_)
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ => ?_)
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_sub _ _).trans (max_le (hQs j) ?_)
  rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le _

lemma digitF_expand (b r n t : ℕ) (hr : 1 ≤ r) (Q : MvPolynomial (Fin n) ℤ)
    (Qs : Fin t → MvPolynomial (Fin n) ℤ) (v : Fin t → ℤ) (m : ℕ) (hm : m < b ^ n) :
    digitF b r n t Q Qs v m = ((r : ℂ) ^ t)⁻¹ * ∑ k : Fin t → Fin r,
      e ((MvPolynomial.eval (digitVec b n m) (twistPoly r Q Qs v k) : ℤ) / (r : ℝ)) := by
  set x : Fin t → ℤ := fun j => MvPolynomial.eval (digitVec b n m) (Qs j) - v j
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
  have hterm : ∀ k : Fin t → Fin r,
      e ((MvPolynomial.eval (digitVec b n m) (twistPoly r Q Qs v k) : ℤ) / (r : ℝ)) =
        e ((MvPolynomial.eval (digitVec b n m) Q : ℤ) / (r : ℝ)) *
          ∏ j, e (((k j : ℕ) : ℝ) * ((x j : ℝ) / r)) := by
    intro k
    rw [← e_sum, ← e_add]
    congr 1
    simp only [twistPoly, map_add, map_sum, map_mul, map_sub, MvPolynomial.eval_C, x]
    push_cast
    rw [add_div, Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hps : ∑ kk : Fin t → Fin r, ∏ j, e (((kk j : ℕ) : ℝ) * ((x j : ℝ) / r)) =
      ∏ j, ∑ k : Fin r, e (((k : ℕ) : ℝ) * ((x j : ℝ) / r)) := by
    rw [← Finset.sum_prod_piFinset]; simp [Fintype.piFinset_univ]
  simp_rw [hterm]
  rw [← Finset.mul_sum, hps]
  simp_rw [orth r hr]
  unfold digitF
  have hcong : ∀ j, (MvPolynomial.eval (digitVec b n m) (Qs j) ≡ v j [ZMOD (r : ℤ)] ↔
      (r : ℤ) ∣ x j) := by
    intro j
    rw [Int.modEq_comm, Int.modEq_iff_dvd]
  by_cases hS : ∀ j, MvPolynomial.eval (digitVec b n m) (Qs j) ≡ v j [ZMOD (r : ℤ)]
  · rw [if_pos ⟨hm, hS⟩]
    have : ∀ j, (if (r : ℤ) ∣ x j then (r : ℂ) else 0) = r := fun j => if_pos ((hcong j).1 (hS j))
    simp_rw [this]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    field_simp
  · rw [if_neg (fun h => hS h.2)]
    push_neg at hS
    obtain ⟨j, hj⟩ := hS
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (if_neg (fun h => hj ((hcong j).2 h)))]
    simp

/-! ## 3. Cells → one interval -/

/-- Single-interval form of the `cor:base` cell clause (constant `Q`, `L`, `U` on every cell). -/
lemma interval_of_cells (b r d K : ℕ) (hb : 2 ≤ b) (hcells : DigitSums.H1A.Spec.corBaseCells b r d K)
    (f : ℕ → ℝ) (hf : f ∈ ({DigitSums.H1A.Spec.weightMob, DigitSums.H1A.Spec.weightLiouville} :
      Set (ℕ → ℝ)))
    (n : ℕ) (hn : 1 ≤ n) (Q : MvPolynomial (Fin n) ℤ) (hQ : Q.totalDegree ≤ d) (L U : ℕ) :
    ‖∑ m ∈ (Finset.range (b ^ n)).filter (fun m => 1 ≤ m ∧ L ≤ m ∧ m < U),
        ((f m : ℝ) : ℂ) * DigitSums.H1A.Spec.rPhase b r n Q m‖ ≤
      (b : ℝ) ^ n * DigitSums.H1A.Spec.envZ K n := by
  have hmem : f ∈ ({(fun m => DigitSums.H1A.Spec.vM m - DigitSums.H1A.Spec.lamSieve
      (DigitSums.H1A.Spec.Wbr b r) m), DigitSums.H1A.Spec.weightMob,
      DigitSums.H1A.Spec.weightLiouville} : Set (ℕ → ℝ)) := Or.inr hf
  have h := hcells f hmem n hn (fun _ => Q) (fun _ => L) (fun _ => U) (fun _ => hQ)
  unfold DigitSums.H1A.Spec.bCellTotal at h
  set l := DigitSums.H1A.Spec.bWidth n K
  have hbpos : (0 : ℝ) < (b : ℝ) ^ n := by
    have : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
    positivity
  have hsum : ∑ m ∈ (Finset.range (b ^ n)).filter (fun m => 1 ≤ m ∧ L ≤ m ∧ m < U),
        ((f m : ℝ) : ℂ) * DigitSums.H1A.Spec.rPhase b r n Q m =
      ∑ z ∈ DigitSums.H1A.Spec.bCells b n l,
        DigitSums.H1A.Spec.bCellSum f b r n l z Q L U := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := DigitSums.H1A.Spec.bLabel b n l)
      (t := DigitSums.H1A.Spec.bCells b n l)]
    · refine Finset.sum_congr rfl fun z _ => ?_
      unfold DigitSums.H1A.Spec.bCellSum
      rw [Finset.filter_filter]
      refine Finset.sum_congr (Finset.filter_congr fun m _ => ?_) fun _ _ => rfl
      tauto
    · intro m hm
      unfold DigitSums.H1A.Spec.bCells
      exact Finset.mem_image_of_mem _ (Finset.mem_filter.1 hm).1
  rw [hsum]
  calc _ ≤ ∑ z ∈ DigitSums.H1A.Spec.bCells b n l,
        ‖DigitSums.H1A.Spec.bCellSum f b r n l z Q L U‖ := norm_sum_le _ _
    _ = (b : ℝ) ^ n * (((b : ℝ) ^ n)⁻¹ * ∑ z ∈ DigitSums.H1A.Spec.bCells b n l,
        ‖DigitSums.H1A.Spec.bCellSum f b r n l z Q L U‖) := by
        field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h hbpos.le

lemma rPhase_eq (b r n : ℕ) (P : MvPolynomial (Fin n) ℤ) (m : ℕ) :
    DigitSums.H1A.Spec.rPhase b r n P m =
      e ((MvPolynomial.eval (digitVec b n m) P : ℤ) / (r : ℝ)) := rfl

lemma Icc_eq_filter (b n L U : ℕ) (hL : 1 ≤ L) (hU : U < b ^ n) :
    Finset.Icc L U = (Finset.range (b ^ n)).filter (fun m => 1 ≤ m ∧ L ≤ m ∧ m < U + 1) := by
  ext m; simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_range]; omega

/-- Single interval, with cell indicator, for a real weight `fR`. -/
lemma q1_bound (b r d K : ℕ) (hb : 2 ≤ b) (hr : 2 ≤ r)
    (hcells : DigitSums.H1A.Spec.corBaseCells b r d K)
    (fR : ℕ → ℝ) (hfR : fR ∈ ({DigitSums.H1A.Spec.weightMob,
      DigitSums.H1A.Spec.weightLiouville} : Set (ℕ → ℝ)))
    (f : ℕ → ℂ) (hf : ∀ m, 1 ≤ m → f m = ((fR m : ℝ) : ℂ))
    (n : ℕ) (hn : 1 ≤ n) (t : ℕ) (Q : MvPolynomial (Fin n) ℤ)
    (Qs : Fin t → MvPolynomial (Fin n) ℤ) (v : Fin t → ℤ) (hQ : Q.totalDegree ≤ d)
    (hQs : ∀ j, (Qs j).totalDegree ≤ d) (L U : ℕ) (hL : 1 ≤ L) (hU : U < b ^ n) :
    ‖∑ m ∈ Finset.Icc L U, f m * digitF b r n t Q Qs v m‖ ≤
      (b : ℝ) ^ n * DigitSums.H1A.Spec.envZ K n := by
  have hr1 : 1 ≤ r := by omega
  set B := (b : ℝ) ^ n * DigitSums.H1A.Spec.envZ K n
  have hexp : ∑ m ∈ Finset.Icc L U, f m * digitF b r n t Q Qs v m =
      ((r : ℂ) ^ t)⁻¹ * ∑ k : Fin t → Fin r,
        ∑ m ∈ (Finset.range (b ^ n)).filter (fun m => 1 ≤ m ∧ L ≤ m ∧ m < U + 1),
          ((fR m : ℝ) : ℂ) * DigitSums.H1A.Spec.rPhase b r n (twistPoly r Q Qs v k) m := by
    rw [Finset.sum_comm, Finset.mul_sum, ← Icc_eq_filter b n L U hL hU]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm' := Finset.mem_Icc.1 hm
    rw [hf m (hL.trans hm'.1), digitF_expand b r n t hr1 Q Qs v m (lt_of_le_of_lt hm'.2 hU),
      Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [rPhase_eq]; ring
  rw [hexp, norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
  have hrt : (0 : ℝ) < (r : ℝ) ^ t := by
    have : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
    positivity
  calc ((r : ℝ) ^ t)⁻¹ * ‖∑ k : Fin t → Fin r, _‖
      ≤ ((r : ℝ) ^ t)⁻¹ * ∑ _k : Fin t → Fin r, B := by
        refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
          (Finset.sum_le_sum fun k _ => ?_)) (inv_nonneg.2 hrt.le)
        exact interval_of_cells b r d K hb hcells fR hfR n hn _ (twistPoly_deg Q Qs v k hQ hQs)
          L (U + 1)
    _ = B := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_fin, nsmul_eq_mul]
        push_cast
        field_simp

/-- **Corrected (P2) clause 1 from the frozen `cor:base` cell clause.** -/
theorem p2_q1_v43_of_corBase (hbase : DigitSums.H1A.Spec.cor_base_part_cells) :
    Spec_thm_covering_P2_q1_v43 := by
  obtain ⟨k, _, hk⟩ := hbase
  intro b r d hb hr hd
  set K := k (b, r, d)
  have hcells : DigitSums.H1A.Spec.corBaseCells b r d K := hk b r d hb hr hd
  have hK1 : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  refine ⟨1 / ((K : ℝ) + 1), (K : ℝ) + 1, by positivity, hK1, ?_⟩
  intro n hn t Q Qs v hQ hQs L U hL hU f hf
  have hfin : ‖∑ m ∈ Finset.Icc L U, f m * digitF b r n t Q Qs v m‖ ≤
      (b : ℝ) ^ n * DigitSums.H1A.Spec.envZ K n := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
    rcases hf with rfl | rfl
    · exact q1_bound b r d K hb hr hcells DigitSums.H1A.Spec.weightMob (Or.inl rfl) moebiusC
        (fun m _ => by unfold moebiusC DigitSums.H1A.Spec.weightMob; push_cast; rfl)
        n hn t Q Qs v hQ hQs L U hL hU
    · exact q1_bound b r d K hb hr hcells DigitSums.H1A.Spec.weightLiouville (Or.inr rfl)
        liouville (fun m hm => by
          unfold liouville DigitSums.H1A.Spec.weightLiouville
          rw [if_neg (by omega), ArithmeticFunction.cardFactors_apply]; push_cast; rfl)
        n hn t Q Qs v hQ hQs L U hL hU
  refine hfin.trans (le_of_eq ?_)
  unfold DigitSums.H1A.Spec.envZ
  rw [show -(1 / ((K : ℝ) + 1)) * DigitSums.H1A.Spec.Z n =
    -(DigitSums.H1A.Spec.Z n / ((K : ℝ) + 1)) by ring]
  ring

end DigitSums.H1.CovP2
