import DigitSums.H4P.HL.E.R9f_CFZBox
import Mathlib.Analysis.MeanInequalities

/-!
# T1Core: abstract densification (Tao–Ziegler 2018, Prop. 3.7 and Cor. 3.9), averaged box norms

See the docstring of `densify` below.
-/

open Finset Real

namespace H4P.HL.E.T1Core.Densify

open H4P.HL.E.R9f.CFZBox

/-- Mixed double-cube identity: `E_x w(x) D_a(F)(x) D_{a'}(F)(x) = ⟨doubleCube w F⟩_{a ⊕ a'}`. -/
theorem avg_mul_dual_mul_dual_eq_double {N D : ℕ} [NeZero N]
    (a a' : Fin D → ℤ) (S : Fin D → Finset ℤ)
    (w : ZMod N → ℝ) (F : (Fin D → Bool) → ZMod N → ℝ) :
    avg univ (fun x => w x * (boxDualGen a S F x * boxDualGen a' S F x)) =
      boxInner (Fin.append a a') (Fin.append S S) (doubleCube w F) := by
  have h1 : avg univ (fun x => w x * (boxDualGen a S F x * boxDualGen a' S F x)) =
      avg univ (fun x => w x * boxDualGen (Fin.append a a') (Fin.append S S) (doubleCube w F) x) := by
    refine congrArg (avg univ) (funext fun x => congrArg (w x * ·) ?_)
    unfold boxDualGen diffAvg
    set P := Fintype.piFinset fun i : Fin D => S i ×ˢ S i
    set P2 := Fintype.piFinset fun i : Fin (D + D) => (Fin.append S S) i ×ˢ (Fin.append S S) i
    let eP : (Fin (D + D) → ℤ × ℤ) ≃ (Fin D → ℤ × ℤ) × (Fin D → ℤ × ℤ) :=
      { toFun := fun p => (fun i => p (Fin.castAdd D i), fun i => p (Fin.natAdd D i))
        invFun := fun pq => Fin.append pq.1 pq.2
        left_inv := fun p => by
          funext i; refine Fin.addCases (fun j => by simp) (fun j => by simp) i
        right_inv := fun ⟨p1, p2⟩ => by
          ext i <;> simp }
    have hPmem : ∀ p, p ∈ P2 ↔ eP p ∈ P ×ˢ P := by
      intro p
      simp only [P2, P, Fintype.mem_piFinset, mem_product, eP, Equiv.coe_fn_mk]
      constructor
      · intro h
        exact ⟨fun i => by simpa using h (Fin.castAdd D i),
               fun i => by simpa using h (Fin.natAdd D i)⟩
      · intro ⟨h1, h2⟩ i
        refine Fin.addCases (fun j => by simpa using h1 j) (fun j => by simpa using h2 j) i
    have havg_eq : avg P2 (fun p =>
          ∏ ω ∈ (univ : Finset (Fin (D + D) → Bool)).erase (fun _ => false),
            doubleCube w F ω (cubePt x (fun i => Fin.append a a' i * ((p i).1 - (p i).2)) ω)) =
        avg (P ×ˢ P) (fun pq =>
          ∏ ω ∈ (univ : Finset (Fin (D + D) → Bool)).erase (fun _ => false),
            doubleCube w F ω (cubePt x (fun i => Fin.append a a' i * ((eP.symm pq i).1 - (eP.symm pq i).2)) ω)) := by
      unfold avg
      have hcard : P2.card = (P ×ˢ P).card :=
        Finset.card_bij (fun p _ => eP p) (fun p hp => (hPmem p).mp hp)
          (fun _ _ _ _ h => eP.injective h)
          (fun pq hpq => ⟨eP.symm pq, (hPmem _).mpr (by simpa using hpq), eP.apply_symm_apply pq⟩)
      rw [hcard]; congr 1
      refine Finset.sum_bij (fun p _ => eP p) (fun p hp => (hPmem p).mp hp)
        (fun _ _ _ _ h => eP.injective h)
        (fun pq hpq => ⟨eP.symm pq, (hPmem _).mpr (by simpa using hpq), eP.apply_symm_apply pq⟩)
        (fun p _ => by simp)
    rw [havg_eq, avg_product]
    have hprod_split : ∀ p1 p2 : Fin D → ℤ × ℤ,
        (∏ ω ∈ (univ : Finset (Fin (D + D) → Bool)).erase (fun _ => false),
          doubleCube w F ω (cubePt x (fun i => Fin.append a a' i * ((eP.symm (p1, p2) i).1 - (eP.symm (p1, p2) i).2)) ω)) =
        (∏ ω1 ∈ (univ : Finset (Fin D → Bool)).erase (fun _ => false),
          F ω1 (cubePt x (fun i => a i * ((p1 i).1 - (p1 i).2)) ω1)) *
        (∏ ω2 ∈ (univ : Finset (Fin D → Bool)).erase (fun _ => false),
          F ω2 (cubePt x (fun i => a' i * ((p2 i).1 - (p2 i).2)) ω2)) := by
      intro p1 p2
      let h12 : Fin (D + D) → ℤ := fun i =>
        Fin.append a a' i * ((eP.symm (p1, p2) i).1 - (eP.symm (p1, p2) i).2)
      let eB : (Fin (D + D) → Bool) ≃ (Fin D → Bool) × (Fin D → Bool) :=
        { toFun := fun ω => (fun i => ω (Fin.castAdd D i), fun i => ω (Fin.natAdd D i))
          invFun := fun ω12 => Fin.append ω12.1 ω12.2
          left_inv := fun ω => by
            funext i; refine Fin.addCases (fun j => by simp) (fun j => by simp) i
          right_inv := fun ⟨ω1, ω2⟩ => by ext i <;> simp }
      set Z : Fin D → Bool := fun _ => false
      set Z2 : Fin (D + D) → Bool := fun _ => false
      have heBZ : eB Z2 = (Z, Z) := rfl
      -- Split `(univ.erase Z2)` via `eB` into `(ω1, ω2) ≠ (Z, Z)`
      have hbijB : (∏ ω ∈ (univ : Finset (Fin (D + D) → Bool)).erase Z2,
            doubleCube w F ω (cubePt x h12 ω)) =
          ∏ ω12 ∈ (univ : Finset ((Fin D → Bool) × (Fin D → Bool))).erase (Z, Z),
            doubleCube w F (eB.symm ω12) (cubePt x h12 (eB.symm ω12)) := by
        refine Finset.prod_bij (fun ω _ => eB ω) ?_ (fun _ _ _ _ h => eB.injective h) ?_ (fun ω _ => by simp)
        · intro ω hω; rw [mem_erase] at hω ⊢
          exact ⟨fun h => hω.1 (eB.injective (h.trans heBZ.symm)), mem_univ _⟩
        · intro ω12 hω12; rw [mem_erase] at hω12
          refine ⟨eB.symm ω12, mem_erase.mpr ⟨fun h => hω12.1 (by rw [← eB.apply_symm_apply ω12, h]; exact heBZ), mem_univ _⟩,
            eB.apply_symm_apply ω12⟩
      rw [hbijB]
      -- On `(ω1, ω2) ≠ (Z, Z)`, factors with `ω1 ≠ Z ∧ ω2 ≠ Z` equal `1`, leaving `(ω1 ≠ Z, Z)` and `(Z, ω2 ≠ Z)`
      let S1 : Finset ((Fin D → Bool) × (Fin D → Bool)) :=
        ((univ : Finset (Fin D → Bool)).erase Z).image (fun ω1 => (ω1, Z))
      let S2 : Finset ((Fin D → Bool) × (Fin D → Bool)) :=
        ((univ : Finset (Fin D → Bool)).erase Z).image (fun ω2 => (Z, ω2))
      have hsub : S1 ∪ S2 ⊆ (univ : Finset ((Fin D → Bool) × (Fin D → Bool))).erase (Z, Z) := by
        intro pq hpq
        rw [mem_erase]; refine ⟨?_, mem_univ _⟩
        rcases mem_union.mp hpq with h1 | h2
        · rcases mem_image.mp h1 with ⟨ω1, hω1, rfl⟩
          intro h; exact (mem_erase.mp hω1).1 (congrArg Prod.fst h)
        · rcases mem_image.mp h2 with ⟨ω2, hω2, rfl⟩
          intro h; exact (mem_erase.mp hω2).1 (congrArg Prod.snd h)
      rw [← Finset.prod_subset hsub]
      · rw [Finset.prod_union]
        · congr 1
          · rw [Finset.prod_image (fun _ _ _ _ h => congrArg Prod.fst h)]
            refine prod_congr rfl fun ω1 hω1 => ?_
            have hne : ω1 ≠ Z := (mem_erase.mp hω1).1
            have hcube : cubePt x h12 (eB.symm (ω1, Z)) =
                cubePt x (fun i => a i * ((p1 i).1 - (p1 i).2)) ω1 := by
              unfold cubePt; congr 2
              rw [Fin.sum_univ_add]
              have hright : ∑ i : Fin D, (if (eB.symm (ω1, Z)) (Fin.natAdd D i) then h12 (Fin.natAdd D i) else 0) = 0 := by
                refine Finset.sum_eq_zero fun i _ => ?_; simp [eB, Z]
              rw [hright, add_zero]
              refine sum_congr rfl fun i _ => ?_
              simp [eB, h12, eP]
            rw [hcube]
            change doubleCube w F (Fin.append ω1 Z) _ = _
            rw [doubleCube_append]; simp [hne, Z]
          · rw [Finset.prod_image (fun _ _ _ _ h => congrArg Prod.snd h)]
            refine prod_congr rfl fun ω2 hω2 => ?_
            have hne : ω2 ≠ Z := (mem_erase.mp hω2).1
            have hcube : cubePt x h12 (eB.symm (Z, ω2)) =
                cubePt x (fun i => a' i * ((p2 i).1 - (p2 i).2)) ω2 := by
              unfold cubePt; congr 2
              rw [Fin.sum_univ_add]
              have hleft : ∑ i : Fin D, (if (eB.symm (Z, ω2)) (Fin.castAdd D i) then h12 (Fin.castAdd D i) else 0) = 0 := by
                refine Finset.sum_eq_zero fun i _ => ?_; simp [eB, Z]
              rw [hleft, zero_add]
              refine sum_congr rfl fun i _ => ?_
              simp [eB, h12, eP]
            rw [hcube]
            change doubleCube w F (Fin.append Z ω2) _ = _
            rw [doubleCube_append]; simp [hne, Z]
        · rw [Finset.disjoint_left]
          intro pq hp1 hp2
          rcases mem_image.mp hp1 with ⟨ω1, hω1, rfl⟩
          rcases mem_image.mp hp2 with ⟨ω2, _, heq⟩
          exact (mem_erase.mp hω1).1 (congrArg Prod.fst heq).symm
      · intro ⟨ω1, ω2⟩ hmem hnot
        have hne1 : ω1 ≠ Z := by
          intro h; subst h
          have hne2 : ω2 ≠ Z := fun h2 => (mem_erase.mp hmem).1 (by rw [h2])
          exact hnot (mem_union_right S1 (mem_image.mpr ⟨ω2, mem_erase.mpr ⟨hne2, mem_univ _⟩, rfl⟩))
        have hne2 : ω2 ≠ Z := by
          intro h; subst h
          exact hnot (mem_union_left S2 (mem_image.mpr ⟨ω1, mem_erase.mpr ⟨hne1, mem_univ _⟩, rfl⟩))
        change doubleCube w F (Fin.append ω1 ω2) _ = _
        rw [doubleCube_append]; simp [hne1, hne2, Z]
    simp_rw [hprod_split, avg_const_mul]
    unfold avg; rw [← sum_mul]; ring
  rw [h1, avg_mul_boxDualGen_eq_boxInner]
  congr 1; ext ω x
  by_cases h0 : ω = fun _ => false
  · subst h0
    simp only [Function.update_self]
    unfold doubleCube; simp
  · rw [Function.update_of_ne h0]

/-- **GCS Bound via Exact `2D`-Hypercube Identity (`abs_avg_mul_boxDualGen_sq_le`)**:
`|E_x[w(x) · (boxDualGen a S F x)²]|^(2^(2D)) ≤ |boxPow_{2D}(w)| · (∏_{ω ≠ 0} |boxPow_{2D}(F ω)|)²`.
For `w = μ_w - 1` and `|F ω| ≤ ν` (or `1`), this bounds `|E[(μ_w - 1) · Ψ²]|` directly from `M4At`
at `2^{2D}` forms with ZERO clearing denominators! -/
theorem abs_avg_mul_dual_mul_dual_le {N D : ℕ} [NeZero N]
    (a a' : Fin D → ℤ) (S : Fin D → Finset ℤ)
    (w : ZMod N → ℝ) (F : (Fin D → Bool) → ZMod N → ℝ) :
    let a2 := Fin.append a a'
    let S2 := Fin.append S S
    |avg univ (fun x => w x * (boxDualGen a S F x * boxDualGen a' S F x))| ^ (2 ^ (D + D)) ≤
      |boxPow a2 S2 w| *
        (∏ ω ∈ (univ : Finset (Fin D → Bool)).erase (fun _ => false),
          |boxPow a2 S2 (F ω)|) ^ 2 := by
  intro a2 S2
  rw [avg_mul_dual_mul_dual_eq_double]
  refine (boxInner_gcs a2 S2 (doubleCube w F)).trans ?_
  let eB : (Fin (D + D) → Bool) ≃ (Fin D → Bool) × (Fin D → Bool) :=
    { toFun := fun ω => (fun i => ω (Fin.castAdd D i), fun i => ω (Fin.natAdd D i))
      invFun := fun ω12 => Fin.append ω12.1 ω12.2
      left_inv := fun ω => by
        funext i; refine Fin.addCases (fun j => by simp) (fun j => by simp) i
      right_inv := fun ⟨ω1, ω2⟩ => by ext i <;> simp }
  rw [← Equiv.prod_comp eB.symm]
  set Z : Fin D → Bool := fun _ => false
  rw [← Finset.mul_prod_erase univ _ (mem_univ (Z, Z))]
  have h00 : |boxPow a2 S2 (doubleCube w F (eB.symm (Z, Z)))| = |boxPow a2 S2 w| := by
    congr 2; change doubleCube w F (Fin.append Z Z) = w; rw [doubleCube_append]; simp [Z]
  rw [h00]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  let S1 : Finset ((Fin D → Bool) × (Fin D → Bool)) :=
    ((univ : Finset (Fin D → Bool)).erase Z).image (fun ω1 => (ω1, Z))
  let S2f : Finset ((Fin D → Bool) × (Fin D → Bool)) :=
    ((univ : Finset (Fin D → Bool)).erase Z).image (fun ω2 => (Z, ω2))
  have hsub : S1 ∪ S2f ⊆ (univ : Finset ((Fin D → Bool) × (Fin D → Bool))).erase (Z, Z) := by
    intro pq hpq
    rw [mem_erase]; refine ⟨?_, mem_univ _⟩
    rcases mem_union.mp hpq with h1 | h2
    · rcases mem_image.mp h1 with ⟨ω1, hω1, rfl⟩
      intro h; exact (mem_erase.mp hω1).1 (congrArg Prod.fst h)
    · rcases mem_image.mp h2 with ⟨ω2, hω2, rfl⟩
      intro h; exact (mem_erase.mp hω2).1 (congrArg Prod.snd h)
  have hsplit : (∏ x ∈ (univ : Finset ((Fin D → Bool) × (Fin D → Bool))).erase (Z, Z),
        |boxPow a2 S2 (doubleCube w F (eB.symm x))|) =
      (∏ x ∈ S1 ∪ S2f, |boxPow a2 S2 (doubleCube w F (eB.symm x))|) *
      (∏ x ∈ ((univ : Finset ((Fin D → Bool) × (Fin D → Bool))).erase (Z, Z)) \ (S1 ∪ S2f),
        |boxPow a2 S2 (doubleCube w F (eB.symm x))|) := by
    rw [← Finset.prod_sdiff hsub, mul_comm]
  rw [hsplit]
  have hrest_le : (∏ x ∈ ((univ : Finset ((Fin D → Bool) × (Fin D → Bool))).erase (Z, Z)) \ (S1 ∪ S2f),
        |boxPow a2 S2 (doubleCube w F (eB.symm x))|) ≤ 1 := by
    refine Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun ⟨ω1, ω2⟩ hx => ?_
    rw [mem_sdiff] at hx
    have hne1 : ω1 ≠ Z := by
      intro h; subst h
      have hne2 : ω2 ≠ Z := fun h2 => (mem_erase.mp hx.1).1 (by rw [h2])
      exact hx.2 (mem_union_right S1 (mem_image.mpr ⟨ω2, mem_erase.mpr ⟨hne2, mem_univ _⟩, rfl⟩))
    have hne2 : ω2 ≠ Z := by
      intro h; subst h
      exact hx.2 (mem_union_left S2f (mem_image.mpr ⟨ω1, mem_erase.mpr ⟨hne1, mem_univ _⟩, rfl⟩))
    have h1 : doubleCube w F (eB.symm (ω1, ω2)) = fun _ => 1 := by
      change doubleCube w F (Fin.append ω1 ω2) = _; rw [doubleCube_append]; simp [hne1, hne2, Z]
    rw [h1]
    exact abs_boxPow_le_one a2 S2 (fun _ => 1) (fun _ => by simp)
  have hmain_eq : (∏ x ∈ S1 ∪ S2f, |boxPow a2 S2 (doubleCube w F (eB.symm x))|) =
      (∏ ω ∈ (univ : Finset (Fin D → Bool)).erase Z, |boxPow a2 S2 (F ω)|) ^ 2 := by
    rw [Finset.prod_union, sq]
    · congr 1
      · rw [Finset.prod_image (fun _ _ _ _ h => congrArg Prod.fst h)]
        refine prod_congr rfl fun ω1 hω1 => ?_
        have hne : ω1 ≠ Z := (mem_erase.mp hω1).1
        congr 2; change doubleCube w F (Fin.append ω1 Z) = F ω1; rw [doubleCube_append]; simp [hne, Z]
      · rw [Finset.prod_image (fun _ _ _ _ h => congrArg Prod.snd h)]
        refine prod_congr rfl fun ω2 hω2 => ?_
        have hne : ω2 ≠ Z := (mem_erase.mp hω2).1
        congr 2; change doubleCube w F (Fin.append Z ω2) = F ω2; rw [doubleCube_append]; simp [hne, Z]
    · rw [Finset.disjoint_left]
      intro pq hp1 hp2
      rcases mem_image.mp hp1 with ⟨ω1, hω1, rfl⟩
      rcases mem_image.mp hp2 with ⟨ω2, _, heq⟩
      exact (mem_erase.mp hω1).1 (congrArg Prod.fst heq).symm
  rw [hmain_eq]
  calc (∏ ω ∈ (univ : Finset (Fin D → Bool)).erase Z, |boxPow a2 S2 (F ω)|) ^ 2 * _
      ≤ (∏ ω ∈ (univ : Finset (Fin D → Bool)).erase Z, |boxPow a2 S2 (F ω)|) ^ 2 * 1 :=
        mul_le_mul_of_nonneg_left hrest_le (sq_nonneg _)
    _ = _ := mul_one _



/-! ### Auxiliary inequalities -/

theorem avg_empty' {α : Type*} (f : α → ℝ) : avg (∅ : Finset α) f = 0 := by
  simp [avg]

theorem eq_zero_of_avg_eq_zero {α : Type*} {s : Finset α} {U : α → ℝ}
    (hU : ∀ x ∈ s, 0 ≤ U x) (h : avg s U = 0) : ∀ x ∈ s, U x = 0 := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  have hc : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
  unfold avg at h
  have hsum : ∑ x ∈ s, U x = 0 := by
    rcases mul_eq_zero.mp h with h0 | h0
    · exact absurd h0 (inv_ne_zero hc.ne')
    · exact h0
  exact (Finset.sum_eq_zero_iff_of_nonneg hU).mp hsum

/-- Two-function Hölder for finite averages (`p, q > 0`, `p + q ≤ 1`). -/
theorem avg_rpow_mul_rpow_le {α : Type*} (s : Finset α) (U V : α → ℝ)
    (hU : ∀ x ∈ s, 0 ≤ U x) (hV : ∀ x ∈ s, 0 ≤ V x) {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hpq : p + q ≤ 1) :
    avg s (fun x => U x ^ p * V x ^ q) ≤ avg s U ^ p * avg s V ^ q := by
  set A := avg s U
  set B := avg s V
  have hA : 0 ≤ A := avg_nonneg hU
  have hB : 0 ≤ B := avg_nonneg hV
  have hR : 0 ≤ A ^ p * B ^ q := by positivity
  rcases hA.eq_or_lt with hA0 | hA0
  · have hz := eq_zero_of_avg_eq_zero hU hA0.symm
    calc avg s (fun x => U x ^ p * V x ^ q) = avg s (fun _ => (0 : ℝ)) := by
          unfold avg; congr 1; refine sum_congr rfl fun x hx => ?_
          show U x ^ p * V x ^ q = 0
          rw [hz x hx, Real.zero_rpow hp.ne', zero_mul]
      _ ≤ A ^ p * B ^ q := by simp [avg]; exact hR
  rcases hB.eq_or_lt with hB0 | hB0
  · have hz := eq_zero_of_avg_eq_zero hV hB0.symm
    calc avg s (fun x => U x ^ p * V x ^ q) = avg s (fun _ => (0 : ℝ)) := by
          unfold avg; congr 1; refine sum_congr rfl fun x hx => ?_
          show U x ^ p * V x ^ q = 0
          rw [hz x hx, Real.zero_rpow hq.ne', mul_zero]
      _ ≤ A ^ p * B ^ q := by simp [avg]; exact hR
  have hr : 0 ≤ 1 - p - q := by linarith
  have key : ∀ x ∈ s, U x ^ p * V x ^ q ≤
      A ^ p * B ^ q * (p * (U x / A) + q * (V x / B) + (1 - p - q)) := by
    intro x hx
    have h3 := Real.geom_mean_le_arith_mean3_weighted hp.le hq.le hr
      (div_nonneg (hU x hx) hA0.le) (div_nonneg (hV x hx) hB0.le) zero_le_one (by ring)
    rw [Real.one_rpow, mul_one, Real.div_rpow (hU x hx) hA0.le,
      Real.div_rpow (hV x hx) hB0.le, mul_one] at h3
    have hApos : 0 < A ^ p := Real.rpow_pos_of_pos hA0 p
    have hBpos : 0 < B ^ q := Real.rpow_pos_of_pos hB0 q
    have : U x ^ p * V x ^ q = A ^ p * B ^ q * (U x ^ p / A ^ p * (V x ^ q / B ^ q)) := by
      field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_left h3 hR
  calc avg s (fun x => U x ^ p * V x ^ q)
      ≤ avg s (fun x => A ^ p * B ^ q * (p * (U x / A) + q * (V x / B) + (1 - p - q))) :=
        avg_le_avg key
    _ ≤ A ^ p * B ^ q := by
        rw [avg_const_mul]
        rcases s.eq_empty_or_nonempty with rfl | hs
        · simp [avg]; exact hR
        have : avg s (fun x => p * (U x / A) + q * (V x / B) + (1 - p - q)) = 1 := by
          rw [avg_add, avg_add, avg_const_mul, avg_const_mul, avg_const hs]
          have e1 : avg s (fun x => U x / A) = 1 := by
            simp_rw [div_eq_mul_inv, mul_comm _ A⁻¹]; rw [avg_const_mul]
            exact inv_mul_cancel₀ hA0.ne'
          have e2 : avg s (fun x => V x / B) = 1 := by
            simp_rw [div_eq_mul_inv, mul_comm _ B⁻¹]; rw [avg_const_mul]
            exact inv_mul_cancel₀ hB0.ne'
          rw [e1, e2]; ring
        rw [this, mul_one]

/-- `F² ≤ T |F| + F⁴ / T²` pointwise, for `T > 0`. -/
theorem sq_le_mul_abs_add (T t : ℝ) (hT : 0 < T) : t ^ 2 ≤ T * |t| + t ^ 4 / T ^ 2 := by
  rcases le_or_gt |t| T with h | h
  · have h1 : t ^ 2 ≤ T * |t| := by
      rw [← sq_abs]; nlinarith [abs_nonneg t]
    have : 0 ≤ t ^ 4 / T ^ 2 := by positivity
    linarith
  · have hT2 : 0 < T ^ 2 := by positivity
    have h1 : t ^ 2 ≤ t ^ 4 / T ^ 2 := by
      rw [le_div_iff₀ hT2]
      have : T ^ 2 ≤ t ^ 2 := by rw [← sq_abs t]; nlinarith
      nlinarith [sq_nonneg t]
    have : 0 ≤ T * |t| := by positivity
    linarith

/-- Monotonicity of `boxPow` under a pointwise majorant. -/
theorem abs_boxPow_le_of_abs_le {N m : ℕ} [NeZero N] (a : Fin m → ℤ) (S : Fin m → Finset ℤ)
    (g M : ZMod N → ℝ) (hg : ∀ x, |g x| ≤ M x) :
    |boxPow a S g| ≤ boxPow a S M := by
  unfold boxPow boxInner
  refine (abs_avg_le _ _).trans (avg_le_avg fun x _ => (abs_avg_le _ _).trans
    (avg_le_avg fun p _ => ?_))
  rw [Finset.abs_prod]
  exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun ω _ => hg _

/-- Monotonicity of `boxDualGen` under a pointwise majorant on the non-origin vertices. -/
theorem abs_boxDualGen_le {N m : ℕ} (a : Fin m → ℤ) (S : Fin m → Finset ℤ)
    (G M : (Fin m → Bool) → ZMod N → ℝ)
    (hG : ∀ ω, ω ≠ (fun _ => false) → ∀ x, |G ω x| ≤ M ω x) (x : ZMod N) :
    |boxDualGen a S G x| ≤ boxDualGen a S M x := by
  unfold boxDualGen diffAvg
  refine (abs_avg_le _ _).trans (avg_le_avg fun p _ => ?_)
  rw [Finset.abs_prod]
  exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun ω hω => hG ω (mem_erase.mp hω).1 _

theorem card_erase_cube (m : ℕ) :
    ((univ : Finset (Fin m → Bool)).erase (fun _ => false)).card = 2 ^ m - 1 := by
  rw [Finset.card_erase_of_mem (mem_univ _), Finset.card_univ, Fintype.card_pi]; simp

/-- Scaling of `boxDualGen` with a constant tuple. -/
theorem boxDualGen_const_mul {N m : ℕ} (a : Fin m → ℤ) (S : Fin m → Finset ℤ)
    (c : ℝ) (M : ZMod N → ℝ) (x : ZMod N) :
    boxDualGen a S (fun _ y => c * M y) x = c ^ (2 ^ m - 1) * boxDualGen a S (fun _ => M) x := by
  unfold boxDualGen diffAvg
  rw [← avg_const_mul]
  congr 1; ext p
  simp only []
  rw [Finset.prod_mul_distrib, Finset.prod_const, card_erase_cube]

/-- Scaling of `boxPow`. -/
theorem boxPow_const_mul {N m : ℕ} [NeZero N] (a : Fin m → ℤ) (S : Fin m → Finset ℤ)
    (c : ℝ) (M : ZMod N → ℝ) :
    boxPow a S (fun y => c * M y) = c ^ (2 ^ m) * boxPow a S M := by
  unfold boxPow boxInner
  rw [← avg_const_mul]
  congr 1; ext x; rw [← avg_const_mul]; congr 1; ext p
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_pi]; simp

theorem boxPow_nonneg_of_nonneg {N m : ℕ} [NeZero N] (a : Fin m → ℤ) (S : Fin m → Finset ℤ)
    (M : ZMod N → ℝ) (hM : ∀ x, 0 ≤ M x) : 0 ≤ boxPow a S M := by
  unfold boxPow boxInner
  exact avg_nonneg fun x _ => avg_nonneg fun p _ => Finset.prod_nonneg fun ω _ => hM _


/-! ### Averaged duals and the pairing -/

/-- The averaged dual `E_{h ∈ Hs} 𝒟^D_{a(h)·S}(G)(x)` (TZ18, the functions `G_{j'}` of Prop. 3.4). -/
noncomputable def AD {N D : ℕ} {ι : Type*} (Hs : Finset ι) (a : ι → Fin D → ℤ)
    (S : Fin D → Finset ℤ) (G : (Fin D → Bool) → ZMod N → ℝ) (x : ZMod N) : ℝ :=
  avg Hs (fun h => boxDualGen (a h) S G x)

/-- `⟨f, E_h 𝒟_{a(h)}(G)⟩ = E_x f(x) E_h 𝒟_{a(h)}(G)(x)`. -/
noncomputable def pair {N D : ℕ} [NeZero N] {ι : Type*} (Hs : Finset ι) (a : ι → Fin D → ℤ)
    (S : Fin D → Finset ℤ) (f : ZMod N → ℝ) (G : (Fin D → Bool) → ZMod N → ℝ) : ℝ :=
  avg univ (fun x => f x * AD Hs a S G x)

theorem avg_mul_avg {α β : Type*} (s : Finset α) (t : Finset β) (u : α → ℝ) (v : β → ℝ) :
    avg s u * avg t v = avg (s ×ˢ t) (fun hh => u hh.1 * v hh.2) := by
  unfold avg
  rw [card_product, Nat.cast_mul, mul_inv, Finset.sum_product, ← Finset.sum_mul_sum]
  ring

/-- **(cl-1) of TZ18 Prop. 3.7**: for `|G ω| ≤ C (μ + 1)` (`ω ≠ 0`),
`|E_x (μ-1) (E_h 𝒟_h G)²| ≤ (E_{h,h'} |‖μ-1‖^{2^{2D}}_{□(h,h')}|)^{1/2^{2D}} ·
 (C^{2^{2D}} E_{h,h'} ‖μ+1‖^{2^{2D}}_{□(h,h')})^{2(2^D-1)/2^{2D}}`. -/
theorem cl1_bound {N D : ℕ} [NeZero N] (hD : 1 ≤ D) {ι : Type*} (Hs : Finset ι)
    (a : ι → Fin D → ℤ) (S : Fin D → Finset ℤ) (μ : ZMod N → ℝ) (hμ : ∀ x, 0 ≤ μ x)
    (C : ℝ) (hC : 0 ≤ C) (G : (Fin D → Bool) → ZMod N → ℝ)
    (hG : ∀ ω, ω ≠ (fun _ => false) → ∀ x, |G ω x| ≤ C * (μ x + 1)) :
    |avg univ (fun x => (μ x - 1) * AD Hs a S G x ^ 2)| ≤
      avg (Hs ×ˢ Hs) (fun hh =>
          |boxPow (Fin.append (a hh.1) (a hh.2)) (Fin.append S S) (fun x => μ x - 1)|) ^
          ((1 : ℝ) / (2 ^ (D + D) : ℕ)) *
        (C ^ (2 ^ (D + D)) * avg (Hs ×ˢ Hs) (fun hh =>
          boxPow (Fin.append (a hh.1) (a hh.2)) (Fin.append S S) (fun x => μ x + 1))) ^
          (((2 * (2 ^ D - 1) : ℕ) : ℝ) / ((2 ^ (D + D) : ℕ) : ℝ)) := by
  set n : ℕ := 2 ^ (D + D) with hn
  set k : ℕ := 2 ^ D - 1 with hk
  have hn0 : 0 < n := by positivity
  have hk1 : 1 ≤ k := by
    have : 2 ≤ 2 ^ D := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ D := Nat.pow_le_pow_right (by norm_num) hD
    omega
  have hkn : 2 * k + 1 ≤ n := by
    have h1 : 2 ^ (D + D) = 2 ^ D * 2 ^ D := pow_add 2 D D
    have h2 : 2 ≤ 2 ^ D := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ D := Nat.pow_le_pow_right (by norm_num) hD
    rw [hn, hk, h1]
    have : 2 * (2 ^ D - 1) + 1 ≤ 2 ^ D * 2 := by omega
    calc 2 * (2 ^ D - 1) + 1 ≤ 2 ^ D * 2 := this
      _ ≤ 2 ^ D * 2 ^ D := Nat.mul_le_mul_left _ h2
  -- notation
  set P0 : ι × ι → ℝ := fun hh =>
    |boxPow (Fin.append (a hh.1) (a hh.2)) (Fin.append S S) (fun x => μ x - 1)| with hP0
  set Q : ι × ι → ℝ := fun hh =>
    C ^ n * boxPow (Fin.append (a hh.1) (a hh.2)) (Fin.append S S) (fun x => μ x + 1) with hQ
  have hQ0 : ∀ hh, 0 ≤ Q hh := fun hh =>
    mul_nonneg (pow_nonneg hC _) (boxPow_nonneg_of_nonneg _ _ _ fun x => by linarith [hμ x])
  -- expand the square
  set B : ι × ι → ℝ := fun hh => avg univ (fun x => (μ x - 1) *
      (boxDualGen (a hh.1) S G x * boxDualGen (a hh.2) S G x)) with hB
  have hexp : avg univ (fun x => (μ x - 1) * AD Hs a S G x ^ 2) = avg (Hs ×ˢ Hs) B := by
    have : ∀ x, (μ x - 1) * AD Hs a S G x ^ 2 = avg (Hs ×ˢ Hs) (fun hh => (μ x - 1) *
        (boxDualGen (a hh.1) S G x * boxDualGen (a hh.2) S G x)) := by
      intro x
      rw [avg_const_mul, sq, AD, avg_mul_avg]
    simp_rw [this]
    rw [hB, avg_comm]
  rw [hexp]
  -- pointwise bound
  have hpt : ∀ hh, |B hh| ≤ P0 hh ^ ((1 : ℝ) / n) * Q hh ^ ((2 * k : ℕ) / (n : ℝ)) := by
    intro hh
    have hgcs := abs_avg_mul_dual_mul_dual_le (a hh.1) (a hh.2) S (fun x => μ x - 1) G
    simp only at hgcs
    have hPω : ∀ ω ∈ (univ : Finset (Fin D → Bool)).erase (fun _ => false),
        |boxPow (Fin.append (a hh.1) (a hh.2)) (Fin.append S S) (G ω)| ≤ Q hh := by
      intro ω hω
      have := abs_boxPow_le_of_abs_le (Fin.append (a hh.1) (a hh.2)) (Fin.append S S) (G ω)
        (fun y => C * (μ y + 1)) (hG ω (mem_erase.mp hω).1)
      rw [boxPow_const_mul] at this
      simpa [hQ, hn] using this
    have hprod : (∏ ω ∈ (univ : Finset (Fin D → Bool)).erase (fun _ => false),
        |boxPow (Fin.append (a hh.1) (a hh.2)) (Fin.append S S) (G ω)|) ≤ Q hh ^ k := by
      calc _ ≤ ∏ _ω ∈ (univ : Finset (Fin D → Bool)).erase (fun _ => false), Q hh :=
            Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) hPω
        _ = Q hh ^ k := by rw [Finset.prod_const, card_erase_cube]
    have hpow : |B hh| ^ n ≤ P0 hh * Q hh ^ (2 * k) := by
      refine hgcs.trans ?_
      rw [pow_mul']
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      exact pow_le_pow_left₀ (Finset.prod_nonneg fun _ _ => abs_nonneg _) hprod 2
    have hP0nn : 0 ≤ P0 hh := abs_nonneg _
    have hQk : 0 ≤ Q hh ^ (2 * k) := pow_nonneg (hQ0 hh) _
    calc |B hh| = (|B hh| ^ n) ^ ((n : ℝ)⁻¹) :=
          (Real.pow_rpow_inv_natCast (abs_nonneg _) hn0.ne').symm
      _ ≤ (P0 hh * Q hh ^ (2 * k)) ^ ((n : ℝ)⁻¹) :=
          Real.rpow_le_rpow (pow_nonneg (abs_nonneg _) _) hpow (by positivity)
      _ = P0 hh ^ ((1 : ℝ) / n) * Q hh ^ ((2 * k : ℕ) / (n : ℝ)) := by
          rw [Real.mul_rpow hP0nn hQk, one_div, ← Real.rpow_natCast (Q hh) (2 * k),
            ← Real.rpow_mul (hQ0 hh), div_eq_mul_inv]
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn0
  have hexp1 : (0 : ℝ) < 1 / n := by positivity
  have hexp2 : (0 : ℝ) < ((2 * k : ℕ) : ℝ) / n := by
    have : (0 : ℝ) < ((2 * k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * k)
    positivity
  have hexpsum : (1 : ℝ) / n + ((2 * k : ℕ) : ℝ) / n ≤ 1 := by
    rw [← add_div, div_le_one hn_pos]
    have : ((1 + 2 * k : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega : 1 + 2 * k ≤ n)
    push_cast at this ⊢; linarith
  calc |avg (Hs ×ˢ Hs) B| ≤ avg (Hs ×ˢ Hs) (fun hh => |B hh|) := abs_avg_le _ _
    _ ≤ avg (Hs ×ˢ Hs) (fun hh => P0 hh ^ ((1 : ℝ) / n) * Q hh ^ ((2 * k : ℕ) / (n : ℝ))) :=
        avg_le_avg fun hh _ => hpt hh
    _ ≤ avg (Hs ×ˢ Hs) P0 ^ ((1 : ℝ) / n) * avg (Hs ×ˢ Hs) Q ^ ((2 * k : ℕ) / (n : ℝ)) :=
        avg_rpow_mul_rpow_le _ P0 Q (fun hh _ => abs_nonneg _) (fun hh _ => hQ0 hh)
          hexp1 hexp2 hexpsum
    _ = _ := by
        rw [hQ, avg_const_mul]


/-! ### Moving a vertex to the origin -/

/-- The dual ignores the origin vertex. -/
theorem boxDualGen_congr {N m : ℕ} (a : Fin m → ℤ) (S : Fin m → Finset ℤ)
    (G G' : (Fin m → Bool) → ZMod N → ℝ) (h : ∀ ω, ω ≠ (fun _ => false) → G ω = G' ω)
    (x : ZMod N) : boxDualGen a S G x = boxDualGen a S G' x := by
  unfold boxDualGen diffAvg
  congr 1; ext p
  exact prod_congr rfl fun ω hω => by rw [h ω (mem_erase.mp hω).1]

/-- The tuple obtained by putting `f` at the origin and moving `ω₀` to the origin. -/
def shiftT {N D : ℕ} (f : ZMod N → ℝ) (G : (Fin D → Bool) → ZMod N → ℝ) (ω₀ : Fin D → Bool) :
    (Fin D → Bool) → ZMod N → ℝ :=
  fun ω => Function.update G (fun _ => false) f (fun i => xor (ω i) (ω₀ i))

theorem pair_eq_avg_boxInner {N D : ℕ} [NeZero N] {ι : Type*} (Hs : Finset ι)
    (a : ι → Fin D → ℤ) (S : Fin D → Finset ℤ) (f : ZMod N → ℝ)
    (G : (Fin D → Bool) → ZMod N → ℝ) :
    pair Hs a S f G = avg Hs (fun h => boxInner (a h) S (Function.update G (fun _ => false) f)) := by
  unfold pair AD
  simp_rw [← avg_const_mul]
  rw [avg_comm]
  congr 1; ext h
  exact avg_mul_boxDualGen_eq_boxInner (a h) S f G

/-- **Moving `ω₀` to the origin**: `⟨f, E_h 𝒟_h G⟩ = E_x G_{ω₀}(x) · E_h 𝒟_h(shiftT f G ω₀)(x)`. -/
theorem pair_shift {N D : ℕ} [NeZero N] {ι : Type*} (Hs : Finset ι)
    (a : ι → Fin D → ℤ) (S : Fin D → Finset ℤ) (f : ZMod N → ℝ)
    (G : (Fin D → Bool) → ZMod N → ℝ) (ω₀ : Fin D → Bool) (hω₀ : ω₀ ≠ (fun _ => false)) :
    pair Hs a S f G = avg univ (fun x => G ω₀ x * AD Hs a S (shiftT f G ω₀) x) := by
  rw [pair_eq_avg_boxInner]
  have h0 : shiftT f G ω₀ (fun _ => false) = G ω₀ := by
    unfold shiftT
    have : (fun i => xor ((fun _ : Fin D => false) i) (ω₀ i)) = ω₀ := by ext i; simp
    rw [this, Function.update_of_ne hω₀]
  have hR : avg univ (fun x => G ω₀ x * AD Hs a S (shiftT f G ω₀) x) =
      avg Hs (fun h => boxInner (a h) S
        (Function.update (shiftT f G ω₀) (fun _ => false) (G ω₀))) := by
    unfold AD
    simp_rw [← avg_const_mul]
    rw [avg_comm]
    congr 1; ext h
    exact avg_mul_boxDualGen_eq_boxInner (a h) S (G ω₀) (shiftT f G ω₀)
  rw [hR]
  congr 1; ext h
  rw [← h0, Function.update_eq_self]
  exact boxInner_xor_vertex (a h) S _ ω₀

theorem shiftT_update {N D : ℕ} (f : ZMod N → ℝ) (G : (Fin D → Bool) → ZMod N → ℝ)
    (ω₀ : Fin D → Bool) (_hω₀ : ω₀ ≠ (fun _ => false)) (g : ZMod N → ℝ) :
    ∀ ω, ω ≠ (fun _ => false) → shiftT f (Function.update G ω₀ g) ω₀ ω = shiftT f G ω₀ ω := by
  intro ω hω
  unfold shiftT
  set ω' : Fin D → Bool := fun i => xor (ω i) (ω₀ i)
  have hne : ω' ≠ ω₀ := by
    intro h; apply hω; ext i
    have := congrFun h i
    simp only [ω'] at this
    revert this; cases ω i <;> cases ω₀ i <;> simp
  by_cases hz : ω' = fun _ => false
  · rw [hz, Function.update_self, Function.update_self]
  · rw [Function.update_of_ne hz, Function.update_of_ne hz, Function.update_of_ne hne]

/-- `⟨f, E_h 𝒟_h (update G ω₀ g)⟩ = E_x g(x) · E_h 𝒟_h(shiftT f G ω₀)(x)`. -/
theorem pair_update_shift {N D : ℕ} [NeZero N] {ι : Type*} (Hs : Finset ι)
    (a : ι → Fin D → ℤ) (S : Fin D → Finset ℤ) (f : ZMod N → ℝ)
    (G : (Fin D → Bool) → ZMod N → ℝ) (ω₀ : Fin D → Bool) (hω₀ : ω₀ ≠ (fun _ => false))
    (g : ZMod N → ℝ) :
    pair Hs a S f (Function.update G ω₀ g) =
      avg univ (fun x => g x * AD Hs a S (shiftT f G ω₀) x) := by
  rw [pair_shift Hs a S f _ ω₀ hω₀, Function.update_self]
  congr 1; ext x; congr 1
  unfold AD; congr 1; ext h
  exact boxDualGen_congr _ _ _ _ (shiftT_update f G ω₀ hω₀ g) x

/-! ### Slot conditions -/

/-- Slots in `U` are bounded by `C (μ + 1)`, the other non-origin slots by `1`. -/
def SlotOK {N D : ℕ} (μ : ZMod N → ℝ) (C : ℝ) (U : Finset (Fin D → Bool))
    (G : (Fin D → Bool) → ZMod N → ℝ) : Prop :=
  ∀ ω, ω ≠ (fun _ => false) → ∀ x,
    (ω ∈ U → |G ω x| ≤ C * (μ x + 1)) ∧ (ω ∉ U → |G ω x| ≤ 1)

theorem SlotOK.bound {N D : ℕ} {μ : ZMod N → ℝ} {C : ℝ} (hμ : ∀ x, 0 ≤ μ x) (hC : 1 ≤ C)
    {U : Finset (Fin D → Bool)} {G : (Fin D → Bool) → ZMod N → ℝ} (h : SlotOK μ C U G) :
    ∀ ω, ω ≠ (fun _ => false) → ∀ x, |G ω x| ≤ C * (μ x + 1) := by
  intro ω hω x
  by_cases hU : ω ∈ U
  · exact (h ω hω x).1 hU
  · have h1 := (h ω hω x).2 hU
    have : (1 : ℝ) ≤ C * (μ x + 1) := by nlinarith [hμ x]
    linarith

theorem shiftT_bound {N D : ℕ} {μ : ZMod N → ℝ} {C : ℝ} (hμ : ∀ x, 0 ≤ μ x) (hC : 1 ≤ C)
    {U : Finset (Fin D → Bool)} {f : ZMod N → ℝ} {G : (Fin D → Bool) → ZMod N → ℝ}
    (hf : ∀ x, |f x| ≤ C * (μ x + 1)) (h : SlotOK μ C U G) (ω₀ : Fin D → Bool) :
    ∀ ω x, |shiftT f G ω₀ ω x| ≤ C * (μ x + 1) := by
  intro ω x
  unfold shiftT
  by_cases hz : (fun i => xor (ω i) (ω₀ i)) = fun _ => false
  · rw [hz, Function.update_self]; exact hf x
  · rw [Function.update_of_ne hz]; exact h.bound hμ hC _ hz x

/-- `|E_h 𝒟_h G| ≤ C^{2^D-1} E_h 𝒟_h(μ+1)` when the non-origin slots are `≤ C (μ+1)`. -/
theorem abs_AD_le {N D : ℕ} {ι : Type*} (Hs : Finset ι) (a : ι → Fin D → ℤ)
    (S : Fin D → Finset ℤ) (μ : ZMod N → ℝ) (C : ℝ) (G : (Fin D → Bool) → ZMod N → ℝ)
    (hG : ∀ ω, ω ≠ (fun _ => false) → ∀ x, |G ω x| ≤ C * (μ x + 1)) (x : ZMod N) :
    |AD Hs a S G x| ≤ C ^ (2 ^ D - 1) * AD Hs a S (fun _ y => μ y + 1) x := by
  unfold AD
  rw [← avg_const_mul]
  refine (abs_avg_le _ _).trans (avg_le_avg fun h _ => ?_)
  rw [← boxDualGen_const_mul]
  exact abs_boxDualGen_le (a h) S G _ hG x

theorem avg_univ_one {N : ℕ} [NeZero N] : avg (univ : Finset (ZMod N)) (fun _ => (1 : ℝ)) = 1 :=
  avg_const univ_nonempty 1

/-- Weighted Cauchy–Schwarz: `(E w|F|)² ≤ (E w)(E w F²)` for `w ≥ 0`. -/
theorem avg_weighted_cs' {α : Type*} (s : Finset α) (w F : α → ℝ) (hw : ∀ x, 0 ≤ w x) :
    avg s (fun x => w x * |F x|) ^ 2 ≤ avg s w * avg s (fun x => w x * F x ^ 2) := by
  have h := avg_cauchy_schwarz s (fun x => Real.sqrt (w x)) (fun x => Real.sqrt (w x) * |F x|)
  have e1 : ∀ x, Real.sqrt (w x) * (Real.sqrt (w x) * |F x|) = w x * |F x| := by
    intro x; rw [← mul_assoc, Real.mul_self_sqrt (hw x)]
  have e2 : ∀ x, Real.sqrt (w x) ^ 2 = w x := fun x => Real.sq_sqrt (hw x)
  have e3 : ∀ x, (Real.sqrt (w x) * |F x|) ^ 2 = w x * F x ^ 2 := by
    intro x; rw [mul_pow, Real.sq_sqrt (hw x), sq_abs]
  simp only [e1, e2, e3] at h
  exact h


/-- `cl1_bound` with the exponents abstracted and monotone in the two averages. -/
theorem cl1_bound' {N D : ℕ} [NeZero N] (hD : 1 ≤ D) {ι : Type*} (Hs : Finset ι)
    (a : ι → Fin D → ℤ) (S : Fin D → Finset ℤ) (μ : ZMod N → ℝ) (hμ : ∀ x, 0 ≤ μ x)
    (C : ℝ) (hC : 0 ≤ C) (G : (Fin D → Bool) → ZMod N → ℝ)
    (hG : ∀ ω, ω ≠ (fun _ => false) → ∀ x, |G ω x| ≤ C * (μ x + 1))
    (n k : ℕ) (hn : n = 2 ^ (D + D)) (hk : k = 2 ^ D - 1) (δ' B2' : ℝ)
    (hδ : avg (Hs ×ˢ Hs) (fun hh =>
      |boxPow (Fin.append (a hh.1) (a hh.2)) (Fin.append S S) (fun x => μ x - 1)|) ≤ δ')
    (hB : avg (Hs ×ˢ Hs) (fun hh =>
      boxPow (Fin.append (a hh.1) (a hh.2)) (Fin.append S S) (fun x => μ x + 1)) ≤ B2') :
    |avg univ (fun x => (μ x - 1) * AD Hs a S G x ^ 2)| ≤
      δ' ^ ((1 : ℝ) / n) * (C ^ n * B2') ^ (((2 * k : ℕ) : ℝ) / n) := by
  subst hn hk
  refine (cl1_bound hD Hs a S μ hμ C hC G hG).trans ?_
  have hP : 0 ≤ avg (Hs ×ˢ Hs) (fun hh =>
      |boxPow (Fin.append (a hh.1) (a hh.2)) (Fin.append S S) (fun x => μ x - 1)|) :=
    avg_nonneg fun _ _ => abs_nonneg _
  have hQ : 0 ≤ avg (Hs ×ˢ Hs) (fun hh =>
      boxPow (Fin.append (a hh.1) (a hh.2)) (Fin.append S S) (fun x => μ x + 1)) :=
    avg_nonneg fun _ _ => boxPow_nonneg_of_nonneg _ _ _ fun x => by linarith [hμ x]
  refine mul_le_mul (Real.rpow_le_rpow hP hδ (by positivity))
    (Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left hB (by positivity))
      (by positivity))
    (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (hP.trans hδ) _)

/-! ### The densification theorem -/

/-- **Densification (abstract, quantitative form of [TZ18, Proposition 3.7, (xas)]).**

Let `D ≥ 1`, `C_m ≥ 1` and bounds `B_0, B_2, B_4 ≥ 0` be fixed. For every number `J` of
"unbounded" slots and every `ε > 0` there are `η_0, δ_0 > 0` (depending only on
`D, C_m, B_0, B_2, B_4, J, ε`) such that the following holds on every `ℤ/Nℤ`, for every finite
family `(a(h))_{h ∈ H_s}` of box directions with common windows `S` (the averaged box
`E_{h} □^D_{a_1(h) S_1, …, a_D(h) S_D}`; in TZ18 `a_i(h) = P_i(h)`, `S_i = [-M, M]`), every
majorant `μ ≥ 0` and every `f` with `|f| ≤ C_m (μ + 1)`:

if (forms-condition inputs) `E μ ≤ B_0`, `E_{h,h'} ‖μ+1‖^{2^{2D}}_{□(h,h')} ≤ B_2`,
`E_x (E_h 𝒟_h(μ+1,…,μ+1))⁴ ≤ B_4` (TZ18 Lemma 3.8) and
`E_{h,h'} |‖μ-1‖^{2^{2D}}_{□(h,h')}| ≤ δ_0` (TZ18 Prop. 3.3, third display), and `f` is
`η_0`-orthogonal to every averaged dual `E_h 𝒟_h(G)` of a `1`-bounded tuple `G`,

then `|E_x f(x) E_h 𝒟_h(G)(x)| ≤ ε` for every tuple `G` whose non-origin slots are bounded by
`1`, except for at most `J` slots bounded by `C_m (μ + 1)`. -/
theorem densify_mixed (D : ℕ) (hD : 1 ≤ D) (Cm B0 B2 B4 : ℝ) (hCm : 1 ≤ Cm) (hB0 : 0 ≤ B0)
    (hB2 : 0 ≤ B2) (hB4 : 0 ≤ B4) (J : ℕ) :
    ∀ ε : ℝ, 0 < ε → ∃ η0 δ0 : ℝ, 0 < η0 ∧ 0 < δ0 ∧
      ∀ (N : ℕ) [NeZero N] (ι : Type) (Hs : Finset ι) (a : ι → Fin D → ℤ)
        (S : Fin D → Finset ℤ) (μ f : ZMod N → ℝ),
        (∀ x, 0 ≤ μ x) → avg univ μ ≤ B0 →
        avg (Hs ×ˢ Hs) (fun hh => boxPow (Fin.append (a hh.1) (a hh.2)) (Fin.append S S)
          (fun x => μ x + 1)) ≤ B2 →
        avg univ (fun x => AD Hs a S (fun _ y => μ y + 1) x ^ 4) ≤ B4 →
        (∀ x, |f x| ≤ Cm * (μ x + 1)) →
        avg (Hs ×ˢ Hs) (fun hh => |boxPow (Fin.append (a hh.1) (a hh.2)) (Fin.append S S)
          (fun x => μ x - 1)|) ≤ δ0 →
        (∀ G : (Fin D → Bool) → ZMod N → ℝ,
          (∀ ω, ω ≠ (fun _ => false) → ∀ x, |G ω x| ≤ 1) → |pair Hs a S f G| ≤ η0) →
        ∀ (U : Finset (Fin D → Bool)) (G : (Fin D → Bool) → ZMod N → ℝ),
          U.card ≤ J → SlotOK μ Cm U G → |pair Hs a S f G| ≤ ε := by
  induction J with
  | zero =>
    intro ε hε
    refine ⟨ε, 1, hε, one_pos, ?_⟩
    intro N _ ι Hs a S μ f _ _ _ _ _ _ h1 U G hU hG
    have hU0 : U = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hU)
    exact h1 G fun ω hω x => (hG ω hω x).2 (by simp [hU0])
  | succ J ih =>
    intro ε hε
    obtain ⟨n, hn⟩ : ∃ n : ℕ, n = 2 ^ (D + D) := ⟨_, rfl⟩
    obtain ⟨k, hk⟩ : ∃ k : ℕ, k = 2 ^ D - 1 := ⟨_, rfl⟩
    have hn0 : 0 < n := by rw [hn]; positivity
    obtain ⟨KQ, hKQ⟩ : ∃ KQ : ℝ, KQ = (Cm ^ n * B2) ^ (((2 * k : ℕ) : ℝ) / n) := ⟨_, rfl⟩
    have hKQ0 : 0 ≤ KQ := by rw [hKQ]; exact Real.rpow_nonneg (by positivity) _
    obtain ⟨K4, hK4⟩ : ∃ K4 : ℝ, K4 = Cm ^ (4 * k) * B4 := ⟨_, rfl⟩
    have hK40 : 0 ≤ K4 := by rw [hK4]; positivity
    have hCm0 : 0 < Cm := by linarith
    obtain ⟨K1, hK1⟩ : ∃ K1 : ℝ, K1 = Cm * (B0 + 1) := ⟨_, rfl⟩
    have hK10 : 0 < K1 := by rw [hK1]; positivity
    obtain ⟨L, hL⟩ : ∃ L : ℝ, L = K1 * Cm := ⟨_, rfl⟩
    have hL0 : 0 < L := by rw [hL]; positivity
    obtain ⟨T, hT⟩ : ∃ T : ℝ, T = 6 * L * K4 / ε ^ 2 + 1 := ⟨_, rfl⟩
    have hTa : 6 * L * K4 / ε ^ 2 ≤ T - 1 := by rw [hT]; linarith
    have hT1 : 1 ≤ T := by
      have : 0 ≤ 6 * L * K4 / ε ^ 2 := by positivity
      linarith
    have hT0 : 0 < T := by linarith
    obtain ⟨e, he⟩ : ∃ e : ℝ, e = ε ^ 2 / (6 * L * T) := ⟨_, rfl⟩
    have he0 : 0 < e := by rw [he]; positivity
    obtain ⟨η1, δ1, hη1, hδ1, hIH⟩ := ih (min e ε) (lt_min he0 hε)
    obtain ⟨c, hc⟩ : ∃ c : ℝ, c = ε ^ 2 / (3 * L * (KQ + 1)) := ⟨_, rfl⟩
    have hc0 : 0 < c := by rw [hc]; positivity
    refine ⟨η1, min δ1 (c ^ n), hη1, lt_min hδ1 (pow_pos hc0 n), ?_⟩
    intro N _ ι Hs a S μ f hμ hB0' hB2' hB4' hf hδ h1 U G hU hG
    have hsmall : ∀ (U' : Finset (Fin D → Bool)) (G' : (Fin D → Bool) → ZMod N → ℝ),
        U'.card ≤ J → SlotOK μ Cm U' G' → |pair Hs a S f G'| ≤ min e ε :=
      hIH N ι Hs a S μ f hμ hB0' hB2' hB4' hf (hδ.trans (min_le_left _ _)) h1
    by_cases hcard : U.card ≤ J
    · exact (hsmall U G hcard hG).trans (min_le_right _ _)
    by_cases hZ : (fun _ => false) ∈ U
    · refine (hsmall (U.erase (fun _ => false)) G ?_ ?_).trans (min_le_right _ _)
      · rw [Finset.card_erase_of_mem hZ]; omega
      · intro ω hω x
        refine ⟨fun hm => (hG ω hω x).1 (Finset.mem_of_mem_erase hm), fun hm => ?_⟩
        exact (hG ω hω x).2 (fun h => hm (Finset.mem_erase.mpr ⟨hω, h⟩))
    obtain ⟨ω0, hω0U⟩ : U.Nonempty := Finset.card_pos.mp (by omega)
    have hω0 : ω0 ≠ (fun _ => false) := fun h => hZ (h ▸ hω0U)
    obtain ⟨F, hF⟩ : ∃ F : ZMod N → ℝ, F = AD Hs a S (shiftT f G ω0) := ⟨_, rfl⟩
    obtain ⟨w, hw⟩ : ∃ w : ZMod N → ℝ, w = fun x => Cm * (μ x + 1) := ⟨_, rfl⟩
    have hw0 : ∀ x, 0 ≤ w x := fun x => by rw [hw]; have := hμ x; positivity
    have hTb : ∀ ω x, |shiftT f G ω0 ω x| ≤ Cm * (μ x + 1) := shiftT_bound hμ hCm hf hG ω0
    -- step 1: |pair| ≤ E w |F|
    have hstep1 : |pair Hs a S f G| ≤ avg univ (fun x => w x * |F x|) := by
      rw [pair_shift Hs a S f G ω0 hω0, ← hF]
      refine (abs_avg_le _ _).trans (avg_le_avg fun x _ => ?_)
      rw [abs_mul, hw]
      exact mul_le_mul_of_nonneg_right ((hG ω0 hω0 x).1 hω0U) (abs_nonneg _)
    -- E w ≤ K1
    have hEw : avg univ w ≤ K1 := by
      have : avg univ w = Cm * (avg univ μ + 1) := by
        rw [hw, avg_const_mul, avg_add, avg_univ_one]
      rw [this, hK1]; exact mul_le_mul_of_nonneg_left (by linarith) hCm0.le
    -- E |F| ≤ e
    have hE1 : avg univ (fun x => |F x|) ≤ e := by
      obtain ⟨sg, hsg⟩ : ∃ sg : ZMod N → ℝ, sg = fun x => if 0 ≤ F x then 1 else -1 := ⟨_, rfl⟩
      have hsgF : ∀ x, sg x * F x = |F x| := by
        intro x; rw [hsg]; dsimp only; split_ifs with h
        · rw [one_mul, abs_of_nonneg h]
        · push Not at h; rw [abs_of_neg h]; ring
      have heq : pair Hs a S f (Function.update G ω0 sg) = avg univ (fun x => |F x|) := by
        rw [pair_update_shift Hs a S f G ω0 hω0 sg, ← hF]
        simp_rw [hsgF]
      have hok : SlotOK μ Cm (U.erase ω0) (Function.update G ω0 sg) := by
        intro ω hω x
        by_cases hωe : ω = ω0
        · subst hωe
          refine ⟨fun hm => absurd hm (Finset.notMem_erase _ _), fun _ => ?_⟩
          rw [Function.update_self, hsg]; dsimp only; split_ifs <;> simp
        · rw [Function.update_of_ne hωe]
          refine ⟨fun hm => (hG ω hω x).1 (Finset.mem_of_mem_erase hm), fun hm => ?_⟩
          exact (hG ω hω x).2 (fun h => hm (Finset.mem_erase.mpr ⟨hωe, h⟩))
      have := hsmall (U.erase ω0) (Function.update G ω0 sg)
        (by rw [Finset.card_erase_of_mem hω0U]; omega) hok
      rw [heq] at this
      exact (le_abs_self _).trans (this.trans (min_le_left _ _))
    -- E F⁴ ≤ K4
    have hE4 : avg univ (fun x => F x ^ 4) ≤ K4 := by
      have hpt : ∀ x, F x ^ 4 ≤ Cm ^ (4 * k) * AD Hs a S (fun _ y => μ y + 1) x ^ 4 := by
        intro x
        have h1 := abs_AD_le Hs a S μ Cm (shiftT f G ω0) (fun ω _ x => hTb ω x) x
        rw [← hF, ← hk] at h1
        calc F x ^ 4 = |F x| ^ 4 := by rw [← abs_pow, abs_of_nonneg (by positivity)]
          _ ≤ (Cm ^ k * AD Hs a S (fun _ y => μ y + 1) x) ^ 4 :=
              pow_le_pow_left₀ (abs_nonneg _) h1 4
          _ = Cm ^ (4 * k) * AD Hs a S (fun _ y => μ y + 1) x ^ 4 := by ring
      calc avg univ (fun x => F x ^ 4)
          ≤ avg univ (fun x => Cm ^ (4 * k) * AD Hs a S (fun _ y => μ y + 1) x ^ 4) :=
            avg_le_avg fun x _ => hpt x
        _ = Cm ^ (4 * k) * avg univ (fun x => AD Hs a S (fun _ y => μ y + 1) x ^ 4) :=
            avg_const_mul _ _ _
        _ ≤ K4 := by rw [hK4]; exact mul_le_mul_of_nonneg_left hB4' (by positivity)
    -- E F² ≤ T e + K4 / T²
    have hE2 : avg univ (fun x => F x ^ 2) ≤ T * e + K4 / T ^ 2 := by
      calc avg univ (fun x => F x ^ 2) ≤ avg univ (fun x => T * |F x| + F x ^ 4 / T ^ 2) :=
            avg_le_avg fun x _ => sq_le_mul_abs_add T (F x) hT0
        _ = T * avg univ (fun x => |F x|) + avg univ (fun x => F x ^ 4) / T ^ 2 := by
            rw [avg_add, avg_const_mul]
            simp_rw [div_eq_mul_inv, mul_comm _ (T ^ 2)⁻¹]
            rw [avg_const_mul]
        _ ≤ T * e + K4 / T ^ 2 := by
            gcongr
    -- (cl-1)
    have hcl1 : |avg univ (fun x => (μ x - 1) * F x ^ 2)| ≤ c * KQ := by
      have h := cl1_bound' hD Hs a S μ hμ Cm hCm0.le (shiftT f G ω0) (fun ω _ x => hTb ω x)
        n k hn hk (c ^ n) B2 (hδ.trans (min_le_right _ _)) hB2'
      rw [← hF, ← hKQ] at h
      have hcn : (c ^ n) ^ ((1 : ℝ) / n) = c := by
        rw [one_div]; exact Real.pow_rpow_inv_natCast hc0.le hn0.ne'
      rw [hcn] at h
      exact h
    -- E w F² ≤ Cm (c KQ + 2 (T e + K4/T²))
    have hEwF : avg univ (fun x => w x * F x ^ 2) ≤ Cm * (c * KQ + 2 * (T * e + K4 / T ^ 2)) := by
      have heq : avg univ (fun x => w x * F x ^ 2) =
          Cm * (avg univ (fun x => (μ x - 1) * F x ^ 2) + 2 * avg univ (fun x => F x ^ 2)) := by
        rw [← avg_const_mul, ← avg_add, ← avg_const_mul]
        congr 1; ext x; rw [hw]; ring
      rw [heq]
      refine mul_le_mul_of_nonneg_left ?_ hCm0.le
      have := (le_abs_self _).trans hcl1
      linarith
    have hEwF0 : 0 ≤ avg univ (fun x => w x * F x ^ 2) :=
      avg_nonneg fun x _ => mul_nonneg (hw0 x) (sq_nonneg _)
    have hcs := avg_weighted_cs' univ w F hw0
    have hfin : K1 * (Cm * (c * KQ + 2 * (T * e + K4 / T ^ 2))) ≤ ε ^ 2 := by
      have e1 : L * (c * KQ) ≤ ε ^ 2 / 3 := by
        have : L * c = ε ^ 2 / 3 / (KQ + 1) := by
          rw [hc]; field_simp
        rw [← mul_assoc, this, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
        nlinarith [sq_nonneg ε]
      have e2 : L * (2 * (T * e)) = ε ^ 2 / 3 := by
        rw [he]; field_simp; ring
      have e3 : L * (2 * (K4 / T ^ 2)) ≤ ε ^ 2 / 3 := by
        have hT2 : 0 < T ^ 2 := by positivity
        rw [show L * (2 * (K4 / T ^ 2)) = 2 * L * K4 / T ^ 2 by ring, div_le_iff₀ hT2]
        have hTT : T ≤ T ^ 2 := by nlinarith
        have h6 : 6 * L * K4 ≤ ε ^ 2 * T := by
          have h' : 6 * L * K4 / ε ^ 2 ≤ T := by linarith
          rw [div_le_iff₀ (by positivity)] at h'; linarith
        have hε2 : 0 ≤ ε ^ 2 := sq_nonneg ε
        nlinarith
      have : K1 * (Cm * (c * KQ + 2 * (T * e + K4 / T ^ 2))) =
          L * (c * KQ) + L * (2 * (T * e)) + L * (2 * (K4 / T ^ 2)) := by
        rw [hL]; ring
      rw [this]; linarith
    have hsq : |pair Hs a S f G| ^ 2 ≤ ε ^ 2 := by
      have h1' : |pair Hs a S f G| ^ 2 ≤ avg univ (fun x => w x * |F x|) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hstep1 2
      have h2' : avg univ w * avg univ (fun x => w x * F x ^ 2) ≤
          K1 * (Cm * (c * KQ + 2 * (T * e + K4 / T ^ 2))) :=
        mul_le_mul hEw hEwF hEwF0 hK10.le
      linarith
    nlinarith [abs_nonneg (pair Hs a S f G)]

/-- **[TZ18, Corollary 3.9, (xas-1)], abstract form.** Under the hypotheses of
`densify_mixed`, `η_0`-orthogonality of `f` (with `|f| ≤ C_m(μ+1)`) to all averaged duals of
`1`-bounded tuples forces `E_h ‖f‖^{2^D}_{□^D(a(h)S)} ≤ ε`. -/
theorem densify_box (D : ℕ) (hD : 1 ≤ D) (Cm B0 B2 B4 : ℝ) (hCm : 1 ≤ Cm) (hB0 : 0 ≤ B0)
    (hB2 : 0 ≤ B2) (hB4 : 0 ≤ B4) :
    ∀ ε : ℝ, 0 < ε → ∃ η0 δ0 : ℝ, 0 < η0 ∧ 0 < δ0 ∧
      ∀ (N : ℕ) [NeZero N] (ι : Type) (Hs : Finset ι) (a : ι → Fin D → ℤ)
        (S : Fin D → Finset ℤ) (μ f : ZMod N → ℝ),
        (∀ x, 0 ≤ μ x) → avg univ μ ≤ B0 →
        avg (Hs ×ˢ Hs) (fun hh => boxPow (Fin.append (a hh.1) (a hh.2)) (Fin.append S S)
          (fun x => μ x + 1)) ≤ B2 →
        avg univ (fun x => AD Hs a S (fun _ y => μ y + 1) x ^ 4) ≤ B4 →
        (∀ x, |f x| ≤ Cm * (μ x + 1)) →
        avg (Hs ×ˢ Hs) (fun hh => |boxPow (Fin.append (a hh.1) (a hh.2)) (Fin.append S S)
          (fun x => μ x - 1)|) ≤ δ0 →
        (∀ G : (Fin D → Bool) → ZMod N → ℝ,
          (∀ ω, ω ≠ (fun _ => false) → ∀ x, |G ω x| ≤ 1) → |pair Hs a S f G| ≤ η0) →
        avg Hs (fun h => boxPow (a h) S f) ≤ ε := by
  intro ε hε
  obtain ⟨η0, δ0, hη0, hδ0, H⟩ := densify_mixed D hD Cm B0 B2 B4 hCm hB0 hB2 hB4 (2 ^ D) ε hε
  refine ⟨η0, δ0, hη0, hδ0, ?_⟩
  intro N _ ι Hs a S μ f hμ h0 h2 h4 hf hδ h1
  have hU : ((univ : Finset (Fin D → Bool)).erase (fun _ => false)).card ≤ 2 ^ D := by
    rw [card_erase_cube]; exact Nat.sub_le _ _
  have hok : SlotOK μ Cm ((univ : Finset (Fin D → Bool)).erase (fun _ => false))
      (fun _ => f) := by
    intro ω hω x
    exact ⟨fun _ => hf x, fun hm => absurd (mem_erase.mpr ⟨hω, mem_univ _⟩) hm⟩
  have hP := H N ι Hs a S μ f hμ h0 h2 h4 hf hδ h1 _ (fun _ => f) hU hok
  have heq : pair Hs a S f (fun _ => f) = avg Hs (fun h => boxPow (a h) S f) := by
    rw [pair_eq_avg_boxInner]
    congr 1; ext h
    have hupd : Function.update (fun _ : Fin D → Bool => f) (fun _ => false) f = fun _ => f :=
      Function.update_eq_self_iff.mpr rfl
    rw [hupd]; rfl
  rw [heq] at hP
  exact (le_abs_self _).trans hP

end H4P.HL.E.T1Core.Densify

#print axioms H4P.HL.E.T1Core.Densify.densify_mixed
#print axioms H4P.HL.E.T1Core.Densify.densify_box
#print axioms H4P.HL.E.T1Core.Densify.cl1_bound
