import Mathlib
import DigitSums.H1.Defs

open Finset
open scoped BigOperators
noncomputable section
namespace DigitSums.H1

/-- Second largest entry of a 4-tuple of naturals. -/
def secondLargest (e : Fin 4 → ℕ) : ℕ :=
  ((List.ofFn e).mergeSort (fun a b => decide (b ≤ a))).getD 1 0

/-- `B2`: product over primes of `ℓ^(second largest valuation among the a_j)`. -/
def B2 (a : Fin 4 → ℕ) : ℕ :=
  ∏ ℓ ∈ (∏ j, a j).primeFactors, ℓ ^ secondLargest (fun j => (a j).factorization ℓ)

namespace FibreQ5Aux

/-- At least two coordinates are `≥ secondLargest`. -/
lemma secondLargest_two (e : Fin 4 → ℕ) :
    ∃ j k, j ≠ k ∧ secondLargest e ≤ e j ∧ secondLargest e ≤ e k := by
  set le : ℕ → ℕ → Bool := fun a b => decide (b ≤ a) with hle
  have hperm := List.mergeSort_perm (List.ofFn e) le
  have htrans : ∀ a b c : ℕ, le a b → le b c → le a c := by
    intro a b c h1 h2; simp only [hle, decide_eq_true_eq] at *; omega
  have htotal : ∀ a b : ℕ, (le a b || le b a) := by
    intro a b; simp only [hle, Bool.or_eq_true, decide_eq_true_eq]; omega
  have hsort : ((List.ofFn e).mergeSort le).Pairwise (fun a b => le a b = true) :=
    List.pairwise_mergeSort htrans htotal (List.ofFn e)
  have hlen : ((List.ofFn e).mergeSort le).length = 4 := by
    rw [hperm.length_eq]; simp
  have hcnt := hperm.countP_eq (fun v => decide (secondLargest e ≤ v))
  unfold secondLargest at hcnt ⊢
  rw [← hle] at hcnt ⊢
  generalize ((List.ofFn e).mergeSort le) = l at hsort hlen hcnt ⊢
  match l, hsort, hlen with
  | [x0, x1, x2, x3], hsort, _ =>
    have h01 : x1 ≤ x0 := by
      have := List.rel_of_pairwise_cons hsort (List.mem_cons_self ..)
      simpa [hle] using this
    simp only [List.getD_cons_succ, List.getD_cons_zero] at hcnt ⊢
    have hof : List.ofFn e = [e 0, e 1, e 2, e 3] := by
      simp only [List.ofFn_succ, List.ofFn_zero]; rfl
    rw [hof] at hcnt
    simp only [List.countP_cons, List.countP_nil] at hcnt
    simp only [h01, le_refl, decide_true, if_true] at hcnt
    by_cases c0 : x1 ≤ e 0 <;> by_cases c1 : x1 ≤ e 1 <;> by_cases c2 : x1 ≤ e 2 <;>
      by_cases c3 : x1 ≤ e 3 <;>
      first
      | exact ⟨0, 1, by decide, c0, c1⟩ | exact ⟨0, 2, by decide, c0, c2⟩
      | exact ⟨0, 3, by decide, c0, c3⟩ | exact ⟨1, 2, by decide, c1, c2⟩
      | exact ⟨1, 3, by decide, c1, c3⟩ | exact ⟨2, 3, by decide, c2, c3⟩
      | (simp only [decide_eq_true_eq, c0, c1, c2, c3, if_true, if_false] at hcnt
         split_ifs at hcnt <;> omega)

/-- Prime powers dividing: if each `ℓ ^ s ℓ` divides `M`, so does the product (distinct primes). -/
lemma prod_primePow_dvd (s : Finset ℕ) (hs : ∀ ℓ ∈ s, ℓ.Prime) (f : ℕ → ℕ) (M : ℕ)
    (h : ∀ ℓ ∈ s, ℓ ^ f ℓ ∣ M) : (∏ ℓ ∈ s, ℓ ^ f ℓ) ∣ M := by
  have : ((∏ ℓ ∈ s, ℓ ^ f ℓ : ℕ) : ℤ) ∣ (M : ℤ) := by
    push_cast
    apply Finset.prod_dvd_of_coprime
    · intro x hx y hy hxy
      simp only [Function.onFun]
      rw [Int.isCoprime_iff_gcd_eq_one]
      have := Nat.coprime_pow_primes (f x) (f y) (hs x hx) (hs y hy) hxy
      simpa [Int.gcd] using this
    · intro ℓ hℓ
      exact_mod_cast h ℓ hℓ
  exact_mod_cast this

/-- The arithmetic core: pairwise conditions give `B2 ∣ M * gcd(B2, P)`. -/
lemma B2_dvd (a : Fin 4 → ℕ) (ha : ∀ j, 1 ≤ a j) (p : Fin 4 → ℤ) (M : ℕ)
    (hpair : ∀ j k, j ≠ k → Nat.gcd (a j) (a k) ∣ M * (p j - p k).natAbs) :
    B2 a ∣ M * Nat.gcd (B2 a) (∏ jk ∈ (Finset.univ.filter (fun jk : Fin 4 × Fin 4 => jk.1 < jk.2)),
            (p jk.1 - p jk.2).natAbs) := by
  set P := ∏ jk ∈ (Finset.univ.filter (fun jk : Fin 4 × Fin 4 => jk.1 < jk.2)),
            (p jk.1 - p jk.2).natAbs with hP
  have hdP : ∀ j k, j ≠ k → (p j - p k).natAbs ∣ P := by
    intro j k hjk
    rcases lt_or_gt_of_ne hjk with h | h
    · exact Finset.dvd_prod_of_mem (fun jk : Fin 4 × Fin 4 => (p jk.1 - p jk.2).natAbs)
        (Finset.mem_filter.2 ⟨Finset.mem_univ (j, k), h⟩ :
          (j, k) ∈ Finset.univ.filter (fun jk : Fin 4 × Fin 4 => jk.1 < jk.2))
    · have := Finset.dvd_prod_of_mem (fun jk : Fin 4 × Fin 4 => (p jk.1 - p jk.2).natAbs)
        (Finset.mem_filter.2 ⟨Finset.mem_univ (k, j), h⟩ :
          (k, j) ∈ Finset.univ.filter (fun jk : Fin 4 × Fin 4 => jk.1 < jk.2))
      rw [hP]; rwa [← Int.natAbs_neg, neg_sub] at this
  have h1 : B2 a ∣ M * P := by
    unfold B2
    apply prod_primePow_dvd _ (fun ℓ hℓ => Nat.prime_of_mem_primeFactors hℓ)
    intro ℓ hℓ
    have hpr := Nat.prime_of_mem_primeFactors hℓ
    obtain ⟨j, k, hjk, hj, hk⟩ := secondLargest_two (fun j => (a j).factorization ℓ)
    have hj' : ℓ ^ secondLargest (fun j => (a j).factorization ℓ) ∣ a j :=
      (hpr.pow_dvd_iff_le_factorization (by have := ha j; omega)).2 hj
    have hk' : ℓ ^ secondLargest (fun j => (a j).factorization ℓ) ∣ a k :=
      (hpr.pow_dvd_iff_le_factorization (by have := ha k; omega)).2 hk
    exact (Nat.dvd_gcd hj' hk').trans ((hpair j k hjk).trans (Nat.mul_dvd_mul_left M (hdP j k hjk)))
  have h2 : B2 a ∣ M * B2 a := Dvd.intro_left M rfl
  have := Nat.dvd_gcd h1 h2
  rw [Nat.gcd_mul_left, Nat.gcd_comm] at this
  exact this

/-! ### The group-theoretic part -/

/-- `L = lcm a`. -/
def Lc (a : Fin 4 → ℕ) : ℕ := Finset.univ.lcm a

lemma dvd_Lc (a : Fin 4 → ℕ) (j : Fin 4) : a j ∣ Lc a := Finset.dvd_lcm (Finset.mem_univ j)

/-- `n ↦ n * (L / a_j)` from `ℤ` to `ZMod L`. -/
def psi (a : Fin 4 → ℕ) (j : Fin 4) : ℤ →+ ZMod (Lc a) :=
  (AddMonoidHom.mulRight ((Lc a / a j : ℕ) : ZMod (Lc a))).comp (Int.castAddHom (ZMod (Lc a)))

lemma psi_apply (a : Fin 4 → ℕ) (j : Fin 4) (n : ℤ) :
    psi a j n = (n : ZMod (Lc a)) * ((Lc a / a j : ℕ) : ZMod (Lc a)) := rfl

lemma psi_aj (a : Fin 4 → ℕ) (j : Fin 4) : psi a j (a j) = 0 := by
  rw [psi_apply, Int.cast_natCast, ← Nat.cast_mul, Nat.mul_div_cancel' (dvd_Lc a j),
    ZMod.natCast_self]

/-- `ZMod a_j → ZMod L`, `x ↦ x * (L / a_j)`. -/
def phi (a : Fin 4 → ℕ) (j : Fin 4) : ZMod (a j) →+ ZMod (Lc a) :=
  ZMod.lift (a j) ⟨psi a j, psi_aj a j⟩

lemma phi_intCast (a : Fin 4 → ℕ) (j : Fin 4) (n : ℤ) :
    phi a j (n : ZMod (a j)) = (n : ZMod (Lc a)) * ((Lc a / a j : ℕ) : ZMod (Lc a)) := by
  simp only [phi, ZMod.lift_coe]; rfl

lemma phi_natCast (a : Fin 4 → ℕ) (j : Fin 4) (n : ℕ) :
    phi a j (n : ZMod (a j)) = (n : ZMod (Lc a)) * ((Lc a / a j : ℕ) : ZMod (Lc a)) := by
  have := phi_intCast a j (n : ℤ)
  simpa using this

def F1 (a : Fin 4 → ℕ) : (∀ j, ZMod (a j)) →+ ZMod (Lc a) :=
  ∑ j, (phi a j).comp (Pi.evalAddMonoidHom (fun j => ZMod (a j)) j)

def F2 (a : Fin 4 → ℕ) (p : Fin 4 → ℤ) : (∀ j, ZMod (a j)) →+ ZMod (Lc a) :=
  ∑ j, p j • (phi a j).comp (Pi.evalAddMonoidHom (fun j => ZMod (a j)) j)

lemma F1_apply (a : Fin 4 → ℕ) (z : ∀ j, ZMod (a j)) : F1 a z = ∑ j, phi a j (z j) := by
  simp [F1]

lemma F2_apply (a : Fin 4 → ℕ) (p : Fin 4 → ℤ) (z : ∀ j, ZMod (a j)) :
    F2 a p z = ∑ j, p j • phi a j (z j) := by
  simp [F2]

lemma F1_single (a : Fin 4 → ℕ) (j : Fin 4) (x : ZMod (a j)) :
    F1 a (Pi.single j x) = phi a j x := by
  rw [F1_apply, Finset.sum_eq_single j]
  · simp
  · intro i _ hi; rw [Pi.single_eq_of_ne hi, map_zero]
  · simp

lemma F2_single (a : Fin 4 → ℕ) (p : Fin 4 → ℤ) (j : Fin 4) (x : ZMod (a j)) :
    F2 a p (Pi.single j x) = p j • phi a j x := by
  rw [F2_apply, Finset.sum_eq_single j]
  · simp
  · intro i _ hi; rw [Pi.single_eq_of_ne hi, map_zero, smul_zero]
  · simp

lemma div_mul_div_eq {d a L : ℕ} (hd : 0 < d) (ha : 0 < a) (hda : d ∣ a) (haL : a ∣ L) :
    (a / d) * (L / a) = L / d := by
  obtain ⟨u, rfl⟩ := hda
  obtain ⟨v, rfl⟩ := haL
  rw [Nat.mul_div_cancel_left _ hd, Nat.mul_div_cancel_left _ ha, mul_assoc,
    Nat.mul_div_cancel_left _ hd]

/-- Rational congruence to integer divisibility. -/
lemma sum_rat (a : Fin 4 → ℕ) (ha : ∀ j, 1 ≤ a j) (c x y : Fin 4 → ℤ) (U : ℚ) (zx zy : ℤ)
    (hx : ∑ j, (c j : ℚ) * x j / a j = U + zx) (hy : ∑ j, (c j : ℚ) * y j / a j = U + zy) :
    ∑ j, c j * (x j - y j) * ((Lc a / a j : ℕ) : ℤ) = (Lc a : ℤ) * (zx - zy) := by
  have key : ((∑ j, c j * (x j - y j) * ((Lc a / a j : ℕ) : ℤ) : ℤ) : ℚ)
      = (Lc a : ℚ) * (∑ j, (c j : ℚ) * x j / a j) - (Lc a : ℚ) * (∑ j, (c j : ℚ) * y j / a j) := by
    simp only [Int.cast_sum, Int.cast_mul, Int.cast_sub, Int.cast_natCast]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    have haj : (a j : ℚ) ≠ 0 := by have := ha j; positivity
    rw [Nat.cast_div (dvd_Lc a j) haj]
    field_simp
  rw [hx, hy] at key
  have : ((∑ j, c j * (x j - y j) * ((Lc a / a j : ℕ) : ℤ) : ℤ) : ℚ) = (((Lc a : ℤ) * (zx - zy) : ℤ) : ℚ) := by
    rw [key]; push_cast; ring
  exact_mod_cast this

lemma iota_sub (a : Fin 4 → ℕ) (x y : Fin 4 → ℕ) (j : Fin 4) :
    ((fun j => (x j : ZMod (a j))) - (fun j => (y j : ZMod (a j)))) j
      = (((x j : ℤ) - (y j : ℤ) : ℤ) : ZMod (a j)) := by
  simp

lemma F_iota_sub (a : Fin 4 → ℕ) (ha : ∀ j, 1 ≤ a j) (c : Fin 4 → ℤ) (x y : Fin 4 → ℕ) (U : ℚ)
    (zx zy : ℤ)
    (hx : ∑ j, (c j : ℚ) * (x j : ℤ) / a j = U + zx) (hy : ∑ j, (c j : ℚ) * (y j : ℤ) / a j = U + zy) :
    ∑ j, c j • phi a j (((fun j => (x j : ZMod (a j))) - (fun j => (y j : ZMod (a j)))) j) = 0 := by
  have h := sum_rat a ha c (fun j => (x j : ℤ)) (fun j => (y j : ℤ)) U zx zy hx hy
  simp only [iota_sub, phi_intCast, zsmul_eq_mul]
  have : ((∑ j, c j * ((x j : ℤ) - y j) * ((Lc a / a j : ℕ) : ℤ) : ℤ) : ZMod (Lc a)) = 0 := by
    rw [h, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact dvd_mul_right _ _
  rw [← this]
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_sub, Int.cast_natCast]
  apply Finset.sum_congr rfl; intro j _; ring

end FibreQ5Aux

open Classical FibreQ5Aux in
theorem fibre_q5 (a : Fin 4 → ℕ) (ha : ∀ j, 1 ≤ a j) (p : Fin 4 → ℤ) (hp : Function.Injective p)
    (U V : ℚ) :
    ((Fintype.piFinset (fun j => Finset.range (a j))).filter (fun x : Fin 4 → ℕ =>
        (∃ z : ℤ, ∑ j, (x j : ℚ) / a j = U + z) ∧
        (∃ z : ℤ, ∑ j, (p j : ℚ) * x j / a j = V + z))).card * B2 a
      ≤ ((∏ j, a j) / (Finset.univ.lcm a)) *
          Nat.gcd (B2 a) (∏ jk ∈ (Finset.univ.filter (fun jk : Fin 4 × Fin 4 => jk.1 < jk.2)),
            (p jk.1 - p jk.2).natAbs) := by
  classical
  haveI : ∀ j, NeZero (a j) := fun j => ⟨by have := ha j; omega⟩
  have hL0 : Lc a ≠ 0 := by
    simp only [Lc, ne_eq, Finset.lcm_eq_zero_iff, Finset.mem_univ, true_and, not_exists]
    intro j; have := ha j; omega
  haveI : NeZero (Lc a) := ⟨hL0⟩
  set S := (Fintype.piFinset (fun j => Finset.range (a j))).filter (fun x : Fin 4 → ℕ =>
        (∃ z : ℤ, ∑ j, (x j : ℚ) / a j = U + z) ∧
        (∃ z : ℤ, ∑ j, (p j : ℚ) * x j / a j = V + z)) with hS
  set P := ∏ jk ∈ (Finset.univ.filter (fun jk : Fin 4 × Fin 4 => jk.1 < jk.2)),
            (p jk.1 - p jk.2).natAbs with hP
  let Kf : Finset (∀ j, ZMod (a j)) :=
    Finset.univ.filter (fun z => F1 a z = 0 ∧ F2 a p z = 0)
  -- step 1: the fibre injects into the kernel
  have hSK : S.card ≤ Kf.card := by
    rcases S.eq_empty_or_nonempty with h | ⟨y, hy⟩
    · simp [h]
    · have hy' := (Finset.mem_filter.1 hy)
      obtain ⟨⟨zy, hzy⟩, ⟨wy, hwy⟩⟩ := hy'.2
      apply Finset.card_le_card_of_injOn
        (fun x => (fun j => (x j : ZMod (a j))) - (fun j => (y j : ZMod (a j))))
      · intro x hx
        have hx' := Finset.mem_filter.1 hx
        obtain ⟨⟨zx, hzx⟩, ⟨wx, hwx⟩⟩ := hx'.2
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq, Kf]
        constructor
        · rw [F1_apply]
          have := F_iota_sub a ha (fun _ => 1) x y U zx zy (by simpa using hzx) (by simpa using hzy)
          simpa using this
        · rw [F2_apply]
          exact F_iota_sub a ha p x y V wx wy (by simpa using hwx) (by simpa using hwy)
      · intro x hx x' hx' hxx'
        have hx1 := (Fintype.mem_piFinset.1 (Finset.mem_filter.1 hx).1)
        have hx2 := (Fintype.mem_piFinset.1 (Finset.mem_filter.1 hx').1)
        have hxx := sub_left_injective hxx'
        funext j
        have := congrFun hxx j
        have h1 := Finset.mem_range.1 (hx1 j)
        have h2 := Finset.mem_range.1 (hx2 j)
        have := congrArg ZMod.val this
        rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at this
  -- step 2: kernel inside K1
  let h2 : (F1 a).ker →+ ZMod (Lc a) := (F2 a p).comp (F1 a).ker.subtype
  have hK : Kf.card * Nat.card h2.range = Nat.card (F1 a).ker := by
    rw [← AddSubgroup.card_ker_mul_card_range h2]
    congr 1
    rw [← Nat.card_eq_finsetCard]
    symm
    exact Nat.card_congr
      { toFun := fun w => ⟨w.1.1, by
          simp only [Kf, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨(AddMonoidHom.mem_ker).1 w.1.2, (AddMonoidHom.mem_ker).1 w.2⟩⟩
        invFun := fun z => ⟨⟨z.1, (AddMonoidHom.mem_ker).2
            (by have := z.2; simp only [Kf, Finset.mem_filter, Finset.mem_univ, true_and] at this
                exact this.1)⟩,
          (AddMonoidHom.mem_ker).2
            (by have := z.2; simp only [Kf, Finset.mem_filter, Finset.mem_univ, true_and] at this
                exact this.2)⟩
        left_inv := fun w => rfl
        right_inv := fun z => rfl }
  -- step 3: |K1| = D / L
  have hK1 : Nat.card (F1 a).ker * Nat.card (F1 a).range = ∏ j, a j := by
    rw [AddSubgroup.card_ker_mul_card_range, Nat.card_pi]
    simp [Nat.card_zmod]
  have hL1 : Lc a ∣ Nat.card (F1 a).range := by
    apply Finset.lcm_dvd
    intro j _
    have hmem : F1 a (Pi.single j 1) ∈ (F1 a).range := AddMonoidHom.mem_range.2 ⟨_, rfl⟩
    have h0 := addOrderOf_dvd_iff_nsmul_eq_zero.1 (AddSubgroup.addOrderOf_dvd_natCard _ hmem)
    rw [F1_single, show (1 : ZMod (a j)) = ((1 : ℕ) : ZMod (a j)) by simp, phi_natCast,
      nsmul_eq_mul, Nat.cast_one, one_mul, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff] at h0
    have hpos : 0 < Lc a / a j := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hL0) (dvd_Lc a j))
      (by have := ha j; omega)
    apply Nat.dvd_of_mul_dvd_mul_right hpos
    rwa [Nat.mul_div_cancel' (dvd_Lc a j)]
  -- step 4: pair condition
  have hpair : ∀ j k, j ≠ k → Nat.gcd (a j) (a k) ∣ Nat.card h2.range * (p j - p k).natAbs := by
    intro j k hjk
    set d := Nat.gcd (a j) (a k) with hd
    have hdpos : 0 < d := Nat.gcd_pos_of_pos_left _ (by have := ha j; omega)
    have hdL : d ∣ Lc a := (Nat.gcd_dvd_left _ _).trans (dvd_Lc a j)
    have ej : (a j / d) * (Lc a / a j) = Lc a / d :=
      div_mul_div_eq hdpos (by have := ha j; omega) (Nat.gcd_dvd_left _ _) (dvd_Lc a j)
    have ek : (a k / d) * (Lc a / a k) = Lc a / d :=
      div_mul_div_eq hdpos (by have := ha k; omega) (Nat.gcd_dvd_right _ _) (dvd_Lc a k)
    let w : ∀ i, ZMod (a i) :=
      Pi.single j ((a j / d : ℕ) : ZMod (a j)) - Pi.single k ((a k / d : ℕ) : ZMod (a k))
    have hw1 : F1 a w = 0 := by
      simp only [w, map_sub, F1_single, phi_natCast]
      rw [← Nat.cast_mul, ← Nat.cast_mul, ej, ek, sub_self]
    have hw2 : F2 a p w = (((p j - p k) * ((Lc a / d : ℕ) : ℤ) : ℤ) : ZMod (Lc a)) := by
      simp only [w, map_sub, F2_single, phi_natCast]
      rw [← Nat.cast_mul, ← Nat.cast_mul, ej, ek, zsmul_eq_mul, zsmul_eq_mul]
      simp only [Int.cast_mul, Int.cast_sub, Int.cast_natCast]; ring
    have hmem : h2 ⟨w, (AddMonoidHom.mem_ker).2 hw1⟩ ∈ h2.range := AddMonoidHom.mem_range.2 ⟨_, rfl⟩
    have h0 := addOrderOf_dvd_iff_nsmul_eq_zero.1 (AddSubgroup.addOrderOf_dvd_natCard _ hmem)
    have hv : h2 ⟨w, (AddMonoidHom.mem_ker).2 hw1⟩ = F2 a p w := rfl
    rw [hv, hw2, nsmul_eq_mul, ← Int.cast_natCast, ← Int.cast_mul,
      ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
    have hLd : (Lc a : ℤ) = (d : ℤ) * ((Lc a / d : ℕ) : ℤ) := by
      exact_mod_cast (Nat.mul_div_cancel' hdL).symm
    have hne : ((Lc a / d : ℕ) : ℤ) ≠ 0 := by
      have : 0 < Lc a / d := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hL0) hdL) hdpos
      omega
    rw [hLd, show ((Nat.card h2.range : ℕ) : ℤ) * ((p j - p k) * ((Lc a / d : ℕ) : ℤ))
        = ((Nat.card h2.range : ℤ) * (p j - p k)) * ((Lc a / d : ℕ) : ℤ) by ring] at h0
    have h3 := Int.dvd_of_mul_dvd_mul_right hne h0
    have h4 := Int.natAbs_dvd_natAbs.2 h3
    simpa [Int.natAbs_mul] using h4
  have hdvd := B2_dvd a ha p (Nat.card h2.range) hpair
  have hB2pos : 0 < B2 a := by
    unfold B2
    exact Finset.prod_pos (fun ℓ hℓ => pow_pos (Nat.prime_of_mem_primeFactors hℓ).pos _)
  have hm2pos : 0 < Nat.card h2.range := Nat.card_pos
  have hgpos : 0 < Nat.gcd (B2 a) P := Nat.gcd_pos_of_pos_left _ hB2pos
  have hle1 : B2 a ≤ Nat.card h2.range * Nat.gcd (B2 a) P := Nat.le_of_dvd (by positivity) hdvd
  have hm1pos : 0 < Nat.card (F1 a).range := Nat.card_pos
  have hK1le : Nat.card (F1 a).ker ≤ (∏ j, a j) / Lc a := by
    rw [Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hL0)]
    calc Nat.card (F1 a).ker * Lc a ≤ Nat.card (F1 a).ker * Nat.card (F1 a).range :=
          Nat.mul_le_mul_left _ (Nat.le_of_dvd hm1pos hL1)
      _ = _ := hK1
  calc S.card * B2 a ≤ Kf.card * (Nat.card h2.range * Nat.gcd (B2 a) P) :=
        Nat.mul_le_mul hSK hle1
    _ = Nat.card (F1 a).ker * Nat.gcd (B2 a) P := by rw [← hK, mul_assoc]
    _ ≤ ((∏ j, a j) / (Finset.univ.lcm a)) * Nat.gcd (B2 a) P :=
        Nat.mul_le_mul_right _ hK1le

end DigitSums.H1
