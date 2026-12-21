import DigitSums.H1.D1220.B3PerCyl
import DigitSums.H1.D1220.B3PCFProd

/-!
# D1220 / (b3): PCF-4 instantiation, `ThetaShape` of a product of per-factor trigonometric sums

Frequencies of `prodList` of factor lists `Θ_k` (each frequency `c/(r0 b^{j_k})`, `|c| ≤ Cmax`) are
`Σ_k c_k/(r0 b^{j_k})`; collecting equal `j` gives `ThetaShape`.
-/

namespace D1220.B3

open SpecB1B5
open scoped BigOperators Classical
open Finset

/-- Frequencies of a product: one integer numerator per factor. -/
theorem freq_prodList_shape (r0 b : ℕ) (Cmax : ℝ) :
    ∀ L : List (ℕ × List (ℂ × ℝ)),
      (∀ q ∈ L, ∀ p ∈ q.2, ∃ c : ℤ, |(c : ℝ)| ≤ Cmax ∧ p.2 = c / ((r0 : ℝ) * (b : ℝ) ^ q.1)) →
      ∀ p ∈ prodList (L.map Prod.snd), ∃ cs : List ℤ, cs.length = L.length ∧
        (∀ c ∈ cs, |(c : ℝ)| ≤ Cmax) ∧
        p.2 = (((L.map Prod.fst).zip cs).map fun q => (q.2 : ℝ) / ((r0 : ℝ) * (b : ℝ) ^ q.1)).sum := by
  intro L
  induction L with
  | nil =>
    intro _ p hp
    simp only [List.map_nil, prodList, List.mem_singleton] at hp
    subst hp
    exact ⟨[], rfl, by simp, by simp⟩
  | cons q L ih =>
    intro h p hp
    simp only [List.map_cons, prodList] at hp
    obtain ⟨a, ha, b', hb', hab⟩ := freq_prodT _ _ p hp
    obtain ⟨c0, hc0, ha2⟩ := h q (List.mem_cons_self) a ha
    obtain ⟨cs, hl, hcs, hb2⟩ := ih (fun q' hq' => h q' (List.mem_cons_of_mem _ hq')) b' hb'
    refine ⟨c0 :: cs, by simp [hl], ?_, ?_⟩
    · intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact hc0
      · exact hcs c hc
    · rw [hab, ha2, hb2]; simp

/-- Collecting a list of `(j, c)` pairs into a finset of `j`'s with one numerator each. -/
theorem collect_pairs (w : ℕ → ℝ) (Cmax : ℝ) (hC : 0 ≤ Cmax) :
    ∀ P : List (ℕ × ℤ), (∀ q ∈ P, |(q.2 : ℝ)| ≤ Cmax) →
      ∃ (S : Finset ℕ) (c : ℕ → ℤ), (∀ j ∈ S, j ∈ P.map Prod.fst) ∧
        (∀ j ∈ S, |(c j : ℝ)| ≤ P.length * Cmax) ∧
        (P.map fun q => (q.2 : ℝ) * w q.1).sum = ∑ j ∈ S, (c j : ℝ) * w j := by
  intro P
  induction P with
  | nil => intro _; exact ⟨∅, fun _ => 0, by simp, by simp, by simp⟩
  | cons q P ih =>
    intro h
    obtain ⟨S, c, hS, hc, hsum⟩ := ih (fun q' hq' => h q' (List.mem_cons_of_mem _ hq'))
    have hq := h q (List.mem_cons_self)
    by_cases hj : q.1 ∈ S
    · refine ⟨S, Function.update c q.1 (c q.1 + q.2), ?_, ?_, ?_⟩
      · intro j hjS; simp [hS j hjS]
      · intro j hjS
        by_cases hjq : j = q.1
        · rw [hjq]
          simp only [Function.update_self]
          push_cast
          calc |(c q.1 : ℝ) + q.2| ≤ |(c q.1 : ℝ)| + |(q.2 : ℝ)| := abs_add_le _ _
            _ ≤ P.length * Cmax + Cmax := add_le_add (hc q.1 hj) hq
            _ = (q :: P).length * Cmax := by simp [add_mul]
        · rw [Function.update_of_ne hjq]
          refine (hc j hjS).trans ?_
          simp only [List.length_cons]; push_cast; nlinarith
      · rw [List.map_cons, List.sum_cons, hsum,
          ← Finset.add_sum_erase S (fun j => ((Function.update c q.1 (c q.1 + q.2) j : ℤ) : ℝ) * w j) hj,
          ← Finset.add_sum_erase S (fun j => ((c j : ℤ) : ℝ) * w j) hj]
        simp only [Function.update_self]
        have : ∑ x ∈ S.erase q.1, ((Function.update c q.1 (c q.1 + q.2) x : ℤ) : ℝ) * w x =
            ∑ x ∈ S.erase q.1, ((c x : ℤ) : ℝ) * w x := by
          refine Finset.sum_congr rfl fun x hx => ?_
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
        rw [this]; push_cast; ring
    · refine ⟨insert q.1 S, Function.update c q.1 q.2, ?_, ?_, ?_⟩
      · intro j hjS
        rcases Finset.mem_insert.mp hjS with rfl | hjS
        · simp
        · simp [hS j hjS]
      · intro j hjS
        rcases Finset.mem_insert.mp hjS with rfl | hjS
        · simp only [Function.update_self, List.length_cons]
          push_cast
          nlinarith [Nat.cast_nonneg (α := ℝ) P.length]
        · have hjq : j ≠ q.1 := fun e => hj (e ▸ hjS)
          rw [Function.update_of_ne hjq]
          refine (hc j hjS).trans ?_
          simp only [List.length_cons]; push_cast; nlinarith
      · rw [List.map_cons, List.sum_cons, hsum, Finset.sum_insert hj, Function.update_self]
        congr 1
        refine Finset.sum_congr rfl fun j hjS => ?_
        have hjq : j ≠ q.1 := fun e => hj (e ▸ hjS)
        rw [Function.update_of_ne hjq]

/-- **PCF-4 (shape).** Every frequency of the product of per-factor trigonometric sums
(factor `k` has frequencies `c/(r0 b^{j_k})`, `|c| ≤ Cmax`, `l ≤ j_k ≤ n-l`) has `ThetaShape`,
as soon as the number `R` of factors satisfies `R ≤ Cθ(1+log n)` and `R·Cmax ≤ Cθ(1+log n) M_F`. -/
theorem thetaShape_of_factors (b n l r0 : ℕ) (Cθ MFv Cmax : ℝ) (hCm : 0 ≤ Cmax)
    (L : List (ℕ × List (ℂ × ℝ)))
    (hj : ∀ q ∈ L, l ≤ q.1 ∧ q.1 ≤ n - l)
    (hfreq : ∀ q ∈ L, ∀ p ∈ q.2, ∃ c : ℤ, |(c : ℝ)| ≤ Cmax ∧ p.2 = c / ((r0 : ℝ) * (b : ℝ) ^ q.1))
    (hR : (L.length : ℝ) ≤ Cθ * (1 + Real.log n))
    (hC : (L.length : ℝ) * Cmax ≤ Cθ * (1 + Real.log n) * MFv) :
    ∀ p ∈ prodList (L.map Prod.snd), ThetaShape b n l r0 Cθ MFv p.2 := by
  intro p hp
  obtain ⟨cs, hl, hcs, hp2⟩ := freq_prodList_shape r0 b Cmax L hfreq p hp
  set P : List (ℕ × ℤ) := (L.map Prod.fst).zip cs with hP
  have hPl : P.length = L.length := by simp [hP, hl]
  obtain ⟨S, c, hS, hcb, hsum⟩ := collect_pairs (fun j => 1 / ((r0 : ℝ) * (b : ℝ) ^ j)) Cmax hCm P
    (fun q hq => hcs q.2 (List.of_mem_zip hq).2)
  have hSL : ∀ j ∈ S, j ∈ L.map Prod.fst := by
    intro j hjS
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (hS j hjS)
    exact (List.of_mem_zip hq).1
  refine ⟨S, c, ?_, ?_, ?_, ?_⟩
  · intro j hjS
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (hSL j hjS)
    exact hj q hq
  · have hsub : S ⊆ (L.map Prod.fst).toFinset := fun j hjS => List.mem_toFinset.mpr (hSL j hjS)
    have h1 : S.card ≤ (L.map Prod.fst).toFinset.card := Finset.card_le_card hsub
    have h2 : (L.map Prod.fst).toFinset.card ≤ L.length := by
      refine (List.toFinset_card_le _).trans ?_; simp
    exact (by exact_mod_cast h1.trans h2 : (S.card : ℝ) ≤ L.length).trans hR
  · intro j hjS
    refine (hcb j hjS).trans ?_
    rw [hPl]; exact hC.trans' le_rfl
  · rw [hp2]
    have : (((L.map Prod.fst).zip cs).map fun q => (q.2 : ℝ) / ((r0 : ℝ) * (b : ℝ) ^ q.1)) =
        P.map fun q => (q.2 : ℝ) * (fun j => 1 / ((r0 : ℝ) * (b : ℝ) ^ j)) q.1 := by
      refine List.map_congr_left fun q _ => ?_
      show (q.2 : ℝ) / _ = (q.2 : ℝ) * (1 / _)
      rw [mul_one_div]
    rw [this, hsum]
    refine Finset.sum_congr rfl fun j _ => ?_
    show (c j : ℝ) * (1 / _) = (c j : ℝ) / _
    rw [mul_one_div]

end D1220.B3

