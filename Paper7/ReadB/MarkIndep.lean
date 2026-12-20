/-
  ReadB/MarkIndep.lean — lem:mark, the independence step (paper §9: "the values of a uniformly
  random polynomial of degree less than D² at any D² distinct points are independent and
  uniform"), in counting form over a finite field.
-/
import Mathlib

open Polynomial Finset

namespace ReadB

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Value at `x` of the polynomial with coefficient vector `A`. -/
def ev {T : ℕ} (A : Fin T → F) (x : F) : F := ∑ i : Fin T, A i * x ^ (i : ℕ)

/-- Evaluation at `T` distinct points is injective on coefficient vectors of length `T`. -/
theorem ev_injective {T : ℕ} (z : Fin T → F) (hz : Function.Injective z) :
    Function.Injective (fun A : Fin T → F => fun k => ev A (z k)) := by
  intro A A' h
  rcases Nat.eq_zero_or_pos T with hT | hT
  · subst hT; funext i; exact i.elim0
  let p : F[X] := ∑ i : Fin T, C (A i - A' i) * X ^ (i : ℕ)
  have hcoeff : ∀ i : Fin T, p.coeff i = A i - A' i := by
    intro i
    simp only [p, finset_sum_coeff, coeff_C_mul, coeff_X_pow]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      have : (i : ℕ) ≠ j := fun e => hj (Fin.ext e.symm)
      simp [this]
    · simp
  have hdeg : p.natDegree < T := by
    apply lt_of_le_of_lt (Polynomial.natDegree_sum_le_of_forall_le _ _ (n := T - 1) _) (by omega)
    intro i _
    exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)
  have heval : ∀ k, p.eval (z k) = 0 := by
    intro k
    have hk := congrFun h k
    simp only [ev] at hk
    simp only [p, eval_finset_sum, eval_mul, eval_C, eval_pow, eval_X, sub_mul,
      Finset.sum_sub_distrib, hk, sub_self]
  have hp : p = 0 := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero p hz heval
    (by simpa using hdeg)
  funext i
  have := hcoeff i
  rw [hp, coeff_zero] at this
  exact (sub_eq_zero.1 this.symm)

/-- **Independence count.** For `Q` of size `T` and `P ⊆ Q`,
`#{A : ∀ x ∈ P, ev A x ∈ G} = |G|^|P| |F|^(T-|P|)`. -/
theorem card_ev_mem {T : ℕ} (Q P : Finset F) (hQ : Q.card = T) (hPQ : P ⊆ Q) (G : Finset F) :
    ((univ : Finset (Fin T → F)).filter fun A => ∀ x ∈ P, ev A x ∈ G).card
      = G.card ^ P.card * Fintype.card F ^ (T - P.card) := by
  classical
  -- enumerate Q
  let e : Fin T ≃ Q := (Q.equivFin.trans (finCongr hQ)).symm
  let z : Fin T → F := fun k => (e k : F)
  have hz : Function.Injective z := fun a b h => e.injective (Subtype.ext h)
  let V : (Fin T → F) → (Fin T → F) := fun A k => ev A (z k)
  have hVinj : Function.Injective V := ev_injective z hz
  have hVbij : Function.Bijective V := Finite.injective_iff_bijective.1 hVinj
  -- the event in terms of V A
  have hev : ∀ A : Fin T → F, (∀ x ∈ P, ev A x ∈ G) ↔ ∀ k, z k ∈ P → V A k ∈ G := by
    intro A
    constructor
    · intro h k hk; exact h _ hk
    · intro h x hx
      obtain ⟨k, hk⟩ := e.surjective ⟨x, hPQ hx⟩
      have : z k = x := by simp [z, hk]
      rw [← this] at hx ⊢
      exact h k hx
  -- count via the bijection
  have h1 : ((univ : Finset (Fin T → F)).filter fun A => ∀ x ∈ P, ev A x ∈ G).card
      = ((univ : Finset (Fin T → F)).filter fun t => ∀ k, z k ∈ P → t k ∈ G).card := by
    apply card_bij (fun A _ => V A)
    · intro A hA
      simp only [mem_filter, mem_univ, true_and] at hA ⊢
      exact (hev A).1 hA
    · intro A _ A' _ h; exact hVinj h
    · intro t ht
      obtain ⟨A, rfl⟩ := hVbij.2 t
      refine ⟨A, ?_, rfl⟩
      simp only [mem_filter, mem_univ, true_and] at ht ⊢
      exact (hev A).2 ht
  rw [h1]
  -- product count
  have h2 : ((univ : Finset (Fin T → F)).filter fun t => ∀ k, z k ∈ P → t k ∈ G)
      = Fintype.piFinset fun k => if z k ∈ P then G else univ := by
    ext t
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro h k; split_ifs with hk
      · exact h k hk
      · exact mem_univ _
    · intro h k hk; have := h k; rwa [if_pos hk] at this
  rw [h2, Fintype.card_piFinset]
  have hPcard : (univ.filter fun k : Fin T => z k ∈ P).card = P.card := by
    apply card_bij (fun k _ => z k)
    · intro k hk; exact (mem_filter.1 hk).2
    · intro a _ b _ h; exact hz h
    · intro x hx
      obtain ⟨k, hk⟩ := e.surjective ⟨x, hPQ hx⟩
      refine ⟨k, mem_filter.2 ⟨mem_univ _, ?_⟩, ?_⟩
      · have : z k = x := by simp [z, hk]
        rw [this]; exact hx
      · simp [z, hk]
  simp only [apply_ite (fun s : Finset F => s.card)]
  rw [prod_ite, prod_const, prod_const, card_univ, hPcard]
  congr 1
  have := card_filter_add_card_filter_not (s := (univ : Finset (Fin T))) (fun k => z k ∈ P)
  rw [hPcard, card_univ, Fintype.card_fin] at this
  rw [show (univ.filter fun k : Fin T => ¬ z k ∈ P).card = T - P.card by omega]

end ReadB
