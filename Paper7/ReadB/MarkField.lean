/-
  ReadB/MarkField.lean — lem:mark: words of length n ≃ 𝔽₂[y]/(g) for g monic of degree n, and
  the marking predicate as "the value lies in the good set G".
-/
import ReadB.MarkAlg
import ReadB.MarkIndep

open Polynomial Finset

namespace ReadB

section Field

variable {n : ℕ} {g : (ZMod 2)[X]} (hg : g.Monic) (hdeg : g.natDegree = n)

/-- A word as an element of `𝔽₂[y]/(g)`. -/
noncomputable def toK (g : (ZMod 2)[X]) {n : ℕ} (ξ : Word n) : AdjoinRoot g :=
  AdjoinRoot.mk g (bitsPoly (List.ofFn ξ))

include hg hdeg in
theorem modByMonicHom_toK (ξ : Word n) :
    AdjoinRoot.modByMonicHom hg (toK g ξ) = bitsPoly (List.ofFn ξ) := by
  rw [toK, AdjoinRoot.modByMonicHom_mk, (Polynomial.modByMonic_eq_self_iff hg).2]
  rw [Polynomial.degree_eq_natDegree hg.ne_zero, hdeg]
  exact degree_bitsPoly_ofFn_lt ξ

include hg hdeg in
theorem toK_bijective : Function.Bijective (toK g (n := n)) := by
  constructor
  · intro ξ ξ' h
    have := congrArg (AdjoinRoot.modByMonicHom hg) h
    rw [modByMonicHom_toK hg hdeg, modByMonicHom_toK hg hdeg] at this
    funext k
    have hk := congrArg (fun p : (ZMod 2)[X] => p.coeff k) this
    simp only [coeff_bitsPoly_ofFn, dif_pos k.2] at hk
    cases h1 : ξ k <;> cases h2 : ξ' k <;> simp_all
  · intro z
    set P := AdjoinRoot.modByMonicHom hg z with hP
    have hPdeg : P.degree < n := by
      obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective z
      rw [hP, AdjoinRoot.modByMonicHom_mk, ← hdeg, ← Polynomial.degree_eq_natDegree hg.ne_zero]
      exact Polynomial.degree_modByMonic_lt _ hg
    refine ⟨coeffBits P, ?_⟩
    rw [toK, bitsPoly_coeffBits P hPdeg, hP]
    exact AdjoinRoot.mk_leftInverse hg z

/-- The good set: values whose first `β` coefficients vanish. -/
noncomputable def goodSet (g : (ZMod 2)[X]) (hg : g.Monic) (β : ℕ) [Fintype (AdjoinRoot g)] :
    Finset (AdjoinRoot g) := by
  classical exact univ.filter fun z => ∀ j < β, (AdjoinRoot.modByMonicHom hg z).coeff j = 0

include hdeg in
/-- `markPred` for the coefficient vector `A` is membership of `ev A (toK ξ)` in the good set. -/
theorem markPred_iff [Fact (Irreducible g)] [Fintype (AdjoinRoot g)] (β D : ℕ) (A : Fin (D ^ 2) → AdjoinRoot g)
    (ab : ℕ → Word n)
    (hab : ∀ i (h : i < D ^ 2), toK g (ab i) = A ⟨i, h⟩) (ξ : Word n) :
    markPred n β D (coeffBits g) ab ξ ↔ ev A (toK g ξ) ∈ goodSet g hg β := by
  classical
  unfold markPred goodSet
  rw [monic_eq_X_pow_add_bits hg hdeg]
  have key : (∑ i ∈ range (D ^ 2), bitsPoly (List.ofFn (ab i)) * bitsPoly (List.ofFn ξ) ^ i) %ₘ g
      = AdjoinRoot.modByMonicHom hg (ev A (toK g ξ)) := by
    rw [← AdjoinRoot.modByMonicHom_mk hg]
    congr 1
    rw [map_sum, ev, ← Fin.sum_univ_eq_sum_range]
    apply sum_congr rfl
    intro i _
    rw [map_mul, map_pow]
    rw [show AdjoinRoot.mk g (bitsPoly (List.ofFn (ab i))) = toK g (ab i) from rfl, hab i i.2]
    rfl
  rw [key]
  simp

include hg hdeg in
theorem card_goodSet [Fintype (AdjoinRoot g)] (β : ℕ) (hβ : β ≤ n) :
    (goodSet g hg β).card = 2 ^ (n - β) := by
  classical
  have hb := toK_bijective hg hdeg
  -- goodSet is the image of the words vanishing on the first β coordinates
  have himg : goodSet g hg β
      = ((Fintype.piFinset fun j : Fin n => if (j : ℕ) < β then ({false} : Finset Bool) else univ)).image
          (toK g) := by
    ext z
    obtain ⟨ξ, rfl⟩ := hb.2 z
    simp only [goodSet, mem_filter, mem_univ, true_and, mem_image, Fintype.mem_piFinset]
    rw [modByMonicHom_toK hg hdeg]
    constructor
    · intro h
      refine ⟨ξ, fun j => ?_, rfl⟩
      split_ifs with hj
      · have := h j hj
        rw [coeff_bitsPoly_ofFn, dif_pos j.2] at this
        simp only [mem_singleton]
        cases hx : ξ j <;> simp_all
      · exact mem_univ _
    · rintro ⟨ξ', hξ', heq⟩ j hj
      have := hb.1 heq; subst this
      have hjn : j < n := by omega
      have := hξ' ⟨j, hjn⟩
      rw [if_pos hj, mem_singleton] at this
      rw [coeff_bitsPoly_ofFn, dif_pos hjn, this]
      simp
  rw [himg, card_image_of_injective _ hb.1, Fintype.card_piFinset]
  simp only [apply_ite (fun s : Finset Bool => s.card), card_singleton, card_univ, Fintype.card_bool]
  rw [prod_ite, prod_const_one, one_mul, prod_const]
  congr 1
  have h1 : (univ.filter fun j : Fin n => (j : ℕ) < β).card = β := by
    suffices h : (univ.filter fun j : Fin n => (j : ℕ) < β).card = (range β).card by
      rw [h, card_range]
    apply card_bij (fun (j : Fin n) _ => (j : ℕ))
    · intro j hj; simp only [mem_filter] at hj; exact mem_range.2 hj.2
    · intro a _ b _ h; exact Fin.ext h
    · intro k hk
      have := mem_range.1 hk
      exact ⟨⟨k, by omega⟩, by simp [this], rfl⟩
  have h2 := card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
    (fun j : Fin n => (j : ℕ) < β)
  rw [h1, card_univ, Fintype.card_fin] at h2
  omega

end Field

end ReadB
