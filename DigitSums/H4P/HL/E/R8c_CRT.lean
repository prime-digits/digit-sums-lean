import DigitSums.H4P.HL.E.R8c_Equi

/-!
# Seat r8c: the local density of a product of prime-periodic conditions (CRT)

`D^{-|κ|} ∑_{k ∈ [0,D)^κ} ∏_{p ∈ P} f_p(k mod p) = ∏_{p ∈ P} p^{-|κ|} ∑_{ξ ∈ (ℤ/p)^κ} f_p(ξ)`
for `D = ∏_{p ∈ P} p` (distinct primes): the paper's "`β(D_tot)` … by CRT" (l.319–325).

STATUS: PROVED (compiled by seat r8c); no Input.
-/

open Finset Function

namespace H4P.HL.E.R8c

section
variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- Sums over the integer cube `[0,n)^κ` of functions of `k mod n` are sums over `(ℤ/n)^κ`. -/
theorem cube_sum_zmod {n : ℕ} [NeZero n] (F : (κ → ZMod n) → ℝ) :
    ∑ k ∈ cube n, F (fun i => (k i : ZMod n)) = ∑ ξ : κ → ZMod n, F ξ := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  refine sum_nbij' (fun k i => (k i : ZMod n)) (fun ξ i => ((ξ i).val : ℤ)) ?_ ?_ ?_ ?_ ?_
  · intro k _; exact mem_univ _
  · intro ξ _
    simp only [cube, Fintype.mem_piFinset, mem_Icc]
    intro i
    have := ZMod.val_lt (ξ i)
    omega
  · intro k hk
    simp only [cube, Fintype.mem_piFinset, mem_Icc] at hk
    ext i
    rw [ZMod.val_intCast]
    exact Int.emod_eq_of_lt (hk i).1 (by have := (hk i).2; omega)
  · intro ξ _
    ext i
    simp
  · intro k _; rfl

/-- **CRT at the level of `ZMod`.** -/
theorem crt_zmod (f : (p : ℕ) → (κ → ZMod p) → ℝ) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    ∀ (D : ℕ) [NeZero D] (_hD : D = ∏ p ∈ P, p) (hdvd : ∀ p ∈ P, p ∣ D),
      ∑ ξ : κ → ZMod D, ∏ p ∈ P.attach,
          f p (fun i => ZMod.castHom (hdvd p.1 p.2) (ZMod p) (ξ i)) =
        ∏ p ∈ P, ∑ k ∈ cube p, f p (fun i => (k i : ZMod p)) := by
  induction P using Finset.induction_on with
  | empty =>
    intro D _ hD _
    rw [prod_empty] at hD
    subst hD
    simp only [attach_empty, prod_empty, sum_const, nsmul_eq_mul, mul_one]
    rw [card_univ, Fintype.card_eq_one_iff.mpr
      ⟨fun _ => 0, fun ξ => funext fun i => Subsingleton.elim _ _⟩]
    simp
  | insert q P hq ih =>
    intro D _ hD hdvd
    have hPp : ∀ p ∈ P, p.Prime := fun p hp => hP p (mem_insert_of_mem hp)
    have hqp : q.Prime := hP q (mem_insert_self q P)
    set D₀ := ∏ p ∈ P, p with hD₀
    have hcop : q.Coprime D₀ := by
      rw [hD₀]
      refine Nat.Coprime.prod_right fun p hp => ?_
      exact (Nat.coprime_primes hqp (hPp p hp)).mpr fun h => hq (h ▸ hp)
    rw [prod_insert hq] at hD
    subst hD
    have hdvd₀ : ∀ p ∈ P, p ∣ D₀ := fun p hp => dvd_prod_of_mem _ hp
    have : NeZero q := ⟨hqp.ne_zero⟩
    have : NeZero D₀ := ⟨prod_ne_zero_iff.mpr fun p hp => (hPp p hp).ne_zero⟩
    set e := ZMod.chineseRemainder hcop
    -- the casts factor through `e`
    have c1 : ∀ x : ZMod (q * D₀), ZMod.castHom (hdvd q (mem_insert_self q P)) (ZMod q) x =
        (e x).1 := fun x => by
      have := RingHom.ext_zmod (ZMod.castHom (hdvd q (mem_insert_self q P)) (ZMod q))
        ((RingHom.fst (ZMod q) (ZMod D₀)).comp e.toRingHom)
      exact congrArg (fun φ : ZMod (q * D₀) →+* ZMod q => φ x) this
    have c2 : ∀ p (hp : p ∈ P) (x : ZMod (q * D₀)),
        ZMod.castHom (hdvd p (mem_insert_of_mem hp)) (ZMod p) x =
          ZMod.castHom (hdvd₀ p hp) (ZMod p) (e x).2 := fun p hp x => by
      have := RingHom.ext_zmod (ZMod.castHom (hdvd p (mem_insert_of_mem hp)) (ZMod p))
        (((ZMod.castHom (hdvd₀ p hp) (ZMod p)).comp (RingHom.snd (ZMod q) (ZMod D₀))).comp
          e.toRingHom)
      exact congrArg (fun φ : ZMod (q * D₀) →+* ZMod p => φ x) this
    -- split the product
    have hsplit : ∀ ξ : κ → ZMod (q * D₀),
        ∏ p ∈ (insert q P).attach, f p (fun i => ZMod.castHom (hdvd p.1 p.2) (ZMod p) (ξ i)) =
          f q (fun i => (e (ξ i)).1) *
            ∏ p ∈ P.attach, f p (fun i => ZMod.castHom (hdvd₀ p.1 p.2) (ZMod p) (e (ξ i)).2) := by
      intro ξ
      rw [attach_insert, prod_insert (by simp [hq])]
      simp only [c1]
      congr 1
      rw [prod_image (by intro a _ b _ h; exact Subtype.ext (by simpa using congrArg Subtype.val h))]
      refine prod_congr rfl fun p _ => ?_
      simp only [c2 p.1 p.2]
    simp only [hsplit]
    -- change variables through `e`
    let E : (κ → ZMod (q * D₀)) ≃ (κ → ZMod q) × (κ → ZMod D₀) :=
      (Equiv.piCongrRight fun _ => e.toEquiv).trans (Equiv.arrowProdEquivProdArrow _ _ _)
    rw [← E.symm.sum_comp]
    rw [Fintype.sum_prod_type]
    have hE : ∀ (a : κ → ZMod q) (b : κ → ZMod D₀) (i : κ),
        e ((E.symm (a, b)) i) = (a i, b i) := fun a b i => by
      simp [E, Equiv.arrowProdEquivProdArrow]
    simp only [hE]
    rw [← sum_mul_sum, ih hPp D₀ rfl hdvd₀, prod_insert hq, cube_sum_zmod]

/-- **CRT density.** For `D = ∏_{p∈P} p` and `ψ(k) = ∏_{p∈P} f_p(k mod p)`:
`∑_{k ∈ [0,D)^κ} ψ(k) = ∏_{p∈P} ∑_{ξ ∈ (ℤ/p)^κ} f_p(ξ)`. -/
theorem crt_cube (f : (p : ℕ) → (κ → ZMod p) → ℝ) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    ∑ k ∈ cube (∏ p ∈ P, p), ∏ p ∈ P, f p (fun i => (k i : ZMod p)) =
      ∏ p ∈ P, ∑ k ∈ cube p, f p (fun i => (k i : ZMod p)) := by
  set D := ∏ p ∈ P, p with hD
  have hD0 : D ≠ 0 := prod_ne_zero_iff.mpr fun p hp => (hP p hp).ne_zero
  have : NeZero D := ⟨hD0⟩
  have hdvd : ∀ p ∈ P, p ∣ D := fun p hp => dvd_prod_of_mem _ hp
  have h := crt_zmod f P hP D hD hdvd
  rw [← h, ← cube_sum_zmod]
  refine sum_congr rfl fun k _ => ?_
  rw [← prod_attach P]
  refine prod_congr rfl fun p _ => ?_
  congr 1
  ext i
  rw [map_intCast]

end

end H4P.HL.E.R8c
