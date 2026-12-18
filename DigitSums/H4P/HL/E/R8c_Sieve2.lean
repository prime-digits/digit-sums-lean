import DigitSums.H4P.HL.E.R8c_Sieve1

/-!
# Seat r8c: the frozen-wrap functions of the sieve reduction (paper l.317–323)

On `z = (x, m) ∈ ℤ^{1+m}` put `G_i(z) = x + P_i(m)`. The wrap cell `c ∈ ℤ^L` of `z` is
`c_i = ⌊(G_i(z) - 1)/N⌋`; on that cell `wrapN N (G_i z) = G_i z - c_i N` (paper l.317–319), so
the `ν`-arguments become the lifted forms `L_a` of `formModP`. For squarefree `d, d'` the
divisibility pattern `∏_a 1_{d_a ∣ n_a} 1_{d'_a ∣ n_a}` is the product over the primes
`p ∣ ∏ d_a d'_a` of local indicator functions of `z mod p` (`psiC`), which is periodic modulo
`D = ∏ p`, and its average over a period is `∏_p ω_p` (CRT, `crt_cube`). The cell indicators have
bounded variation along lines (`tv_indC`, `≤ 2L(d+1)`), which replaces the uncited cell count of
l.317.

No Input is used.
-/

open Finset Function

namespace H4P.HL.E.R8c

open H4P.HL.D.R8 H4P.HL.E.R8

variable {L m : ℕ}

/-- `G_i(z) = x + P_i(m)` for `z = (x, m)`. -/
noncomputable def Gz (P : Fin L → MvPolynomial (Fin m) ℤ) (i : Fin L) (z : Fin (m + 1) → ℤ) : ℤ :=
  z 0 + MvPolynomial.eval (Fin.tail z) (P i)

/-- The indicator of the wrap cell `c`: `c_i N ≤ G_i(z) - 1 ≤ c_i N + N - 1` for all `i`. -/
noncomputable def indC (N : ℕ) (P : Fin L → MvPolynomial (Fin m) ℤ) (c : Fin L → ℤ)
    (z : Fin (m + 1) → ℤ) : ℝ :=
  ∏ i, (if c i * N ≤ Gz P i z - 1 then (1 : ℝ) else 0) *
    (if Gz P i z - 1 ≤ c i * N + ((N : ℤ) - 1) then 1 else 0)

/-- The argument of the sieve sum in `nuAt` at `z = (x, m)`. -/
noncomputable def nA (w b r : ℕ) (y u : ℤ) (N : ℕ) (P : Fin L → MvPolynomial (Fin m) ℤ)
    (jj : Fin L → ℕ) (a : Fin L × Bool) (z : Fin (m + 1) → ℤ) : ℤ :=
  (primorial w : ℤ) * (u + wrapN N (Gz P a.1 z) + (if a.2 then y else 0)) + (bJ b r (jj a.1) : ℤ)

/-- The local factor at `p`: `∏_{a ∈ V_p} 1_{L_a(ξ) ≡ 0 (p)}` with `V_p = {a : p ∣ d_a d'_a}`. -/
noncomputable def fP (w b r : ℕ) (y u : ℤ) (N : ℕ) (P : Fin L → MvPolynomial (Fin m) ℤ)
    (jj : Fin L → ℕ) (c : Fin L → ℤ) (S : Finset (Fin L × Bool)) (dd dd' : S → ℕ) (p : ℕ)
    (ξ : Fin (m + 1) → ZMod p) : ℝ :=
  ∏ a ∈ univ.filter (fun a : S => p ∣ dd a * dd' a),
    if formModP p w b r y u N P jj c a.1 (ξ 0, Fin.tail ξ) = 0 then (1 : ℝ) else 0

/-- `ψ_c(z) = ∏_{p ∣ ∏ d_a d'_a} f_p(z mod p)`. -/
noncomputable def psiC (w b r : ℕ) (y u : ℤ) (N : ℕ) (P : Fin L → MvPolynomial (Fin m) ℤ)
    (jj : Fin L → ℕ) (c : Fin L → ℤ) (S : Finset (Fin L × Bool)) (dd dd' : S → ℕ)
    (z : Fin (m + 1) → ℤ) : ℝ :=
  ∏ p ∈ (∏ a, dd a * dd' a).primeFactors,
    fP w b r y u N P jj c S dd dd' p (fun i => (z i : ZMod p))

variable (w b r : ℕ) (y u : ℤ) (N : ℕ) (P : Fin L → MvPolynomial (Fin m) ℤ) (jj : Fin L → ℕ)

/-! ## On a cell the arguments are the lifted forms -/

theorem cast_nA (hN : 0 < N) (p : ℕ) (c : Fin L → ℤ) (z : Fin (m + 1) → ℤ) (a : Fin L × Bool)
    (h1 : c a.1 * N ≤ Gz P a.1 z - 1) (h2 : Gz P a.1 z - 1 ≤ c a.1 * N + ((N : ℤ) - 1)) :
    ((nA w b r y u N P jj a z : ℤ) : ZMod p) =
      formModP p w b r y u N P jj c a ((fun i => (z i : ZMod p)) 0,
        Fin.tail (fun i => (z i : ZMod p))) := by
  unfold nA
  rw [wrapN_eq hN _ _ h1 h2]
  unfold formModP
  have he : (Fin.tail fun i => (z i : ZMod p)) = fun j => ((Fin.tail z j : ℤ) : ZMod p) := rfl
  rw [he, eval_cast]
  unfold Gz
  push_cast
  ring

theorem prod_ind_eq_psi (hN : 0 < N) (c : Fin L → ℤ) (z : Fin (m + 1) → ℤ)
    (hcell : ∀ i, c i * N ≤ Gz P i z - 1 ∧ Gz P i z - 1 ≤ c i * N + ((N : ℤ) - 1))
    (S : Finset (Fin L × Bool)) (dd dd' : S → ℕ)
    (hsq : ∀ a, Squarefree (dd a) ∧ Squarefree (dd' a)) :
    ∏ a : S, ((if (dd a : ℤ) ∣ nA w b r y u N P jj a.1 z then (1 : ℝ) else 0) *
        (if (dd' a : ℤ) ∣ nA w b r y u N P jj a.1 z then 1 else 0)) =
      psiC w b r y u N P jj c S dd dd' z := by
  rw [prod_dvd_eq dd dd' hsq]
  unfold psiC fP
  refine prod_congr rfl fun p _ => prod_congr rfl fun a _ => ?_
  rw [ind_dvd_eq, cast_nA w b r y u N P jj hN p c z a.1 (hcell _).1 (hcell _).2]

/-! ## Periodicity, bounds -/

theorem fP_mem (c : Fin L → ℤ) (S : Finset (Fin L × Bool)) (dd dd' : S → ℕ) (p : ℕ)
    (ξ : Fin (m + 1) → ZMod p) :
    0 ≤ fP w b r y u N P jj c S dd dd' p ξ ∧ fP w b r y u N P jj c S dd dd' p ξ ≤ 1 := by
  unfold fP
  constructor
  · exact prod_nonneg fun a _ => by split_ifs <;> norm_num
  · exact prod_le_one₀ (fun a _ => by split_ifs <;> norm_num) (fun a _ => by split_ifs <;> norm_num)

theorem psiC_mem (c : Fin L → ℤ) (S : Finset (Fin L × Bool)) (dd dd' : S → ℕ)
    (z : Fin (m + 1) → ℤ) :
    0 ≤ psiC w b r y u N P jj c S dd dd' z ∧ psiC w b r y u N P jj c S dd dd' z ≤ 1 := by
  unfold psiC
  exact ⟨prod_nonneg fun p _ => (fP_mem w b r y u N P jj c S dd dd' p _).1,
    prod_le_one₀ (fun p _ => (fP_mem w b r y u N P jj c S dd dd' p _).1)
      (fun p _ => (fP_mem w b r y u N P jj c S dd dd' p _).2)⟩

theorem psiC_per (c : Fin L → ℤ) (S : Finset (Fin L × Bool)) (dd dd' : S → ℕ) :
    Per (∏ p ∈ (∏ a, dd a * dd' a).primeFactors, p) (psiC w b r y u N P jj c S dd dd') := by
  intro z j
  unfold psiC
  refine prod_congr rfl fun p hp => ?_
  congr 1
  funext i
  by_cases hij : i = j
  · subst hij
    rw [update_self]
    have h0 : (((∏ p ∈ (∏ a, dd a * dd' a).primeFactors, p : ℕ) : ℤ) : ZMod p) = 0 := by
      rw [Int.cast_natCast, ZMod.natCast_eq_zero_iff]
      exact dvd_prod_of_mem _ hp
    push_cast at h0 ⊢
    rw [h0, add_zero]
  · rw [update_of_ne hij]

/-! ## The average over a period: CRT -/

theorem omega_eq (p : ℕ) (hp : p.Prime) (c : Fin L → ℤ) (S : Finset (Fin L × Bool))
    (V : Finset S) :
    (∑ k ∈ cube (κ := Fin (m + 1)) p, ∏ a ∈ V,
        (if formModP p w b r y u N P jj c a.1 ((fun i => (k i : ZMod p)) 0,
          Fin.tail (fun i => (k i : ZMod p))) = 0 then (1 : ℝ) else 0)) / (p : ℝ) ^ (m + 1) =
      omegaSys w b r y u N P jj c S p V := by
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [cube_sum_zmod (F := fun ξ => ∏ a ∈ V,
    (if formModP p w b r y u N P jj c a.1 (ξ 0, Fin.tail ξ) = 0 then (1 : ℝ) else 0))]
  rw [sum_cons (F := fun xm => ∏ a ∈ V,
    (if formModP p w b r y u N P jj c a.1 xm = 0 then (1 : ℝ) else 0))]
  simp_rw [prod_boole]
  unfold omegaSys
  rw [dif_neg hp.ne_zero, natCast_card_filter]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  split_ifs <;> simp_all

theorem cube_avg_psi (c : Fin L → ℤ) (S : Finset (Fin L × Bool)) (dd dd' : S → ℕ) :
    (∑ k ∈ cube (κ := Fin (m + 1)) (∏ p ∈ (∏ a, dd a * dd' a).primeFactors, p),
        psiC w b r y u N P jj c S dd dd' k) /
        ((∏ p ∈ (∏ a, dd a * dd' a).primeFactors, p : ℕ) : ℝ) ^ Fintype.card (Fin (m + 1)) =
      ∏ p ∈ (∏ a, dd a * dd' a).primeFactors,
        omegaSys w b r y u N P jj c S p (univ.filter fun a => p ∣ dd a * dd' a) := by
  unfold psiC
  rw [crt_cube (fun p ξ => fP w b r y u N P jj c S dd dd' p ξ) _
    (fun p hp => Nat.prime_of_mem_primeFactors hp)]
  rw [Fintype.card_fin, Nat.cast_prod, ← prod_pow, ← prod_div_distrib]
  refine prod_congr rfl fun p hp => ?_
  rw [← omega_eq w b r y u N P jj p (Nat.prime_of_mem_primeFactors hp) c S]
  rfl

/-! ## Variation of the cell indicators along lines -/

theorem tv_cell_ge {d : ℕ} (hdeg : ∀ i, (P i).totalDegree ≤ d) (i : Fin L) (z : Fin (m + 1) → ℤ)
    (j : Fin (m + 1)) (α a : ℤ) (n : ℕ) :
    tv (fun k => if α ≤ Gz P i (update z j (a + k)) - 1 then (1 : ℝ) else 0) n ≤ d + 1 := by
  revert j
  refine Fin.cases ?_ ?_
  · have := tv_poly_ge (d := d + 1)
      (Polynomial.X + Polynomial.C (((MvPolynomial.eval (Fin.tail z) (P i) : ℤ) : ℝ) - 1))
      (by
        refine (Polynomial.natDegree_add_le _ _).trans ?_
        rw [Polynomial.natDegree_X, Polynomial.natDegree_C]; omega)
      (fun s => Gz P i (update z 0 s) - 1)
      (by
        intro s
        unfold Gz
        rw [Fin.tail_update_zero, update_self]
        simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
        push_cast; ring)
      α a n
    exact_mod_cast this
  · intro j
    have := tv_poly_ge (d := d + 1)
      (specPoly (P i) (Fin.tail z) j + Polynomial.C (((z 0 : ℤ) : ℝ) - 1))
      (by
        rw [Polynomial.natDegree_add_C]
        exact (specPoly_natDegree _ _ _).trans ((hdeg i).trans (Nat.le_succ d)))
      (fun s => Gz P i (update z j.succ s) - 1)
      (by
        intro s
        unfold Gz
        rw [Fin.tail_update_succ, update_of_ne (Fin.succ_ne_zero j).symm]
        simp only [Polynomial.eval_add, Polynomial.eval_C, specPoly_eval]
        push_cast; ring)
      α a n
    exact_mod_cast this

theorem tv_cell_le {d : ℕ} (hdeg : ∀ i, (P i).totalDegree ≤ d) (i : Fin L) (z : Fin (m + 1) → ℤ)
    (j : Fin (m + 1)) (β a : ℤ) (n : ℕ) :
    tv (fun k => if Gz P i (update z j (a + k)) - 1 ≤ β then (1 : ℝ) else 0) n ≤ d + 1 := by
  revert j
  refine Fin.cases ?_ ?_
  · have := tv_poly_le (d := d + 1)
      (Polynomial.X + Polynomial.C (((MvPolynomial.eval (Fin.tail z) (P i) : ℤ) : ℝ) - 1))
      (by
        refine (Polynomial.natDegree_add_le _ _).trans ?_
        rw [Polynomial.natDegree_X, Polynomial.natDegree_C]; omega)
      (fun s => Gz P i (update z 0 s) - 1)
      (by
        intro s
        unfold Gz
        rw [Fin.tail_update_zero, update_self]
        simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
        push_cast; ring)
      β a n
    exact_mod_cast this
  · intro j
    have := tv_poly_le (d := d + 1)
      (specPoly (P i) (Fin.tail z) j + Polynomial.C (((z 0 : ℤ) : ℝ) - 1))
      (by
        rw [Polynomial.natDegree_add_C]
        exact (specPoly_natDegree _ _ _).trans ((hdeg i).trans (Nat.le_succ d)))
      (fun s => Gz P i (update z j.succ s) - 1)
      (by
        intro s
        unfold Gz
        rw [Fin.tail_update_succ, update_of_ne (Fin.succ_ne_zero j).symm]
        simp only [Polynomial.eval_add, Polynomial.eval_C, specPoly_eval]
        push_cast; ring)
      β a n
    exact_mod_cast this

theorem indC_mem (c : Fin L → ℤ) (z : Fin (m + 1) → ℤ) :
    0 ≤ indC N P c z ∧ indC N P c z ≤ 1 := by
  unfold indC
  constructor
  · exact prod_nonneg fun i _ => by split_ifs <;> norm_num
  · exact prod_le_one₀ (fun i _ => by split_ifs <;> norm_num) (fun i _ => by split_ifs <;> norm_num)

theorem tv_indC {d : ℕ} (hdeg : ∀ i, (P i).totalDegree ≤ d) (c : Fin L → ℤ) (z : Fin (m + 1) → ℤ)
    (j : Fin (m + 1)) (a : ℤ) (n : ℕ) :
    tv (fun k => indC N P c (update z j (a + k))) n ≤ 2 * L * (d + 1) := by
  unfold indC
  have hb : ∀ (q : Prop) [Decidable q], 0 ≤ (if q then (1 : ℝ) else 0) ∧
      (if q then (1 : ℝ) else 0) ≤ 1 := by
    intro q _; split_ifs <;> norm_num
  refine (tv_prod univ (fun i k =>
      (if c i * N ≤ Gz P i (update z j (a + k)) - 1 then (1 : ℝ) else 0) *
      (if Gz P i (update z j (a + k)) - 1 ≤ c i * N + ((N : ℤ) - 1) then 1 else 0))
    (fun i _ k => ⟨mul_nonneg (hb _).1 (hb _).1, mul_le_one₀ (hb _).2 (hb _).1 (hb _).2⟩) n).trans ?_
  calc ∑ i, tv (fun k =>
      (if c i * N ≤ Gz P i (update z j (a + k)) - 1 then (1 : ℝ) else 0) *
      (if Gz P i (update z j (a + k)) - 1 ≤ c i * N + ((N : ℤ) - 1) then 1 else 0)) n
      ≤ ∑ _i : Fin L, (((d : ℝ) + 1) + ((d : ℝ) + 1)) := by
        refine sum_le_sum fun i _ => ?_
        refine (tv_mul (fun k => hb _) (fun k => hb _) n).trans ?_
        exact add_le_add (tv_cell_ge P hdeg i z j _ a n) (tv_cell_le P hdeg i z j _ a n)
    _ = 2 * L * (d + 1) := by simp; ring

end H4P.HL.E.R8c
