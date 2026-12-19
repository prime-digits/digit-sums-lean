import DigitSums.H4P.HL.E.R8c_Sieve3

/-!
# `lem:majorant-m4` (v7.6), case (a): the sieve reduction for general polynomial forms (I)

Paper: `P4v76.tex`, `lem:majorant-m4`, proof (wraparound freezing, enveloping-sieve
expansion, CRT, remainder).

Seat r8c proved the sieve reduction (`R8c_Sieve2`, `R8c_Sieve3`, `R8c_Sieve4`) for
Tao–Ziegler-shaped forms `G_i(x, m) = x + P_i(m)` (case (b)). Nothing in that argument uses the
shape: only (i) `G_i` is an integer polynomial of total degree `≤ d` on `ℤ^{1+m}` (for the
bounded variation of the wrap-cell indicators along lines), (ii) `|G_i(x, m) − x| ≤ K N_TZ` on
the box (so that the wrap patterns lie in `[−K, K]^L`). This file is a copy of the definitions
and lemmas of `R8c_Sieve2`/`R8c_Sieve3` with `x + P_i(m)` replaced by an arbitrary
`G_i ∈ ℤ[z_0, …, z_m]` (names suffixed `G`); the proofs are those of seat r8c, adapted where
they unfolded the shape (`cast_nAG`, `tv_cell_geG`, `tv_cell_leG`, `omega_eqG`, `cz_memG`).

No Input is used.
-/

open Finset Function

namespace H4P.HL.E.MajFull

open H4P.SpecHL H4P.HL2a H4P.HL H4P.HL.D.R8 H4P.HL.E.R8 H4P.HL.E.R8c

variable {L m : ℕ}

/-- `G_i(z)` for `z = (x, m) ∈ ℤ^{1+m}`. -/
noncomputable def GzG (G : Fin L → MvPolynomial (Fin (m + 1)) ℤ) (i : Fin L)
    (z : Fin (m + 1) → ℤ) : ℤ :=
  MvPolynomial.eval z (G i)

/-- The wrap-cell indicator. -/
noncomputable def indCG (N : ℕ) (G : Fin L → MvPolynomial (Fin (m + 1)) ℤ) (c : Fin L → ℤ)
    (z : Fin (m + 1) → ℤ) : ℝ :=
  ∏ i, (if c i * N ≤ GzG G i z - 1 then (1 : ℝ) else 0) *
    (if GzG G i z - 1 ≤ c i * N + ((N : ℤ) - 1) then 1 else 0)

/-- The lifted form `L_a = W(u + G_i − c_i N_TZ + s·y) + b_{j_i}`, reduced mod `p`. -/
noncomputable def formModPG (p : ℕ) (w b r : ℕ) (y u : ℤ) (Ntz : ℕ)
    (G : Fin L → MvPolynomial (Fin (m + 1)) ℤ) (jj : Fin L → ℕ) (c : Fin L → ℤ)
    (a : Fin L × Bool) (ξ : Fin (m + 1) → ZMod p) : ZMod p :=
  ((primorial w : ℤ) : ZMod p) *
      (((u + (if a.2 then y else 0) - c a.1 * Ntz : ℤ) : ZMod p) +
        MvPolynomial.eval ξ (MvPolynomial.map (Int.castRingHom (ZMod p)) (G a.1))) +
    ((bJ b r (jj a.1) : ℤ) : ZMod p)

open scoped Classical in
/-- The local density `ω_p(V)` of the sub-system `S` at wrap integers `c`. -/
noncomputable def omegaSysG (w b r : ℕ) (y u : ℤ) (Ntz : ℕ)
    (G : Fin L → MvPolynomial (Fin (m + 1)) ℤ) (jj : Fin L → ℕ) (c : Fin L → ℤ)
    (S : Finset (Fin L × Bool)) (p : ℕ) (V : Finset S) : ℝ :=
  if h : p = 0 then 0 else
    haveI : NeZero p := ⟨h⟩
    (#(univ.filter fun ξ : Fin (m + 1) → ZMod p =>
        ∀ a ∈ V, formModPG p w b r y u Ntz G jj c a.1 ξ = 0) : ℝ) / (p : ℝ) ^ (m + 1)

/-- The `ν`-factor `ν_{j_i}(u + G_i(x, m) mod N_TZ + s·y)` indexed by `a = (i, s)`. -/
noncomputable def nuAtG (χ : ℝ → ℝ) (w : ℕ) (R : ℝ) (b r : ℕ) (y u : ℤ) (Ntz : ℕ)
    (G : Fin L → MvPolynomial (Fin (m + 1)) ℤ) (jj : Fin L → ℕ) (x : ℤ) (mv : Fin m → ℤ)
    (a : Fin L × Bool) : ℝ :=
  nuW χ w R (bJ b r (jj a.1))
    (u + wrapN Ntz (GzG G a.1 (Fin.cons x mv)) + (if a.2 then y else 0))

/-- `E_{x∈I} E_{m∈t+∏[M_a]} ∏_{a∈S} ν_a`. -/
noncomputable def nuAvgG (χ : ℝ → ℝ) (w : ℕ) (R : ℝ) (b r : ℕ) (y u : ℤ) (Ntz : ℕ)
    (I : Finset ℤ) (t : Fin m → ℤ) (M : Fin m → ℕ) (G : Fin L → MvPolynomial (Fin (m + 1)) ℤ)
    (jj : Fin L → ℕ) (S : Finset (Fin L × Bool)) : ℝ :=
  (1 / (#I : ℝ)) * (1 / (#(boxM t M) : ℝ)) *
    ∑ x ∈ I, ∑ mv ∈ boxM t M, ∏ a ∈ S, nuAtG χ w R b r y u Ntz G jj x mv a

/-- The argument of the sieve sum in `nuAtG` at `z`. -/
noncomputable def nAG (w b r : ℕ) (y u : ℤ) (N : ℕ) (G : Fin L → MvPolynomial (Fin (m + 1)) ℤ)
    (jj : Fin L → ℕ) (a : Fin L × Bool) (z : Fin (m + 1) → ℤ) : ℤ :=
  (primorial w : ℤ) * (u + wrapN N (GzG G a.1 z) + (if a.2 then y else 0)) + (bJ b r (jj a.1) : ℤ)

/-- The local factor at `p`. -/
noncomputable def fPG (w b r : ℕ) (y u : ℤ) (N : ℕ) (G : Fin L → MvPolynomial (Fin (m + 1)) ℤ)
    (jj : Fin L → ℕ) (c : Fin L → ℤ) (S : Finset (Fin L × Bool)) (dd dd' : S → ℕ) (p : ℕ)
    (ξ : Fin (m + 1) → ZMod p) : ℝ :=
  ∏ a ∈ univ.filter (fun a : S => p ∣ dd a * dd' a),
    if formModPG p w b r y u N G jj c a.1 ξ = 0 then (1 : ℝ) else 0

/-- `ψ_c(z) = ∏_{p ∣ ∏ d_a d'_a} f_p(z mod p)`. -/
noncomputable def psiCG (w b r : ℕ) (y u : ℤ) (N : ℕ) (G : Fin L → MvPolynomial (Fin (m + 1)) ℤ)
    (jj : Fin L → ℕ) (c : Fin L → ℤ) (S : Finset (Fin L × Bool)) (dd dd' : S → ℕ)
    (z : Fin (m + 1) → ℤ) : ℝ :=
  ∏ p ∈ (∏ a, dd a * dd' a).primeFactors,
    fPG w b r y u N G jj c S dd dd' p (fun i => (z i : ZMod p))

/-- The cell of `z`. -/
noncomputable def czG (N : ℕ) (G : Fin L → MvPolynomial (Fin (m + 1)) ℤ) (z : Fin (m + 1) → ℤ) :
    Fin L → ℤ := fun i => (GzG G i z - 1) / (N : ℤ)

variable (w b r : ℕ) (y u : ℤ) (N : ℕ) (G : Fin L → MvPolynomial (Fin (m + 1)) ℤ)
  (jj : Fin L → ℕ)

/-! ## On a cell the arguments are the lifted forms -/

theorem cast_nAG (hN : 0 < N) (p : ℕ) (c : Fin L → ℤ) (z : Fin (m + 1) → ℤ) (a : Fin L × Bool)
    (h1 : c a.1 * N ≤ GzG G a.1 z - 1) (h2 : GzG G a.1 z - 1 ≤ c a.1 * N + ((N : ℤ) - 1)) :
    ((nAG w b r y u N G jj a z : ℤ) : ZMod p) =
      formModPG p w b r y u N G jj c a (fun i => (z i : ZMod p)) := by
  unfold nAG
  rw [wrapN_eq hN _ _ h1 h2]
  unfold formModPG
  rw [eval_cast]
  unfold GzG
  push_cast
  ring

/-! ## Variation of the cell indicators along lines -/

theorem tv_cell_geG {d : ℕ} (hdeg : ∀ i, (G i).totalDegree ≤ d) (i : Fin L) (z : Fin (m + 1) → ℤ)
    (j : Fin (m + 1)) (α a : ℤ) (n : ℕ) :
    tv (fun k => if α ≤ GzG G i (update z j (a + k)) - 1 then (1 : ℝ) else 0) n ≤ d + 1 := by
  have := tv_poly_ge (d := d + 1)
    (specPoly (G i) z j + Polynomial.C (-1))
    (by
      rw [Polynomial.natDegree_add_C]
      exact (specPoly_natDegree _ _ _).trans ((hdeg i).trans (Nat.le_succ d)))
    (fun s => GzG G i (update z j s) - 1)
    (by
      intro s
      unfold GzG
      simp only [Polynomial.eval_add, Polynomial.eval_C, specPoly_eval]
      push_cast; ring)
    α a n
  exact_mod_cast this

theorem tv_cell_leG {d : ℕ} (hdeg : ∀ i, (G i).totalDegree ≤ d) (i : Fin L) (z : Fin (m + 1) → ℤ)
    (j : Fin (m + 1)) (β a : ℤ) (n : ℕ) :
    tv (fun k => if GzG G i (update z j (a + k)) - 1 ≤ β then (1 : ℝ) else 0) n ≤ d + 1 := by
  have := tv_poly_le (d := d + 1)
    (specPoly (G i) z j + Polynomial.C (-1))
    (by
      rw [Polynomial.natDegree_add_C]
      exact (specPoly_natDegree _ _ _).trans ((hdeg i).trans (Nat.le_succ d)))
    (fun s => GzG G i (update z j s) - 1)
    (by
      intro s
      unfold GzG
      simp only [Polynomial.eval_add, Polynomial.eval_C, specPoly_eval]
      push_cast; ring)
    β a n
  exact_mod_cast this

/-! ## The average over a period -/

theorem omega_eqG (p : ℕ) (hp : p.Prime) (c : Fin L → ℤ) (S : Finset (Fin L × Bool))
    (V : Finset S) :
    (∑ k ∈ cube (κ := Fin (m + 1)) p, ∏ a ∈ V,
        (if formModPG p w b r y u N G jj c a.1 (fun i => (k i : ZMod p)) = 0
          then (1 : ℝ) else 0)) / (p : ℝ) ^ (m + 1) =
      omegaSysG w b r y u N G jj c S p V := by
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [cube_sum_zmod (F := fun ξ => ∏ a ∈ V,
    (if formModPG p w b r y u N G jj c a.1 ξ = 0 then (1 : ℝ) else 0))]
  simp_rw [prod_boole]
  unfold omegaSysG
  rw [dif_neg hp.ne_zero, natCast_card_filter]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  split_ifs <;> simp_all



/-! ## On a cell the arguments are the lifted forms -/

theorem prod_ind_eq_psiG (hN : 0 < N) (c : Fin L → ℤ) (z : Fin (m + 1) → ℤ)
    (hcell : ∀ i, c i * N ≤ GzG G i z - 1 ∧ GzG G i z - 1 ≤ c i * N + ((N : ℤ) - 1))
    (S : Finset (Fin L × Bool)) (dd dd' : S → ℕ)
    (hsq : ∀ a, Squarefree (dd a) ∧ Squarefree (dd' a)) :
    ∏ a : S, ((if (dd a : ℤ) ∣ nAG w b r y u N G jj a.1 z then (1 : ℝ) else 0) *
        (if (dd' a : ℤ) ∣ nAG w b r y u N G jj a.1 z then 1 else 0)) =
      psiCG w b r y u N G jj c S dd dd' z := by
  rw [prod_dvd_eq dd dd' hsq]
  unfold psiCG fPG
  refine prod_congr rfl fun p _ => prod_congr rfl fun a _ => ?_
  rw [ind_dvd_eq, cast_nAG w b r y u N G jj hN p c z a.1 (hcell _).1 (hcell _).2]

/-! ## Periodicity, bounds -/

theorem fP_memG (c : Fin L → ℤ) (S : Finset (Fin L × Bool)) (dd dd' : S → ℕ) (p : ℕ)
    (ξ : Fin (m + 1) → ZMod p) :
    0 ≤ fPG w b r y u N G jj c S dd dd' p ξ ∧ fPG w b r y u N G jj c S dd dd' p ξ ≤ 1 := by
  unfold fPG
  constructor
  · exact prod_nonneg fun a _ => by split_ifs <;> norm_num
  · exact prod_le_one₀ (fun a _ => by split_ifs <;> norm_num) (fun a _ => by split_ifs <;> norm_num)

theorem psiC_memG (c : Fin L → ℤ) (S : Finset (Fin L × Bool)) (dd dd' : S → ℕ)
    (z : Fin (m + 1) → ℤ) :
    0 ≤ psiCG w b r y u N G jj c S dd dd' z ∧ psiCG w b r y u N G jj c S dd dd' z ≤ 1 := by
  unfold psiCG
  exact ⟨prod_nonneg fun p _ => (fP_memG w b r y u N G jj c S dd dd' p _).1,
    prod_le_one₀ (fun p _ => (fP_memG w b r y u N G jj c S dd dd' p _).1)
      (fun p _ => (fP_memG w b r y u N G jj c S dd dd' p _).2)⟩

theorem psiC_perG (c : Fin L → ℤ) (S : Finset (Fin L × Bool)) (dd dd' : S → ℕ) :
    Per (∏ p ∈ (∏ a, dd a * dd' a).primeFactors, p) (psiCG w b r y u N G jj c S dd dd') := by
  intro z j
  unfold psiCG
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

theorem cube_avg_psiG (c : Fin L → ℤ) (S : Finset (Fin L × Bool)) (dd dd' : S → ℕ) :
    (∑ k ∈ cube (κ := Fin (m + 1)) (∏ p ∈ (∏ a, dd a * dd' a).primeFactors, p),
        psiCG w b r y u N G jj c S dd dd' k) /
        ((∏ p ∈ (∏ a, dd a * dd' a).primeFactors, p : ℕ) : ℝ) ^ Fintype.card (Fin (m + 1)) =
      ∏ p ∈ (∏ a, dd a * dd' a).primeFactors,
        omegaSysG w b r y u N G jj c S p (univ.filter fun a => p ∣ dd a * dd' a) := by
  unfold psiCG
  rw [crt_cube (fun p ξ => fPG w b r y u N G jj c S dd dd' p ξ) _
    (fun p hp => Nat.prime_of_mem_primeFactors hp)]
  rw [Fintype.card_fin, Nat.cast_prod, ← prod_pow, ← prod_div_distrib]
  refine prod_congr rfl fun p hp => ?_
  rw [← omega_eqG w b r y u N G jj p (Nat.prime_of_mem_primeFactors hp) c S]
  rfl

/-! ## Variation of the cell indicators along lines -/

theorem indC_memG (c : Fin L → ℤ) (z : Fin (m + 1) → ℤ) :
    0 ≤ indCG N G c z ∧ indCG N G c z ≤ 1 := by
  unfold indCG
  constructor
  · exact prod_nonneg fun i _ => by split_ifs <;> norm_num
  · exact prod_le_one₀ (fun i _ => by split_ifs <;> norm_num) (fun i _ => by split_ifs <;> norm_num)

theorem tv_indCG {d : ℕ} (hdeg : ∀ i, (G i).totalDegree ≤ d) (c : Fin L → ℤ) (z : Fin (m + 1) → ℤ)
    (j : Fin (m + 1)) (a : ℤ) (n : ℕ) :
    tv (fun k => indCG N G c (update z j (a + k))) n ≤ 2 * L * (d + 1) := by
  unfold indCG
  have hb : ∀ (q : Prop) [Decidable q], 0 ≤ (if q then (1 : ℝ) else 0) ∧
      (if q then (1 : ℝ) else 0) ≤ 1 := by
    intro q _; split_ifs <;> norm_num
  refine (tv_prod univ (fun i k =>
      (if c i * N ≤ GzG G i (update z j (a + k)) - 1 then (1 : ℝ) else 0) *
      (if GzG G i (update z j (a + k)) - 1 ≤ c i * N + ((N : ℤ) - 1) then 1 else 0))
    (fun i _ k => ⟨mul_nonneg (hb _).1 (hb _).1, mul_le_one₀ (hb _).2 (hb _).1 (hb _).2⟩) n).trans ?_
  calc ∑ i, tv (fun k =>
      (if c i * N ≤ GzG G i (update z j (a + k)) - 1 then (1 : ℝ) else 0) *
      (if GzG G i (update z j (a + k)) - 1 ≤ c i * N + ((N : ℤ) - 1) then 1 else 0)) n
      ≤ ∑ _i : Fin L, (((d : ℝ) + 1) + ((d : ℝ) + 1)) := by
        refine sum_le_sum fun i _ => ?_
        refine (tv_mul (fun k => hb _) (fun k => hb _) n).trans ?_
        exact add_le_add (tv_cell_geG G hdeg i z j _ a n) (tv_cell_leG G hdeg i z j _ a n)
    _ = 2 * L * (d + 1) := by simp; ring


theorem cz_cellG (hN : 0 < N) (z : Fin (m + 1) → ℤ) (i : Fin L) :
    czG N G z i * N ≤ GzG G i z - 1 ∧ GzG G i z - 1 ≤ czG N G z i * N + ((N : ℤ) - 1) :=
  (cell_iff (by exact_mod_cast hN) _ _).mpr rfl

theorem indC_eqG (hN : 0 < N) (c : Fin L → ℤ) (z : Fin (m + 1) → ℤ) :
    indCG N G c z = if c = czG N G z then 1 else 0 := by
  have hN' : (0 : ℤ) < N := by exact_mod_cast hN
  unfold indCG
  by_cases h : c = czG N G z
  · rw [if_pos h]
    refine prod_eq_one fun i _ => ?_
    have := (cell_iff hN' (c i) (GzG G i z - 1)).mpr (by rw [h]; rfl)
    rw [if_pos this.1, if_pos this.2, one_mul]
  · rw [if_neg h]
    obtain ⟨i, hi⟩ : ∃ i, c i ≠ czG N G z i := by
      by_contra hc; push Not at hc; exact h (funext hc)
    refine prod_eq_zero (mem_univ i) ?_
    by_cases h1 : c i * N ≤ GzG G i z - 1
    · by_cases h2 : GzG G i z - 1 ≤ c i * N + ((N : ℤ) - 1)
      · exact absurd ((cell_iff hN' _ _).mp ⟨h1, h2⟩) hi
      · rw [if_neg h2, mul_zero]
    · rw [if_neg h1, zero_mul]

theorem sum_indC_psiG (hN : 0 < N) (K : ℕ) (z : Fin (m + 1) → ℤ) (hz : czG N G z ∈ Cset L K)
    (S : Finset (Fin L × Bool)) (dd dd' : S → ℕ) :
    ∑ c ∈ Cset L K, indCG N G c z * psiCG w b r y u N G jj c S dd dd' z =
      psiCG w b r y u N G jj (czG N G z) S dd dd' z := by
  simp_rw [indC_eqG N G hN, ite_mul, one_mul, zero_mul]
  rw [sum_ite_eq']
  rw [if_pos hz]

theorem sum_indCG (hN : 0 < N) (K : ℕ) (z : Fin (m + 1) → ℤ) (hz : czG N G z ∈ Cset L K) :
    ∑ c ∈ Cset L K, indCG N G c z = 1 := by
  simp_rw [indC_eqG N G hN]
  rw [sum_ite_eq']
  rw [if_pos hz]

/-- The wrap patterns of the box lie in `[−K, K]^L` when `|G_i(z) − z_0| ≤ K N` and
`z_0 ∈ [1, N]`. -/
theorem cz_memG (hN : 0 < N) (K : ℕ) (z : Fin (m + 1) → ℤ) (hx : z 0 ∈ Icc 1 (N : ℤ))
    (hP : ∀ i, |GzG G i z - z 0| ≤ K * N) : czG N G z ∈ Cset L K := by
  unfold Cset
  rw [Fintype.mem_piFinset]
  intro i
  obtain ⟨h1, h2⟩ := cz_cellG N G hN z i
  rw [mem_Icc] at hx ⊢
  obtain ⟨he1, he2⟩ := abs_le.mp (hP i)
  have hN' : (0 : ℤ) < N := by exact_mod_cast hN
  constructor
  · by_contra hc
    push Not at hc
    have : (czG N G z i + K + 1) * N ≤ 0 := by
      have : czG N G z i + K + 1 ≤ 0 := by omega
      nlinarith
    nlinarith
  · by_contra hc
    push Not at hc
    have : 0 ≤ (czG N G z i - K - 1) * N := by
      have : 0 ≤ czG N G z i - K - 1 := by omega
      nlinarith
    nlinarith

/-! ## The pointwise expansion -/

theorem nA_coprimeG (hW : 1 < primorial w) (hb : ∀ i, Nat.Coprime (bJ b r (jj i)) (primorial w))
    (a : Fin L × Bool) (z : Fin (m + 1) → ℤ) :
    nAG w b r y u N G jj a z ≠ 0 ∧
      Nat.Coprime (nAG w b r y u N G jj a z).natAbs (primorial w) := by
  have h0 : IsCoprime ((bJ b r (jj a.1) : ℕ) : ℤ) ((primorial w : ℕ) : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr (hb a.1)
  have h1 := h0.add_mul_left_left (u + wrapN N (GzG G a.1 z) + (if a.2 then y else 0))
  have heq : nAG w b r y u N G jj a z = ((bJ b r (jj a.1) : ℕ) : ℤ) +
      ((primorial w : ℕ) : ℤ) * (u + wrapN N (GzG G a.1 z) + (if a.2 then y else 0)) := by
    unfold nAG; ring
  rw [← heq] at h1
  constructor
  · intro hz
    rw [hz, isCoprime_zero_left, Int.isUnit_iff] at h1
    rcases h1 with h1 | h1 <;> omega
  · have := Int.isCoprime_iff_gcd_eq_one.mp h1
    exact this

theorem prod_nuAt_eqG (χ : ℝ → ℝ) (hχ : ∀ t : ℝ, 1 < |t| → χ t = 0) {R : ℝ} (hR : 1 < R)
    (hW : 1 < primorial w) (hb : ∀ i, Nat.Coprime (bJ b r (jj i)) (primorial w))
    (hN : 0 < N) (K : ℕ) (S : Finset (Fin L × Bool)) (z : Fin (m + 1) → ℤ)
    (hz : czG N G z ∈ Cset L K) :
    ∏ a ∈ S, nuAtG χ w R b r y u N G jj (z 0) (Fin.tail z) a =
      ((Nat.totient (primorial w) : ℝ) / primorial w * Real.log R) ^ #S *
        ∑ dd ∈ Fintype.piFinset (fun _ : S => Icc 1 ⌊R⌋₊),
          ∑ dd' ∈ Fintype.piFinset (fun _ : S => Icc 1 ⌊R⌋₊),
            (∏ a, gyWeight χ R (primorial w) (dd a) * gyWeight χ R (primorial w) (dd' a)) *
              ∑ c ∈ Cset L K, indCG N G c z * psiCG w b r y u N G jj c S dd dd' z := by
  set Nc := (Nat.totient (primorial w) : ℝ) / primorial w * Real.log R with hNc
  have hnu : ∀ a : Fin L × Bool, nuAtG χ w R b r y u N G jj (z 0) (Fin.tail z) a =
      Nc * (∑ e ∈ Icc 1 ⌊R⌋₊, gyWeight χ R (primorial w) e *
        (if (e : ℤ) ∣ nAG w b r y u N G jj a z then 1 else 0)) ^ 2 := by
    intro a
    obtain ⟨hne, hco⟩ := nA_coprimeG w b r y u N G jj hW hb a z
    rw [← sieveSum_expand χ hχ hR _ hne hco]
    simp only [nuAtG, nAG, nuW, Fin.cons_self_tail, hNc]
  rw [← Finset.prod_coe_sort S]
  simp_rw [hnu]
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_coe, prod_sq_sum]
  congr 1
  refine sum_congr rfl fun dd _ => sum_congr rfl fun dd' _ => ?_
  have hsplit : ∏ a : S, (gyWeight χ R (primorial w) (dd a) *
        (if (dd a : ℤ) ∣ nAG w b r y u N G jj a.1 z then (1 : ℝ) else 0)) *
      (gyWeight χ R (primorial w) (dd' a) *
        (if (dd' a : ℤ) ∣ nAG w b r y u N G jj a.1 z then (1 : ℝ) else 0)) =
      (∏ a : S, gyWeight χ R (primorial w) (dd a) * gyWeight χ R (primorial w) (dd' a)) *
        ∏ a : S, ((if (dd a : ℤ) ∣ nAG w b r y u N G jj a.1 z then (1 : ℝ) else 0) *
          (if (dd' a : ℤ) ∣ nAG w b r y u N G jj a.1 z then 1 else 0)) := by
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun a _ => by ring
  rw [hsplit]
  by_cases hsq : ∀ a, Squarefree (dd a) ∧ Squarefree (dd' a)
  · rw [prod_ind_eq_psiG w b r y u N G jj hN (czG N G z) z (cz_cellG N G hN z) S dd dd' hsq,
      sum_indC_psiG w b r y u N G jj hN K z hz]
  · push Not at hsq
    obtain ⟨a, ha⟩ := hsq
    have h0 : ∏ a : S, gyWeight χ R (primorial w) (dd a) * gyWeight χ R (primorial w) (dd' a)
        = 0 := by
      refine prod_eq_zero (mem_univ a) ?_
      by_cases h1 : Squarefree (dd a)
      · rw [gyWeight_eq_zero (ha h1), mul_zero]
      · rw [gyWeight_eq_zero h1, zero_mul]
    rw [h0, zero_mul, zero_mul]

/-! ## The error for one `(d, d', c)` -/

theorem err_oneG {d : ℕ} (hdeg : ∀ i, (G i).totalDegree ≤ d) (a₁ a₂ : ℤ) (h12 : a₁ ≤ a₂)
    (t : Fin m → ℤ) (M : Fin m → ℕ) (hM : ∀ j, 1 ≤ M j) {ms : ℝ} (hms : 0 < ms)
    (hmsI : ms ≤ #(Icc a₁ a₂)) (hmsM : ∀ j, ms ≤ M j) (c : Fin L → ℤ)
    (S : Finset (Fin L × Bool)) (dd dd' : S → ℕ) :
    |∑ z ∈ Fintype.piFinset (fun i => Icc (loZ a₁ t i) (hiZ a₂ t M i)),
        indCG N G c z * psiCG w b r y u N G jj c S dd dd' z -
      (∑ z ∈ Fintype.piFinset (fun i => Icc (loZ a₁ t i) (hiZ a₂ t M i)), indCG N G c z) *
        ∏ p ∈ (∏ a, dd a * dd' a).primeFactors,
          omegaSysG w b r y u N G jj c S p (univ.filter fun a => p ∣ dd a * dd' a)| ≤
      (m + 1) * ((#(Fintype.piFinset (fun i => Icc (loZ a₁ t i) (hiZ a₂ t M i))) : ℝ) *
        (2 * ((∏ p ∈ (∏ a, dd a * dd' a).primeFactors, p : ℕ) : ℝ) *
          (1 + 2 * L * (d + 1))) / ms) := by
  set D := ∏ p ∈ (∏ a, dd a * dd' a).primeFactors, p with hD
  have hD0 : 0 < D := prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  have hn : ∀ j, loZ a₁ t j ≤ hiZ a₂ t M j := by
    refine Fin.cases ?_ (fun j => ?_)
    · simpa [loZ, hiZ] using h12
    · simp only [loZ, hiZ, Fin.cons_succ]
      have := hM j
      omega
  have hmain := equi_main hD0 (psiC_perG w b r y u N G jj c S dd dd')
    (fun z => abs_le.mpr ⟨by linarith [(psiC_memG w b r y u N G jj c S dd dd' z).1],
      (psiC_memG w b r y u N G jj c S dd dd' z).2⟩)
    (loZ a₁ t) (hiZ a₂ t M) hn (indCG N G c) (indC_memG N G c)
    (V := 2 * L * (d + 1)) (fun z j => tv_indCG N G hdeg c z j _ _)
  rw [cube_avg_psiG] at hmain
  refine hmain.trans ?_
  have hside : ∀ j : Fin (m + 1), ms ≤ ((hiZ a₂ t M j + 1 - loZ a₁ t j).toNat : ℝ) := by
    refine Fin.cases ?_ (fun j => ?_)
    · rw [side_zero]; exact hmsI
    · rw [side_succ]; exact hmsM j
  have hnum : 0 ≤ (#(Fintype.piFinset (fun i => Icc (loZ a₁ t i) (hiZ a₂ t M i))) : ℝ) *
      (2 * (D : ℝ) * (1 + 2 * L * (d + 1))) := by positivity
  calc ∑ j : Fin (m + 1), (#(Fintype.piFinset (fun i => Icc (loZ a₁ t i) (hiZ a₂ t M i))) : ℝ) *
        (2 * (D : ℝ) * (1 + 2 * L * (d + 1))) / ((hiZ a₂ t M j + 1 - loZ a₁ t j).toNat : ℝ)
      ≤ ∑ _j : Fin (m + 1), (#(Fintype.piFinset (fun i => Icc (loZ a₁ t i) (hiZ a₂ t M i))) : ℝ) *
        (2 * (D : ℝ) * (1 + 2 * L * (d + 1))) / ms := by
        refine sum_le_sum fun j _ => ?_
        exact div_le_div_of_nonneg_left hnum hms (hside j)
    _ = _ := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring


/-! ## The decomposition -/

theorem nuAvg_decompG {d : ℕ} (χ : ℝ → ℝ) (hχ : ∀ t : ℝ, 1 < |t| → χ t = 0) {Cχ : ℝ}
    (hCχ : ∀ t, |χ t| ≤ Cχ) {R : ℝ} (hR : 1 < R) (hW : 1 < primorial w)
    (hb : ∀ i, Nat.Coprime (bJ b r (jj i)) (primorial w)) (hN : 0 < N)
    (hdeg : ∀ i, (G i).totalDegree ≤ d) (a₁ a₂ : ℤ) (h12 : a₁ ≤ a₂)
    (hI : Icc a₁ a₂ ⊆ Icc 1 (N : ℤ)) (t : Fin m → ℤ) (M : Fin m → ℕ) (hM : ∀ j, 1 ≤ M j)
    {ms : ℝ} (hms : 0 < ms) (hmsI : ms ≤ #(Icc a₁ a₂)) (hmsM : ∀ j, ms ≤ M j) (K : ℕ)
    (hP : ∀ i, ∀ x ∈ Icc a₁ a₂, ∀ mv ∈ boxM t M, |GzG G i (Fin.cons x mv) - x| ≤ K * N)
    (S : Finset (Fin L × Bool)) :
    ∃ wt : (Fin L → ℤ) → ℝ, (∀ c, 0 ≤ wt c) ∧ ∑ c ∈ Cset L K, wt c = 1 ∧
      |nuAvgG χ w R b r y u N (Icc a₁ a₂) t M G jj S -
          ∑ c ∈ Cset L K, wt c * GYSum χ R w (omegaSysG w b r y u N G jj c S)| ≤
        ((Nat.totient (primorial w) : ℝ) / primorial w * Real.log R) ^ #S * (Cχ ^ 2) ^ #S *
          ((2 * K + 1) ^ L : ℕ) *
          ((m + 1) * (2 * (⌊R⌋₊ : ℝ) ^ (4 * #S) * (1 + 2 * L * (d + 1)) / ms)) := by
  classical
  set Z := Fintype.piFinset (fun i => Icc (loZ a₁ t i) (hiZ a₂ t M i)) with hZ
  set Nc := (Nat.totient (primorial w) : ℝ) / primorial w * Real.log R with hNc
  set DD := Fintype.piFinset (fun _ : S => Icc 1 ⌊R⌋₊) with hDD
  set Λ : (S → ℕ) → (S → ℕ) → ℝ := fun dd dd' =>
    ∏ a, gyWeight χ R (primorial w) (dd a) * gyWeight χ R (primorial w) (dd' a) with hΛ
  set ψ := fun c dd dd' z => psiCG w b r y u N G jj c S dd dd' z with hψ
  set av : (Fin L → ℤ) → (S → ℕ) → (S → ℕ) → ℝ := fun c dd dd' =>
    ∏ p ∈ (∏ a, dd a * dd' a).primeFactors,
      omegaSysG w b r y u N G jj c S p (univ.filter fun a => p ∣ dd a * dd' a) with hav
  set Ic : (Fin L → ℤ) → ℝ := fun c => ∑ z ∈ Z, indCG N G c z with hIc
  have hn : ∀ j, loZ a₁ t j ≤ hiZ a₂ t M j := by
    refine Fin.cases ?_ (fun j => ?_)
    · simpa [loZ, hiZ] using h12
    · simp only [loZ, hiZ, Fin.cons_succ]
      have := hM j
      omega
  have hZpos : (0 : ℝ) < #Z := by
    have : loZ a₁ t ∈ Z := by
      rw [hZ, Fintype.mem_piFinset]; intro i; exact mem_Icc.mpr ⟨le_rfl, hn i⟩
    exact_mod_cast card_pos.mpr ⟨_, this⟩
  have hNc0 : 0 ≤ Nc := by
    have : 0 ≤ Real.log R := Real.log_nonneg hR.le
    positivity
  -- membership of the cell of each `z ∈ Z`
  have hczZ : ∀ z ∈ Z, czG N G z ∈ Cset L K := by
    intro z hz
    rw [hZ, Fin.mem_piFinset_iff_zero_tail] at hz
    have hz0 : z 0 ∈ Icc a₁ a₂ := by simpa [loZ, hiZ] using hz.1
    have hzt : Fin.tail z ∈ boxM t M := by
      have h2 := hz.2
      rw [Fintype.mem_piFinset] at h2
      unfold boxM
      rw [Fintype.mem_piFinset]
      intro j
      simpa [Fin.tail, loZ, hiZ] using h2 j
    exact cz_memG N G hN K z (hI hz0) fun i => by
      have := hP i (z 0) hz0 (Fin.tail z) hzt
      rwa [Fin.cons_self_tail] at this
  -- the weights
  refine ⟨fun c => Ic c / #Z, fun c => div_nonneg
    (sum_nonneg fun z _ => (indC_memG N G c z).1) hZpos.le, ?_, ?_⟩
  · rw [← sum_div, div_eq_one_iff_eq hZpos.ne', hIc]
    simp only
    rw [sum_comm]
    rw [sum_congr rfl fun z hz => sum_indCG N G hN K z (hczZ z hz)]
    simp
  -- (a) the `ν`-average
  have ha : nuAvgG χ w R b r y u N (Icc a₁ a₂) t M G jj S =
      (1 / #Z) * (Nc ^ #S * ∑ dd ∈ DD, ∑ dd' ∈ DD, Λ dd dd' *
        ∑ c ∈ Cset L K, ∑ z ∈ Z, indCG N G c z * ψ c dd dd' z) := by
    unfold nuAvgG
    rw [sum_box]
    have hc := card_box a₁ a₂ t M
    rw [← hZ] at hc
    rw [show (1 / (#(Icc a₁ a₂) : ℝ)) * (1 / #(boxM t M)) = 1 / #Z by
      rw [hc, one_div_mul_one_div]]
    congr 1
    rw [sum_congr rfl fun z hz =>
      prod_nuAt_eqG w b r y u N G jj χ hχ hR hW hb hN K S z (hczZ z hz)]
    rw [← mul_sum]
    congr 1
    rw [sum_comm]
    refine sum_congr rfl fun dd _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun dd' _ => ?_
    rw [← mul_sum]
    congr 1
    rw [sum_comm]
  -- (b) the weighted GY sums
  have hb' : ∑ c ∈ Cset L K, Ic c / #Z * GYSum χ R w (omegaSysG w b r y u N G jj c S) =
      (1 / #Z) * (Nc ^ #S * ∑ dd ∈ DD, ∑ dd' ∈ DD, Λ dd dd' *
        ∑ c ∈ Cset L K, Ic c * av c dd dd') := by
    unfold GYSum
    rw [Fintype.card_coe]
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun dd _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun dd' _ => ?_
    refine sum_congr rfl fun c _ => ?_
    simp only [hav, hΛ]
    ring
  have hdiff : nuAvgG χ w R b r y u N (Icc a₁ a₂) t M G jj S -
      ∑ c ∈ Cset L K, Ic c / #Z * GYSum χ R w (omegaSysG w b r y u N G jj c S) =
      (1 / #Z) * (Nc ^ #S * ∑ dd ∈ DD, ∑ dd' ∈ DD, Λ dd dd' *
        ∑ c ∈ Cset L K, (∑ z ∈ Z, indCG N G c z * ψ c dd dd' z - Ic c * av c dd dd')) := by
    rw [ha, hb']
    simp only [sum_sub_distrib, mul_sub]
  rw [hdiff]
  -- the bound
  set E := (m + 1) * ((#Z : ℝ) * (2 * (⌊R⌋₊ : ℝ) ^ (2 * #S) * (1 + 2 * L * (d + 1))) / ms)
    with hE
  have hG : ∀ dd ∈ DD, ∀ dd' ∈ DD, ∀ c,
      |∑ z ∈ Z, indCG N G c z * ψ c dd dd' z - Ic c * av c dd dd'| ≤ E := by
    intro dd hdd dd' hdd' c
    refine (err_oneG w b r y u N G jj hdeg a₁ a₂ h12 t M hM hms hmsI hmsM c S dd dd').trans ?_
    have hD := rad_le dd dd' hdd hdd'
    have h1 : (0 : ℝ) ≤ 1 + 2 * L * (d + 1) := by positivity
    rw [hE]
    gcongr
  have hCχ0 : 0 ≤ Cχ := (abs_nonneg _).trans (hCχ 0)
  have hE0 : 0 ≤ E := by rw [hE]; positivity
  calc |1 / (#Z : ℝ) * (Nc ^ #S * ∑ dd ∈ DD, ∑ dd' ∈ DD, Λ dd dd' *
        ∑ c ∈ Cset L K, (∑ z ∈ Z, indCG N G c z * ψ c dd dd' z - Ic c * av c dd dd'))|
      ≤ 1 / (#Z : ℝ) * (Nc ^ #S * ∑ dd ∈ DD, ∑ dd' ∈ DD, (Cχ ^ 2) ^ #S *
        ∑ c ∈ Cset L K, E) := by
        rw [abs_mul, abs_of_nonneg (by positivity), abs_mul, abs_of_nonneg (by positivity)]
        gcongr
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun dd hdd => ?_)
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun dd' hdd' => ?_)
        rw [abs_mul]
        refine mul_le_mul (abs_Lambda_le hCχ R _ dd dd') ?_ (abs_nonneg _) (by positivity)
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun c _ => hG dd hdd dd' hdd' c)
    _ = _ := by
        have hcard : (#DD : ℝ) = (⌊R⌋₊ : ℝ) ^ #S := by
          rw [hDD, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_coe,
            Nat.card_Icc]
          push_cast; ring_nf
        simp only [sum_const, nsmul_eq_mul, card_Cset]
        rw [hcard, hE]
        field_simp
        ring

end H4P.HL.E.MajFull
