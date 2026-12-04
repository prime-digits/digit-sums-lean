import Mathlib

/-!
# D12 §2: Gowers norms, a Fourier bound and an interval-to-cyclic transfer

Paper: `papers/D12-block-functions/block_functions.tex`, Section `sec:gowers`
(Lemma `lem:U2`, Lemma `lem:transfer`, Corollary `cor:cyclic`), with the notation of §1:
`Λ_k(F) = Σ_{x, h} ∏_ω C^{|ω|} F(x + ω·h)`, `Π_k(N)` the cubes with all vertices in `[0,N)`,
`‖f‖_{U^k[N]}^{2^k} = Λ_k(f 1_{[0,N)}) / #Π_k(N)`, and `‖·‖_{U^k(ℤ/Mℤ)}` the usual cyclic norm.

* `lemma_U2`: Lemma U2 in full (real `θ`, constant `8^{1/4}`).
* `cycLambda_readOn`: the lifting identity `Ñ^{k+1}‖G‖_{U^k(ℤ/Ñℤ)}^{2^k} = Λ_k(G)` for `Ñ ≥ (k+1)N`.
* `Lambda_succ_re_nonneg`, `gowersIntPow_nonneg`, `gowersCycPow_nonneg`: the `2^k`-th powers of
  the norms are real and `≥ 0` for `k ≥ 1`.
* `per_decomp`: `f_per(z mod N) = Σ_{q=0}^k G(z - qN)` for `0 ≤ z < (k+1)N`.
* `lemma_transfer_consequence`: the second display of Lemma transfer, from the first display
  \eqref{eq:transfer}, which is NOT proved here and is the hypothesis `TransferIneq`.
* `cor_cyclic`: Corollary cyclic, from `TransferIneq` (for `N = g^M`) and power-saving uniformity.
-/

namespace DigitSums
namespace D12Gowers

open Finset Complex

/-- `e(θ) = exp(2πiθ)`. -/
noncomputable def e (θ : ℝ) : ℂ := Complex.exp (2 * Real.pi * I * θ)

/-- Complex conjugation applied `|ω|` times. -/
def conjPow {k : ℕ} (ω : Fin k → Bool) (z : ℂ) : ℂ :=
  if Even (univ.filter fun i => ω i = true).card then z else (starRingEnd ℂ) z

/-- The vertex `x + ω·h` of the cube. -/
def vertex {k : ℕ} (x : ℤ) (h : Fin k → ℤ) (ω : Fin k → Bool) : ℤ :=
  x + ∑ i, if ω i then h i else 0

/-- `∏_ω C^{|ω|} F(x + ω·h)`. -/
noncomputable def cubeTerm {k : ℕ} (F : ℤ → ℂ) (x : ℤ) (h : Fin k → ℤ) : ℂ :=
  ∏ ω : Fin k → Bool, conjPow ω (F (vertex x h ω))

/-- The box `[0,N) × (-N,N)^k`, which contains every cube with all vertices in `[0,N)`. -/
def box (k N : ℕ) : Finset (ℤ × (Fin k → ℤ)) :=
  Ico (0 : ℤ) N ×ˢ Fintype.piFinset (fun _ => Ioo (-(N : ℤ)) N)

/-- `F ↦ f 1_{[0,N)}`. -/
def ind (N : ℕ) (f : ℤ → ℂ) : ℤ → ℂ := fun n => if 0 ≤ n ∧ n < (N : ℤ) then f n else 0

/-- `Λ_k(F)`, the sum over the box (equal to the sum over all of `ℤ^{k+1}` for `F` supported in
`[0,N)`, see `cubeTerm_ind_eq_zero_of_not_mem_box`). -/
noncomputable def Lambda (k N : ℕ) (F : ℤ → ℂ) : ℂ := ∑ p ∈ box k N, cubeTerm F p.1 p.2

/-- `Π_k(N)`: the `(x,h) ∈ ℤ^{k+1}` with all vertices in `[0,N)` (all lie in `box k N`, see
`mem_box_of_vertices`). -/
def PiSet (k N : ℕ) : Finset (ℤ × (Fin k → ℤ)) :=
  (box k N).filter fun p => ∀ ω : Fin k → Bool, 0 ≤ vertex p.1 p.2 ω ∧ vertex p.1 p.2 ω < N

/-- `‖f‖_{U^k[N]}^{2^k} = Λ_k(f 1_{[0,N)}) / #Π_k(N)` (paper, §1 notation). -/
noncomputable def gowersIntPow (k N : ℕ) (f : ℤ → ℂ) : ℝ :=
  (Lambda k N (ind N f)).re / (PiSet k N).card

/-- The interval Gowers norm `‖f‖_{U^k[N]}`. -/
noncomputable def gowersInt (k N : ℕ) (f : ℤ → ℂ) : ℝ :=
  gowersIntPow k N f ^ ((1 : ℝ) / 2 ^ k)

/-! ### The box is faithful -/

lemma ind_eq_zero {N : ℕ} {f : ℤ → ℂ} {m : ℤ} (hm : ¬(0 ≤ m ∧ m < (N : ℤ))) : ind N f m = 0 := by
  simp [ind, hm]


lemma vertex_zero {k : ℕ} (x : ℤ) (h : Fin k → ℤ) : vertex x h (fun _ => false) = x := by
  simp [vertex]

lemma vertex_single {k : ℕ} (x : ℤ) (h : Fin k → ℤ) (i : Fin k) :
    vertex x h (fun j => decide (j = i)) = x + h i := by
  simp [vertex]

lemma mem_box_of_vertices {k N : ℕ} (x : ℤ) (h : Fin k → ℤ)
    (hv : ∀ ω : Fin k → Bool, 0 ≤ vertex x h ω ∧ vertex x h ω < N) : (x, h) ∈ box k N := by
  have h0 := hv (fun _ => false)
  rw [vertex_zero] at h0
  simp only [box, mem_product, mem_Ico, Fintype.mem_piFinset, mem_Ioo]
  refine ⟨h0, fun i => ?_⟩
  have hi := hv (fun j => decide (j = i))
  rw [vertex_single] at hi
  constructor <;> omega

lemma cubeTerm_ind_eq_zero_of_not_mem_box {k N : ℕ} (f : ℤ → ℂ) (x : ℤ) (h : Fin k → ℤ)
    (hx : (x, h) ∉ box k N) : cubeTerm (ind N f) x h = 0 := by
  by_contra hne
  apply hx
  apply mem_box_of_vertices
  intro ω
  by_contra hω
  apply hne
  apply Finset.prod_eq_zero (Finset.mem_univ ω)
  have h0 : ind N f (vertex x h ω) = 0 := ind_eq_zero hω
  rw [h0]; unfold conjPow; split_ifs <;> simp

/-! ### Lemma U2 -/

lemma e_conj (t : ℝ) : (starRingEnd ℂ) (e t) = e (-t) := by
  unfold e
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  push_cast; ring

lemma e_add (a b : ℝ) : e a * e b = e (a + b) := by
  unfold e
  rw [← Complex.exp_add]
  congr 1
  push_cast; ring

lemma norm_e (t : ℝ) : ‖e t‖ = 1 := by
  unfold e
  rw [Complex.norm_exp]
  simp

/-- Shift of a sum of a function supported in `[0,N)`. -/
lemma sum_shift (N : ℕ) (g : ℤ → ℂ) (hg : ∀ m, ¬(0 ≤ m ∧ m < (N : ℤ)) → g m = 0) (n : ℤ)
    (hn : 0 ≤ n ∧ n < (N : ℤ)) :
    ∑ h ∈ Ioo (-(N : ℤ)) N, g (n + h) = ∑ m ∈ Ico (0 : ℤ) N, g m := by
  rw [← Finset.sum_image (f := g) (s := Ioo (-(N : ℤ)) N) (g := (n + ·))
    (fun a _ b _ hab => by simpa using hab), image_add_left_Ioo]
  symm
  apply Finset.sum_subset
  · intro m hm
    simp only [mem_Ico] at hm
    simp only [mem_Ioo]
    omega
  · intro m _ hm
    apply hg
    simpa using hm

lemma sum_piFinset_two (s : Finset ℤ) (g : (Fin 2 → ℤ) → ℂ) :
    ∑ h ∈ Fintype.piFinset (fun _ : Fin 2 => s), g h = ∑ a ∈ s, ∑ b ∈ s, g ![a, b] := by
  rw [← Finset.sum_product']
  apply Finset.sum_bij' (fun h _ => (h 0, h 1)) (fun p _ => ![p.1, p.2])
  · intro h hh
    simp only [Fintype.mem_piFinset] at hh
    simp [hh 0, hh 1]
  · intro p hp
    simp only [mem_product] at hp
    simp only [Fintype.mem_piFinset]
    intro i; fin_cases i <;> simp [hp.1, hp.2]
  · intro h _
    ext i; fin_cases i <;> rfl
  · intro p _
    rfl
  · intro h _
    congr 1
    ext i; fin_cases i <;> rfl

lemma cubeTerm_two (F : ℤ → ℂ) (x a b : ℤ) :
    cubeTerm F x ![a, b] =
      F x * (starRingEnd ℂ) (F (x + a)) * (starRingEnd ℂ) (F (x + b)) * F (x + a + b) := by
  unfold cubeTerm
  rw [← (piFinTwoEquiv fun _ => Bool).symm.prod_comp]
  simp only [Fintype.prod_prod_type, Fintype.prod_bool]
  have e1 : (univ.filter fun i : Fin 2 => ![false, false] i = true).card = 0 := by decide
  have e2 : (univ.filter fun i : Fin 2 => ![false, true] i = true).card = 1 := by decide
  have e3 : (univ.filter fun i : Fin 2 => ![true, false] i = true).card = 1 := by decide
  have e4 : (univ.filter fun i : Fin 2 => ![true, true] i = true).card = 2 := by decide
  have q1 : (piFinTwoEquiv fun _ => Bool).symm (false, false) = ![false, false] := rfl
  have q2 : (piFinTwoEquiv fun _ => Bool).symm (false, true) = ![false, true] := rfl
  have q3 : (piFinTwoEquiv fun _ => Bool).symm (true, false) = ![true, false] := rfl
  have q4 : (piFinTwoEquiv fun _ => Bool).symm (true, true) = ![true, true] := rfl
  simp only [q1, q2, q3, q4, conjPow, e1, e2, e3, e4]
  simp [vertex, Fin.sum_univ_two]
  ring_nf

/-- `A(h) = Σ_n F(n) \overline{F(n+h)}`. -/
noncomputable def autocorr (N : ℕ) (F : ℤ → ℂ) (h : ℤ) : ℂ :=
  ∑ n ∈ Ico (0 : ℤ) N, F n * (starRingEnd ℂ) (F (n + h))

/-- `Λ_2(F) = Σ_h |Σ_n F(n) \overline{F(n+h)}|²` (paper's proof of Lemma U2). -/
lemma Lambda_two (N : ℕ) (f : ℤ → ℂ) :
    Lambda 2 N (ind N f) = ∑ h ∈ Ioo (-(N : ℤ)) N,
      autocorr N (ind N f) h * (starRingEnd ℂ) (autocorr N (ind N f) h) := by
  set F := ind N f with hF
  unfold Lambda box
  rw [Finset.sum_product]
  simp_rw [sum_piFinset_two, cubeTerm_two]
  have key : ∀ x ∈ Ico (0 : ℤ) N, ∀ a : ℤ,
      ∑ b ∈ Ioo (-(N : ℤ)) N,
        F x * (starRingEnd ℂ) (F (x + a)) * (starRingEnd ℂ) (F (x + b)) * F (x + a + b) =
      F x * (starRingEnd ℂ) (F (x + a)) *
        ∑ m ∈ Ico (0 : ℤ) N, (starRingEnd ℂ) (F m) * F (m + a) := by
    intro x hx a
    rw [mul_sum, ← sum_shift N (fun m => F x * (starRingEnd ℂ) (F (x + a)) *
      ((starRingEnd ℂ) (F m) * F (m + a))) _ x (by simpa using hx)]
    · apply sum_congr rfl; intro b _
      rw [show x + a + b = x + b + a by ring]; ring
    · intro m hm
      simp [hF, ind_eq_zero hm]
  rw [sum_congr rfl (fun x hx => sum_congr rfl (fun a _ => key x hx a)), sum_comm]
  apply sum_congr rfl; intro a _
  unfold autocorr
  rw [map_sum, sum_mul]
  apply sum_congr rfl; intro x _
  simp [map_mul]

lemma Lambda_two_eq_sum_sq (N : ℕ) (f : ℤ → ℂ) :
    (Lambda 2 N (ind N f)).re = ∑ h ∈ Ioo (-(N : ℤ)) N, ‖autocorr N (ind N f) h‖ ^ 2 := by
  rw [Lambda_two, Complex.re_sum]
  apply sum_congr rfl; intro h _
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

lemma card_box (k N : ℕ) : (box k N).card = N * (2 * N - 1) ^ k := by
  simp only [box, card_product, Fintype.card_piFinset, Int.card_Ico, Int.card_Ioo, prod_const,
    card_univ, Fintype.card_fin]
  congr 2
  omega

lemma card_PiSet_le (k N : ℕ) : (PiSet k N).card ≤ N * (2 * N - 1) ^ k :=
  (card_box k N) ▸ card_filter_le _ _

lemma zero_mem_PiSet (k N : ℕ) (hN : 1 ≤ N) : ((0 : ℤ), (fun _ => (0 : ℤ))) ∈ PiSet k N := by
  simp only [PiSet, mem_filter]
  refine ⟨mem_box_of_vertices _ _ ?_, ?_⟩ <;>
  ( intro ω
    simp only [vertex, ite_self, sum_const_zero, add_zero]
    omega)

/-- `|Σ F(n) e(θn)|^4 ≤ (2N-1) Λ_2(F)`. -/
lemma U2_fourth (N : ℕ) (f : ℤ → ℂ) (θ : ℝ) :
    ‖∑ n ∈ Ico (0 : ℤ) N, f n * e (θ * n)‖ ^ 4 ≤
      ((2 * N - 1 : ℕ) : ℝ) * (Lambda 2 N (ind N f)).re := by
  set F := ind N f with hF
  set A := autocorr N F
  have hSF : ∑ n ∈ Ico (0 : ℤ) N, f n * e (θ * n) = ∑ n ∈ Ico (0 : ℤ) N, F n * e (θ * n) := by
    apply sum_congr rfl; intro n hn
    simp only [mem_Ico] at hn
    simp [hF, ind, hn]
  rw [hSF]
  set S := ∑ n ∈ Ico (0 : ℤ) N, F n * e (θ * n)
  have hS2 : ((‖S‖ ^ 2 : ℝ) : ℂ) = ∑ h ∈ Ioo (-(N : ℤ)) N, e (-(θ * h)) * A h := by
    push_cast
    rw [← Complex.mul_conj']
    simp only [S, map_sum, sum_mul, mul_sum, map_mul, e_conj]
    have step : ∀ n ∈ Ico (0 : ℤ) N,
        ∑ m ∈ Ico (0 : ℤ) N, F n * e (θ * n) * ((starRingEnd ℂ) (F m) * e (-(θ * m))) =
        ∑ h ∈ Ioo (-(N : ℤ)) N, e (-(θ * h)) * (F n * (starRingEnd ℂ) (F (n + h))) := by
      intro n hn
      rw [← sum_shift N (fun m => F n * e (θ * n) * ((starRingEnd ℂ) (F m) * e (-(θ * m)))) _ n
        (by simpa using hn)]
      · apply sum_congr rfl; intro h _
        have : e (θ * n) * e (-(θ * ((n + h : ℤ) : ℝ))) = e (-(θ * h)) := by
          rw [e_add]; congr 1; push_cast; ring
        rw [← this]; ring
      · intro m hm
        simp [hF, ind_eq_zero hm]
    rw [sum_comm, sum_congr rfl step, sum_comm]
    apply sum_congr rfl; intro h _
    rw [← mul_sum]
    rfl
  have hle : ‖S‖ ^ 2 ≤ ∑ h ∈ Ioo (-(N : ℤ)) N, ‖A h‖ := by
    have := congrArg (fun z : ℂ => ‖z‖) hS2
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)] at this
    rw [this]
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    apply sum_congr rfl; intro h _
    rw [norm_mul, norm_e, one_mul]
  have hcs := sq_sum_le_card_mul_sum_sq (s := Ioo (-(N : ℤ)) N) (f := fun h => ‖A h‖)
  have hcard : (Ioo (-(N : ℤ)) N).card = 2 * N - 1 := by
    rw [Int.card_Ioo]; omega
  rw [hcard] at hcs
  rw [Lambda_two_eq_sum_sq]
  calc ‖S‖ ^ 4 = (‖S‖ ^ 2) ^ 2 := by ring
    _ ≤ (∑ h ∈ Ioo (-(N : ℤ)) N, ‖A h‖) ^ 2 := by gcongr
    _ ≤ _ := hcs

/-- **Lemma U2.**
Paper: D12 §2, Lemma `lem:U2` ("U² controls exponential sums"): for `N ≥ 1`, `f : [0,N) → ℂ`
and real `θ`, `|Σ_{0≤n<N} f(n) e(θn)| ≤ 8^{1/4} N ‖f‖_{U²[N]}`, with the interval norm
`‖f‖_{U²[N]}^4 = Λ_2(f 1_{[0,N)})/#Π_2(N)` of the paper.
Fully covered (real `θ`, the paper's constant); we also record that `‖f‖_{U²[N]}^4 ≥ 0`, so the
fourth root is the real one. -/
theorem lemma_U2 (N : ℕ) (hN : 1 ≤ N) (f : ℤ → ℂ) (θ : ℝ) :
    0 ≤ gowersIntPow 2 N f ∧
    ‖∑ n ∈ Ico (0 : ℤ) N, f n * e (θ * n)‖ ≤ (8 : ℝ) ^ ((1 : ℝ) / 4) * N * gowersInt 2 N f := by
  set S := ∑ n ∈ Ico (0 : ℤ) N, f n * e (θ * n)
  set L := (Lambda 2 N (ind N f)).re
  set P : ℝ := ((PiSet 2 N).card : ℝ)
  have hL : 0 ≤ L := by
    simp only [L]; rw [Lambda_two_eq_sum_sq]; positivity
  have hP1 : (1 : ℝ) ≤ P := by
    have := card_pos.mpr ⟨_, zero_mem_PiSet 2 N hN⟩
    simp only [P]; exact_mod_cast this
  have hPle : P ≤ (N : ℝ) * (2 * N - 1) ^ 2 := by
    have := card_PiSet_le 2 N
    have h2 : ((2 * N - 1 : ℕ) : ℝ) = 2 * N - 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    simp only [P]
    rw [← h2]; exact_mod_cast this
  have hpow : gowersIntPow 2 N f = L / P := rfl
  have hpow0 : 0 ≤ gowersIntPow 2 N f := by rw [hpow]; positivity
  refine ⟨hpow0, ?_⟩
  have h4 := U2_fourth N f θ
  have h2N : ((2 * N - 1 : ℕ) : ℝ) = 2 * N - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [h2N] at h4
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hLP : L = P * gowersIntPow 2 N f := by
    rw [hpow]; field_simp
  have h4' : ‖S‖ ^ 4 ≤ 8 * (N : ℝ) ^ 4 * gowersIntPow 2 N f := by
    calc ‖S‖ ^ 4 ≤ (2 * N - 1) * L := h4
      _ = (2 * N - 1) * P * gowersIntPow 2 N f := by rw [hLP]; ring
      _ ≤ (2 * N - 1) * ((N : ℝ) * (2 * N - 1) ^ 2) * gowersIntPow 2 N f := by
          gcongr; linarith
      _ ≤ 8 * (N : ℝ) ^ 4 * gowersIntPow 2 N f := by
          apply mul_le_mul_of_nonneg_right _ hpow0
          nlinarith [sq_nonneg ((N : ℝ)), mul_pos (by linarith : (0:ℝ) < N) (by linarith : (0:ℝ) < N),
            mul_pos (mul_pos (by linarith : (0:ℝ) < N) (by linarith : (0:ℝ) < N)) (by linarith : (0:ℝ) < N)]
  have hroot : ‖S‖ = (‖S‖ ^ 4) ^ ((1 : ℝ) / 4) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]; norm_num
  rw [hroot]
  unfold gowersInt
  have h14 : (1 : ℝ) / 2 ^ 2 = 1 / 4 := by norm_num
  rw [h14]
  calc (‖S‖ ^ 4) ^ ((1 : ℝ) / 4) ≤ (8 * (N : ℝ) ^ 4 * gowersIntPow 2 N f) ^ ((1 : ℝ) / 4) :=
        Real.rpow_le_rpow (by positivity) h4' (by norm_num)
    _ = (8 : ℝ) ^ ((1 : ℝ) / 4) * N * gowersIntPow 2 N f ^ ((1 : ℝ) / 4) := by
        rw [Real.mul_rpow (by positivity) hpow0, Real.mul_rpow (by norm_num) (by positivity)]
        congr 2
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num

/-! ### Cyclic Gowers norms and the lifting identity -/

/-- The vertex `x + ω·h` in `ℤ/Mℤ`. -/
def cycVertex {k M : ℕ} (x : ZMod M) (h : Fin k → ZMod M) (ω : Fin k → Bool) : ZMod M :=
  x + ∑ i, if ω i then h i else 0

/-- `∏_ω C^{|ω|} φ(x + ω·h)` on `ℤ/Mℤ`. -/
noncomputable def cycTerm {k M : ℕ} (φ : ZMod M → ℂ) (x : ZMod M) (h : Fin k → ZMod M) : ℂ :=
  ∏ ω : Fin k → Bool, conjPow ω (φ (cycVertex x h ω))

/-- `Σ_{x, h ∈ ℤ/Mℤ} ∏_ω C^{|ω|} φ(x + ω·h)`, i.e. `M^{k+1} ‖φ‖_{U^k(ℤ/Mℤ)}^{2^k}`. -/
noncomputable def cycLambda (k M : ℕ) [NeZero M] (φ : ZMod M → ℂ) : ℂ :=
  ∑ p : ZMod M × (Fin k → ZMod M), cycTerm φ p.1 p.2

/-- `‖φ‖_{U^k(ℤ/Mℤ)}^{2^k}` (the usual Gowers norm, averages over `ℤ/Mℤ`). -/
noncomputable def gowersCycPow (k M : ℕ) [NeZero M] (φ : ZMod M → ℂ) : ℝ :=
  (cycLambda k M φ).re / (M : ℝ) ^ (k + 1)

/-- `‖φ‖_{U^k(ℤ/Mℤ)}`. -/
noncomputable def gowersCyc (k M : ℕ) [NeZero M] (φ : ZMod M → ℂ) : ℝ :=
  gowersCycPow k M φ ^ ((1 : ℝ) / 2 ^ k)

/-- `f 1_{[0,N)}` read on `ℤ/Mℤ` (residues represented in `[0,M)`). With `M = N` this is the
periodisation `f_per` of `f|_{[0,N)}`; with `M = (k+2)N` it is the paper's `G`. -/
def readOn (M N : ℕ) (f : ℤ → ℂ) : ZMod M → ℂ := fun y => ind N f (y.val : ℤ)

lemma readOn_self (N : ℕ) [NeZero N] (f : ℤ → ℂ) (y : ZMod N) :
    readOn N N f y = f (y.val : ℤ) := by
  have := ZMod.val_lt y
  have hc : (0 : ℤ) ≤ (y.val : ℤ) ∧ (y.val : ℤ) < N := ⟨by positivity, by exact_mod_cast this⟩
  simp only [readOn, ind, hc, and_self, ite_true]

lemma readOn_cast (M N : ℕ) [NeZero M] (f : ℤ → ℂ) (z : ℤ) (h1 : (N : ℤ) - M ≤ z)
    (h2 : z < M) : readOn M N f (z : ZMod M) = ind N f z := by
  have hM : (0 : ℤ) < M := by have := NeZero.pos M; exact_mod_cast this
  simp only [readOn]
  rw [ZMod.val_intCast]
  rcases le_or_gt 0 z with hz | hz
  · rw [Int.emod_eq_of_lt hz h2]
  · have : z % (M : ℤ) = z + M := by
      rw [← Int.add_mul_emod_self_left z M 1, mul_one, Int.emod_eq_of_lt (by omega) (by omega)]
    rw [this, ind_eq_zero (by omega), ind_eq_zero (by omega)]

lemma cycVertex_cast {k M : ℕ} (x : ℤ) (h : Fin k → ℤ) (ω : Fin k → Bool) :
    cycVertex (x : ZMod M) (fun i => (h i : ZMod M)) ω = ((vertex x h ω : ℤ) : ZMod M) := by
  simp only [cycVertex, vertex]
  push_cast
  rfl

lemma vertex_bounds {k N : ℕ} (x : ℤ) (h : Fin k → ℤ) (hp : (x, h) ∈ box k N)
    (ω : Fin k → Bool) :
    -((k : ℤ) * (N - 1)) ≤ vertex x h ω ∧ vertex x h ω ≤ ((k : ℤ) + 1) * (N - 1) := by
  simp only [box, mem_product, mem_Ico, Fintype.mem_piFinset, mem_Ioo] at hp
  obtain ⟨hx, hh⟩ := hp
  have up : ∑ i, (if ω i then h i else 0) ≤ ∑ _i : Fin k, ((N : ℤ) - 1) := by
    apply sum_le_sum; intro i _
    have := hh i
    split_ifs <;> omega
  have lo : ∑ _i : Fin k, (-((N : ℤ) - 1)) ≤ ∑ i, (if ω i then h i else 0) := by
    apply sum_le_sum; intro i _
    have := hh i
    split_ifs <;> omega
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at up lo
  simp only [vertex]
  constructor <;> nlinarith

lemma conjPow_ne_zero {k : ℕ} {ω : Fin k → Bool} {z : ℂ} (h : conjPow ω z ≠ 0) : z ≠ 0 := by
  unfold conjPow at h
  split_ifs at h
  · exact h
  · intro hz; apply h; simp [hz]

lemma cycVertex_zero {k M : ℕ} (x : ZMod M) (h : Fin k → ZMod M) :
    cycVertex x h (fun _ => false) = x := by simp [cycVertex]

lemma cycVertex_single {k M : ℕ} (x : ZMod M) (h : Fin k → ZMod M) (i : Fin k) :
    cycVertex x h (fun j => decide (j = i)) = x + h i := by simp [cycVertex]

/-- **Lifting identity** (second half of the proof of Lemma `lem:transfer`): for
`M ≥ (k+1)N`, `M^{k+1} ‖G‖_{U^k(ℤ/Mℤ)}^{2^k} = Λ_k(f 1_{[0,N)})`, where `G = f 1_{[0,N)}` read on
`ℤ/Mℤ`. -/
theorem cycLambda_readOn (k N M : ℕ) [NeZero M] (hM : (k + 1) * N ≤ M) (f : ℤ → ℂ) :
    cycLambda k M (readOn M N f) = Lambda k N (ind N f) := by
  set G := readOn M N f
  let φ : ℤ × (Fin k → ℤ) → ZMod M × (Fin k → ZMod M) :=
    fun p => ((p.1 : ZMod M), fun i => (p.2 i : ZMod M))
  have hMz : ((k : ℤ) + 1) * N ≤ M := by exact_mod_cast hM
  have hterm : ∀ p ∈ box k N, cubeTerm (ind N f) p.1 p.2 = cycTerm G (φ p).1 (φ p).2 := by
    intro p hp
    unfold cubeTerm cycTerm
    apply prod_congr rfl; intro ω _
    simp only [φ, G]
    rw [cycVertex_cast, readOn_cast]
    · have := (vertex_bounds p.1 p.2 hp ω).1
      rcases Nat.eq_zero_or_pos N with h0 | h0
      · subst h0; simp [box] at hp
      · have : (1 : ℤ) ≤ N := by exact_mod_cast h0
        nlinarith
    · have := (vertex_bounds p.1 p.2 hp ω).2
      rcases Nat.eq_zero_or_pos N with h0 | h0
      · subst h0; simp [box] at hp
      · have : (1 : ℤ) ≤ N := by exact_mod_cast h0
        nlinarith
  have hinj : Set.InjOn φ (box k N) := by
    intro p hp q hq hpq
    simp only [box, coe_product, Set.mem_prod, coe_Ico, Set.mem_Ico, Fintype.coe_piFinset,
      Set.mem_pi, Set.mem_univ, coe_Ioo, Set.mem_Ioo, forall_const] at hp hq
    simp only [φ, Prod.mk.injEq] at hpq
    have key : ∀ a b : ℤ, (a : ZMod M) = b → |b - a| < M → a = b := by
      intro a b hab hlt
      rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at hab
      have := Int.eq_zero_of_abs_lt_dvd hab hlt
      omega
    have hNM : (N : ℤ) ≤ M := by nlinarith
    apply Prod.ext
    · apply key _ _ hpq.1
      rw [abs_lt]; constructor <;> omega
    · funext i
      apply key _ _ (congrFun hpq.2 i)
      have := hp.2 i; have := hq.2 i
      have hk : (1 : ℤ) ≤ k := by exact_mod_cast i.pos
      have hN2 : 2 * (N : ℤ) ≤ M + 1 := by nlinarith
      rw [abs_lt]; constructor <;> omega
  unfold Lambda cycLambda
  rw [sum_congr rfl hterm, ← sum_image (f := fun q => cycTerm G q.1 q.2) hinj]
  symm
  apply sum_subset (subset_univ _)
  intro q _ hq
  by_contra hne
  apply hq
  unfold cycTerm at hne
  rw [← ne_eq, prod_ne_zero_iff] at hne
  have hval : ∀ y : ZMod M, G y ≠ 0 → (y.val : ℤ) < N := by
    intro y hy
    by_contra hlt
    apply hy
    simp only [G, readOn]
    exact ind_eq_zero (by omega)
  have h0 := hval _ (conjPow_ne_zero (hne (fun _ => false) (mem_univ _)))
  rw [cycVertex_zero] at h0
  have hi : ∀ i, ((q.1 + q.2 i).val : ℤ) < N := by
    intro i
    have := hval _ (conjPow_ne_zero (hne (fun j => decide (j = i)) (mem_univ _)))
    rwa [cycVertex_single] at this
  rw [mem_image]
  refine ⟨((q.1.val : ℤ), fun i => ((q.1 + q.2 i).val : ℤ) - q.1.val), ?_, ?_⟩
  · simp only [box, mem_product, mem_Ico, Fintype.mem_piFinset, mem_Ioo]
    refine ⟨⟨by positivity, h0⟩, fun i => ?_⟩
    have := hi i
    constructor <;> omega
  · simp only [φ]
    apply Prod.ext
    · simp
    · funext i; simp

/-! ### Nonnegativity of `Λ_k` for `k ≥ 1` -/

lemma card_filter_cons {k : ℕ} (b : Bool) (ω : Fin k → Bool) :
    (univ.filter fun i => (Fin.cons b ω : Fin (k + 1) → Bool) i = true).card =
      (if b then 1 else 0) + (univ.filter fun i => ω i = true).card := by
  rw [card_filter, card_filter, Fin.sum_univ_succ]
  simp [Fin.cons_zero, Fin.cons_succ]

lemma conjPow_cons_false {k : ℕ} (ω : Fin k → Bool) (z : ℂ) :
    conjPow (Fin.cons false ω : Fin (k + 1) → Bool) z = conjPow ω z := by
  unfold conjPow; rw [card_filter_cons]; simp

lemma conjPow_cons_true {k : ℕ} (ω : Fin k → Bool) (z : ℂ) :
    conjPow (Fin.cons true ω : Fin (k + 1) → Bool) z = (starRingEnd ℂ) (conjPow ω z) := by
  unfold conjPow; rw [card_filter_cons]
  simp only [ite_true]
  rw [add_comm]
  simp only [Nat.even_add_one]
  split_ifs <;> simp

lemma cycVertex_cons {k M : ℕ} (x : ZMod M) (h : Fin (k + 1) → ZMod M) (b : Bool)
    (ω : Fin k → Bool) :
    cycVertex x h (Fin.cons b ω) = cycVertex (x + if b then h 0 else 0) (Fin.tail h) ω := by
  simp only [cycVertex, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.tail]
  ring

/-- Half of the cube product: `∏_{ω' ∈ {0,1}^k} C^{|ω'|} φ(y + ω'·h')`. -/
noncomputable def halfProd {k M : ℕ} (φ : ZMod M → ℂ) (y : ZMod M) (h : Fin k → ZMod M) : ℂ :=
  ∏ ω : Fin k → Bool, conjPow ω (φ (cycVertex y h ω))

lemma cycTerm_succ {k M : ℕ} (φ : ZMod M → ℂ) (x : ZMod M) (h : Fin (k + 1) → ZMod M) :
    cycTerm φ x h =
      (starRingEnd ℂ) (halfProd φ (x + h 0) (Fin.tail h)) * halfProd φ x (Fin.tail h) := by
  unfold cycTerm halfProd
  rw [← (Fin.consEquiv fun _ => Bool).prod_comp]
  simp only [Fintype.prod_prod_type, Fintype.prod_bool]
  have hc : ∀ (b : Bool) (ω : Fin k → Bool),
      (Fin.consEquiv fun _ => Bool) (b, ω) = (Fin.cons b ω : Fin (k + 1) → Bool) := fun _ _ => rfl
  simp only [hc, conjPow_cons_true, conjPow_cons_false, cycVertex_cons, ite_true, add_zero,
    map_prod, Bool.false_eq_true, ite_false]

/-- `Λ_{k+1}` on `ℤ/Mℤ` is a sum of squares: `Σ_{h'} |Σ_x ∏_{ω'} C^{|ω'|} φ(x + ω'·h')|²`. -/
lemma cycLambda_succ_eq (k M : ℕ) [NeZero M] (φ : ZMod M → ℂ) :
    cycLambda (k + 1) M φ =
      ∑ h : Fin k → ZMod M, (((‖∑ x, halfProd φ x h‖ ^ 2 : ℝ)) : ℂ) := by
  unfold cycLambda
  rw [Fintype.sum_prod_type]
  simp_rw [cycTerm_succ]
  have hsplit : ∀ x : ZMod M,
      ∑ h : Fin (k + 1) → ZMod M,
        (starRingEnd ℂ) (halfProd φ (x + h 0) (Fin.tail h)) * halfProd φ x (Fin.tail h) =
      ∑ h' : Fin k → ZMod M, ∑ h0 : ZMod M,
        (starRingEnd ℂ) (halfProd φ (x + h0) h') * halfProd φ x h' := by
    intro x
    rw [← (Fin.consEquiv fun _ => ZMod M).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    rfl
  simp_rw [hsplit]
  rw [Finset.sum_comm]
  apply sum_congr rfl; intro h' _
  push_cast
  rw [← Complex.mul_conj', map_sum, sum_mul]
  apply sum_congr rfl; intro x _
  rw [mul_sum]
  apply Fintype.sum_equiv (Equiv.addLeft x)
  intro h0
  simp only [Equiv.coe_addLeft]
  ring

lemma cycLambda_succ_re_nonneg (k M : ℕ) [NeZero M] (φ : ZMod M → ℂ) :
    0 ≤ (cycLambda (k + 1) M φ).re ∧ (cycLambda (k + 1) M φ).im = 0 := by
  rw [cycLambda_succ_eq, Complex.re_sum, Complex.im_sum]
  constructor
  · apply sum_nonneg; intro h _; rw [Complex.ofReal_re]; positivity
  · apply sum_eq_zero; intro h _; rw [Complex.ofReal_im]

/-- For `k ≥ 1`, `Λ_k(f 1_{[0,N)})` is real and `≥ 0`, so `‖f‖_{U^k[N]}^{2^k} ≥ 0`. -/
lemma Lambda_succ_re_nonneg (k N : ℕ) (f : ℤ → ℂ) :
    0 ≤ (Lambda (k + 1) N (ind N f)).re ∧ (Lambda (k + 1) N (ind N f)).im = 0 := by
  rcases Nat.eq_zero_or_pos N with h0 | h0
  · subst h0
    simp [Lambda, box]
  · have : NeZero ((k + 2) * N) := ⟨by positivity⟩
    rw [← cycLambda_readOn (k + 1) N ((k + 2) * N) (le_refl _)]
    exact cycLambda_succ_re_nonneg k _ _

lemma gowersIntPow_nonneg (k N : ℕ) (hk : 1 ≤ k) (f : ℤ → ℂ) : 0 ≤ gowersIntPow k N f := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  unfold gowersIntPow
  exact div_nonneg (Lambda_succ_re_nonneg j N f).1 (by positivity)

lemma gowersCycPow_nonneg (k M : ℕ) [NeZero M] (hk : 1 ≤ k) (φ : ZMod M → ℂ) :
    0 ≤ gowersCycPow k M φ := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  unfold gowersCycPow
  exact div_nonneg (cycLambda_succ_re_nonneg j M φ).1 (by positivity)

/-! ### Lemma transfer -/

/-- The paper's inequality \eqref{eq:transfer} (first display of Lemma `lem:transfer`):
`‖f_per‖_{U^k(ℤ/Nℤ)}^{2^k} ≤ (k+2)^{k+1}(k+1)^{2^k-1}(1 + log Ñ)^k ‖G‖_{U^k(ℤ/Ñℤ)}^{2^k}` with
`Ñ = (k+2)N`, `f_per = f|_{[0,N)}` periodised and `G = f 1_{[0,N)}` read on `ℤ/Ñℤ`.
NOT proved here: its proof (decomposition `f_per(z mod N) = Σ_q G(z - qN)`, Fourier expansion of
`1_{[0,N)}` with `Σ|c(ξ)| ≤ 1 + log Ñ`, Gowers–Cauchy–Schwarz and invariance of `U^k` under
translations and characters) is not formalized; it is taken as a hypothesis. -/
def TransferIneq (k N : ℕ) [NeZero N] [NeZero ((k + 2) * N)] (f : ℤ → ℂ) : Prop :=
  gowersCycPow k N (readOn N N f) ≤
    ((k : ℝ) + 2) ^ (k + 1) * ((k : ℝ) + 1) ^ (2 ^ k - 1) *
      (1 + Real.log (((k + 2) * N : ℕ) : ℝ)) ^ k *
      gowersCycPow k ((k + 2) * N) (readOn ((k + 2) * N) N f)

/-- `‖G‖_{U^k(ℤ/Ñℤ)}^{2^k} ≤ 2^k (k+2)^{-(k+1)} ‖f‖_{U^k[N]}^{2^k}` (from the lifting identity
and `#Π_k(N) ≤ N(2N-1)^k < 2^k N^{k+1}`). -/
lemma gowersCycPow_G_le (k N : ℕ) (hk : 1 ≤ k) (hN : 1 ≤ N) [NeZero ((k + 2) * N)]
    (f : ℤ → ℂ) :
    gowersCycPow k ((k + 2) * N) (readOn ((k + 2) * N) N f) ≤
      (2 : ℝ) ^ k / ((k : ℝ) + 2) ^ (k + 1) * gowersIntPow k N f := by
  have hpow0 := gowersIntPow_nonneg k N hk f
  set P : ℝ := ((PiSet k N).card : ℝ)
  have hP1 : (1 : ℝ) ≤ P := by
    have := card_pos.mpr ⟨_, zero_mem_PiSet k N hN⟩
    simp only [P]; exact_mod_cast this
  have hPle : P ≤ (N : ℝ) * (2 * N) ^ k := by
    have h1 := card_PiSet_le k N
    have h2 : N * (2 * N - 1) ^ k ≤ N * (2 * N) ^ k := by
      apply Nat.mul_le_mul_left; apply Nat.pow_le_pow_left; omega
    simp only [P]; exact_mod_cast h1.trans h2
  have hlift := cycLambda_readOn k N ((k + 2) * N) (by nlinarith) f
  have hΛ : (Lambda k N (ind N f)).re = P * gowersIntPow k N f := by
    have hP0 : P ≠ 0 := by linarith
    show _ = P * ((Lambda k N (ind N f)).re / P)
    field_simp
  unfold gowersCycPow
  rw [hlift, hΛ]
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  push_cast
  rw [div_le_iff₀ (by positivity)]
  calc P * gowersIntPow k N f ≤ (N : ℝ) * (2 * N) ^ k * gowersIntPow k N f := by gcongr
    _ = 2 ^ k / ((k : ℝ) + 2) ^ (k + 1) * gowersIntPow k N f * (((k : ℝ) + 2) * N) ^ (k + 1) := by
        rw [mul_pow, mul_pow]
        field_simp; ring

/-- **Lemma transfer, second display ("consequently").**
Paper: D12 §2, Lemma `lem:transfer` (label lem:transfer): for `k ≥ 2`, `N ≥ 2`,
`‖f_per‖_{U^k(ℤ/Nℤ)} ≤ (2^k (k+1)^{2^k-1})^{1/2^k} (1 + log((k+2)N))^{k/2^k} ‖f‖_{U^k[N]}`.
Proved from the first display `TransferIneq` (taken as a hypothesis, see its docstring), the lifting
identity `cycLambda_readOn` and `#Π_k(N) < 2^k N^{k+1}`, all of which are proved here. We give
the `2^k`-th power form and the root form. -/
theorem lemma_transfer_consequence (k N : ℕ) (hk : 2 ≤ k) (hN : 2 ≤ N) [NeZero N]
    [NeZero ((k + 2) * N)] (f : ℤ → ℂ) (hT : TransferIneq k N f) :
    gowersCycPow k N (readOn N N f) ≤
        (2 : ℝ) ^ k * ((k : ℝ) + 1) ^ (2 ^ k - 1) *
          (1 + Real.log (((k + 2) * N : ℕ) : ℝ)) ^ k * gowersIntPow k N f ∧
    gowersCyc k N (readOn N N f) ≤
        ((2 : ℝ) ^ k * ((k : ℝ) + 1) ^ (2 ^ k - 1)) ^ ((1 : ℝ) / 2 ^ k) *
          (1 + Real.log (((k + 2) * N : ℕ) : ℝ)) ^ ((k : ℝ) / 2 ^ k) * gowersInt k N f := by
  set L := 1 + Real.log (((k + 2) * N : ℕ) : ℝ)
  have hL : 1 ≤ L := by
    have : (1 : ℝ) ≤ (((k + 2) * N : ℕ) : ℝ) := by
      have : 1 ≤ (k + 2) * N := by nlinarith
      exact_mod_cast this
    have := Real.log_nonneg this
    linarith
  have hpow0 := gowersIntPow_nonneg k N (by omega) f
  have hG := gowersCycPow_G_le k N (by omega) (by omega) f
  have hpow_form : gowersCycPow k N (readOn N N f) ≤
      (2 : ℝ) ^ k * ((k : ℝ) + 1) ^ (2 ^ k - 1) * L ^ k * gowersIntPow k N f := by
    refine hT.trans ?_
    have hc : 0 ≤ ((k : ℝ) + 2) ^ (k + 1) * ((k : ℝ) + 1) ^ (2 ^ k - 1) * L ^ k := by positivity
    calc ((k : ℝ) + 2) ^ (k + 1) * ((k : ℝ) + 1) ^ (2 ^ k - 1) * L ^ k *
          gowersCycPow k ((k + 2) * N) (readOn ((k + 2) * N) N f)
        ≤ ((k : ℝ) + 2) ^ (k + 1) * ((k : ℝ) + 1) ^ (2 ^ k - 1) * L ^ k *
          ((2 : ℝ) ^ k / ((k : ℝ) + 2) ^ (k + 1) * gowersIntPow k N f) :=
          mul_le_mul_of_nonneg_left hG hc
      _ = _ := by field_simp
  refine ⟨hpow_form, ?_⟩
  have hcyc0 := gowersCycPow_nonneg k N (by omega) (readOn N N f)
  unfold gowersCyc gowersInt
  have hr : (0 : ℝ) ≤ 1 / 2 ^ k := by positivity
  calc gowersCycPow k N (readOn N N f) ^ ((1 : ℝ) / 2 ^ k)
      ≤ ((2 : ℝ) ^ k * ((k : ℝ) + 1) ^ (2 ^ k - 1) * L ^ k * gowersIntPow k N f) ^
          ((1 : ℝ) / 2 ^ k) := Real.rpow_le_rpow hcyc0 hpow_form hr
    _ = _ := by
        rw [Real.mul_rpow (by positivity) hpow0, Real.mul_rpow (by positivity) (by positivity)]
        congr 2
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
        congr 1
        ring

/-! ### Corollary cyclic -/

/-- **Corollary cyclic.**
Paper: D12 §2, Corollary `cor:cyclic` (label cor:cyclic): if `f` is Gowers uniform with power
saving (here, for the given `k ≥ 2`: `‖f‖_{U^k[N]} ≤ C₀ N^{-κ}` for all `N ≥ 1`, `κ > 0`), then
for every `κ' < 2^k κ` there is `C` with `‖f_{per,M}‖_{U^k(ℤ/g^Mℤ)}^{2^k} ≤ C g^{-κ' M}` for all
`M ≥ 1`, where `f_{per,M}` is the periodisation of `f|_{[0,g^M)}` to `ℤ/g^Mℤ`.
The paper states it for `f = e(αΦ_r)`; the proof uses only the uniformity hypothesis, so we state it
for arbitrary `f : ℤ → ℂ`. Conditional on the first display of Lemma transfer (`TransferIneq`) for
`N = g^M`, which is taken as a hypothesis. -/
theorem cor_cyclic (g k : ℕ) (hg : 2 ≤ g) (hk : 2 ≤ k) (f : ℤ → ℂ) (κ C₀ : ℝ)
    (hU : ∀ N : ℕ, 1 ≤ N → gowersInt k N f ≤ C₀ * (N : ℝ) ^ (-κ))
    (hT : ∀ M : ℕ, 1 ≤ M → ∀ [NeZero (g ^ M)] [NeZero ((k + 2) * g ^ M)],
      TransferIneq k (g ^ M) f)
    (κ' : ℝ) (hκ' : κ' < 2 ^ k * κ) :
    ∃ C : ℝ, ∀ M : ℕ, 1 ≤ M → ∀ [NeZero (g ^ M)],
      gowersCycPow k (g ^ M) (readOn (g ^ M) (g ^ M) f) ≤ C * (g : ℝ) ^ (-(κ' * M)) := by
  set A : ℝ := (2 : ℝ) ^ k * ((k : ℝ) + 1) ^ (2 ^ k - 1) with hA
  set ε : ℝ := 2 ^ k * κ - κ' with hε
  have hε0 : 0 < ε := by simp only [ε]; linarith
  have hg1 : (1 : ℝ) < g := by exact_mod_cast hg
  have hg0 : (0 : ℝ) < g := by linarith
  set lg := Real.log g with hlg
  have hlg0 : 0 < lg := Real.log_pos hg1
  set c := ε * lg with hc
  have hc0 : 0 < c := mul_pos hε0 hlg0
  have hk2 : (0 : ℝ) ≤ Real.log ((k : ℝ) + 2) := Real.log_nonneg (by linarith)
  set a := 1 + Real.log ((k : ℝ) + 2) + lg with ha
  have ha0 : 0 ≤ a := by simp only [a]; linarith
  have hA0 : 0 ≤ A := by positivity
  have hC0 : 0 ≤ C₀ := by
    have h1 := hU 1 le_rfl
    have h0 : 0 ≤ gowersInt k 1 f :=
      Real.rpow_nonneg (gowersIntPow_nonneg k 1 (by omega) f) _
    simp at h1
    linarith
  refine ⟨A * C₀ ^ (2 ^ k) * a ^ k * (k.factorial / c ^ k), ?_⟩
  intro M hM _
  have hN2 : 2 ≤ g ^ M := le_trans hg (le_self_pow (by omega) (by omega))
  have : NeZero ((k + 2) * g ^ M) := ⟨by positivity⟩
  obtain ⟨h1, -⟩ := lemma_transfer_consequence k (g ^ M) hk hN2 f (hT M hM)
  set L := 1 + Real.log (((k + 2) * g ^ M : ℕ) : ℝ) with hL
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hLeq : L = 1 + Real.log ((k : ℝ) + 2) + M * lg := by
    simp only [L]
    push_cast
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
    ring
  have hL0 : 0 ≤ L := by rw [hLeq]; positivity
  have hLa : L ≤ a * M := by rw [hLeq]; simp only [a]; nlinarith
  have hpow0 := gowersIntPow_nonneg k (g ^ M) (by omega) f
  have hpow : gowersIntPow k (g ^ M) f ≤ C₀ ^ (2 ^ k) * (g : ℝ) ^ (-(2 ^ k * κ * M)) := by
    have hI0 : 0 ≤ gowersInt k (g ^ M) f := Real.rpow_nonneg hpow0 _
    have hIle := hU (g ^ M) (by omega)
    have hpI : gowersIntPow k (g ^ M) f = gowersInt k (g ^ M) f ^ (2 ^ k) := by
      unfold gowersInt
      rw [← Real.rpow_natCast, ← Real.rpow_mul hpow0]
      push_cast
      rw [div_mul_cancel₀ _ (by positivity), Real.rpow_one]
    rw [hpI]
    calc gowersInt k (g ^ M) f ^ (2 ^ k) ≤ (C₀ * (((g ^ M : ℕ) : ℝ)) ^ (-κ)) ^ (2 ^ k) :=
          pow_le_pow_left₀ hI0 hIle _
      _ = C₀ ^ (2 ^ k) * (g : ℝ) ^ (-(2 ^ k * κ * M)) := by
          rw [mul_pow]
          congr 1
          push_cast
          rw [← Real.rpow_natCast (((g : ℝ) ^ M) ^ (-κ)), ← Real.rpow_mul (by positivity),
            ← Real.rpow_natCast (g : ℝ) M, ← Real.rpow_mul (by positivity)]
          congr 1
          push_cast
          ring
  have hexp : (M : ℝ) ^ k * (g : ℝ) ^ (-(ε * M)) ≤ k.factorial / c ^ k := by
    rw [Real.rpow_def_of_pos hg0]
    have hf := Real.pow_div_factorial_le_exp (x := c * M) (by positivity) k
    rw [div_le_iff₀ (by positivity)] at hf
    rw [le_div_iff₀ (pow_pos hc0 k)]
    calc (M : ℝ) ^ k * Real.exp (Real.log g * -(ε * M)) * c ^ k
        = (c * M) ^ k * Real.exp (-(c * M)) := by
          rw [mul_pow]; simp only [c, lg]; ring_nf
      _ ≤ (Real.exp (c * M) * k.factorial) * Real.exp (-(c * M)) := by gcongr
      _ = k.factorial := by
          rw [mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]; simp
  have hsplit : (g : ℝ) ^ (-(2 ^ k * κ * M)) = (g : ℝ) ^ (-(ε * M)) * (g : ℝ) ^ (-(κ' * M)) := by
    rw [← Real.rpow_add hg0]; congr 1; simp only [ε]; ring
  have hgk : 0 ≤ (g : ℝ) ^ (-(κ' * M)) := by positivity
  calc gowersCycPow k (g ^ M) (readOn (g ^ M) (g ^ M) f)
      ≤ A * L ^ k * gowersIntPow k (g ^ M) f := h1
    _ ≤ A * (a * M) ^ k * (C₀ ^ (2 ^ k) * (g : ℝ) ^ (-(2 ^ k * κ * M))) := by
        apply mul_le_mul _ hpow hpow0 (by positivity)
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL0 hLa k) hA0
    _ = A * C₀ ^ (2 ^ k) * a ^ k * ((M : ℝ) ^ k * (g : ℝ) ^ (-(ε * M))) *
          (g : ℝ) ^ (-(κ' * M)) := by
        rw [hsplit, mul_pow]; ring
    _ ≤ A * C₀ ^ (2 ^ k) * a ^ k * (k.factorial / c ^ k) * (g : ℝ) ^ (-(κ' * M)) := by
        gcongr

/-- First step of the proof of Lemma transfer: for `0 ≤ z < (k+1)N`,
`f_per(z mod N) = Σ_{q=0}^{k} G(z - qN)` in `ℤ/Ñℤ`, `Ñ = (k+2)N`. -/
lemma per_decomp (k N : ℕ) [NeZero N] [NeZero ((k + 2) * N)] (f : ℤ → ℂ) (z : ℤ) (hz0 : 0 ≤ z)
    (hz : z < ((k : ℤ) + 1) * N) :
    readOn N N f (z : ZMod N) =
      ∑ q ∈ range (k + 1), readOn ((k + 2) * N) N f ((z - q * N : ℤ) : ZMod ((k + 2) * N)) := by
  have hN : (0 : ℤ) < N := by have := NeZero.pos N; exact_mod_cast this
  set d := z / N with hd
  set r := z % N with hr
  have hzdr : z = N * d + r := by rw [hr, Int.emod_def]; ring
  have hr0 : 0 ≤ r := Int.emod_nonneg z (by omega)
  have hrN : r < N := Int.emod_lt_of_pos z hN
  have hd0 : 0 ≤ d := by
    by_contra hneg; have hneg := lt_of_not_ge hneg; nlinarith
  have hdk : d ≤ k := by
    by_contra hbig; have hbig := lt_of_not_ge hbig
    have : (k : ℤ) + 1 ≤ d := by omega
    nlinarith
  have hterm : ∀ q ∈ range (k + 1), readOn ((k + 2) * N) N f ((z - q * N : ℤ) : ZMod ((k + 2) * N))
      = ind N f (z - q * N) := by
    intro q hq
    rw [mem_range] at hq
    have hqk : (q : ℤ) ≤ k := by omega
    apply readOn_cast
    · push_cast; nlinarith
    · push_cast; nlinarith
  rw [sum_congr rfl hterm, sum_eq_single d.toNat]
  · rw [readOn_self, ZMod.val_intCast, Int.toNat_of_nonneg hd0]
    have hc : 0 ≤ z - d * N ∧ z - d * N < N := by constructor <;> nlinarith
    simp only [ind, hc, and_self, ite_true]
    congr 1; rw [← hr]; linarith
  · intro q _ hq
    apply ind_eq_zero
    intro hc
    rcases lt_or_gt_of_ne hq with hlt | hgt
    · have : (q : ℤ) + 1 ≤ d := by omega
      nlinarith
    · have : d + 1 ≤ (q : ℤ) := by omega
      nlinarith
  · intro hnot
    exfalso; apply hnot
    rw [mem_range]; omega

end D12Gowers
end DigitSums

#print axioms DigitSums.D12Gowers.lemma_U2
#print axioms DigitSums.D12Gowers.cycLambda_readOn
#print axioms DigitSums.D12Gowers.Lambda_succ_re_nonneg
#print axioms DigitSums.D12Gowers.lemma_transfer_consequence
#print axioms DigitSums.D12Gowers.cor_cyclic
#print axioms DigitSums.D12Gowers.per_decomp
