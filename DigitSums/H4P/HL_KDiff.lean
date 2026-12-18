import Mathlib

/-!
# HL_KDiff — blueprint node L4.2a (exact `k`-th difference of `P_k`)

Paper: `notes/duet/inputs-h4-paper/H4-reframed-v3-r10362.tex` (v3), Step 2 of the proof of
`lem:w-uniform-peluse`, lines 418–421, with `P_j` from `eq:P-def` (line 288–290):

  `P_j(m) = ((W m + r)^j - r^j) / W ∈ ℤ[m]`,

  "every `(k-1)`-th finite difference `Δ_{h_1}⋯Δ_{h_{k-1}} P_k(m)` is linear in `m` with slope
  `k! W^{k-1} h_1⋯h_{k-1}` … and the `k`-th finite difference is identically
  `Δ_{h_1}⋯Δ_{h_k} P_k(m) = k! W^{k-1} h_1⋯h_k`, with zero lower-order terms and zero dependence
  on `r`."

Lean form, over any commutative ring `R` (in particular `ℤ`). `Δ_h f(m) = f(m+h) - f(m)` is
Mathlib's `fwdDiff h f`; `dL [h_1,…,h_n] f = Δ_{h_1}⋯Δ_{h_n} f` (the order is immaterial,
`fwdDiff_comm`). `Pk W r k` is the polynomial `∑_{1≤j≤k} C(k,j) W^{j-1} r^{k-j} m^j`, and
`W_mul_Pk` shows `W · P_k(m) = (W m + r)^k - r^k`, so for `W ≠ 0` in `ℤ` it is exactly the
quotient of `eq:P-def`.

PROVED (complete proofs, no axioms beyond the standard three):
* `dL_pow` : `Δ_{h_1}⋯Δ_{h_n} m^j = 0` for `j < n`, and `= n! h_1⋯h_n` for `j = n`.
* `dL_poly` : for `f(m) = ∑_{j≤n} c_j m^j`, `Δ_{h_1}⋯Δ_{h_n} f ≡ c_n n! h_1⋯h_n`.
* `W_mul_Pk` : `W · P_k(m) = (W m + r)^k - r^k`.
* `kdiff_Pk` : `Δ_{h_1}⋯Δ_{h_k} P_k(m) = k! W^{k-1} h_1⋯h_k` for `k ≥ 1` (line 420).
* `kminus1_diff_Pk_affine` : for `k ≥ 1` and `k-1` steps,
  `Δ_{h_1}⋯Δ_{h_{k-1}} P_k(m) = Δ_{h_1}⋯Δ_{h_{k-1}} P_k(0) + k! W^{k-1} h_1⋯h_{k-1} · m`
  (line 418: linear in `m` with that slope).
-/

open Finset Nat

namespace H4P.HL

variable {R : Type*} [CommRing R]

/-- `dL [h_1, …, h_n] f = Δ_{h_1} ⋯ Δ_{h_n} f` (`Δ_{h_1}` applied first). -/
def dL : List R → (R → R) → (R → R)
  | [], f => f
  | h :: L, f => dL L (fwdDiff h f)

theorem dL_nil (f : R → R) : dL [] f = f := rfl

theorem dL_cons (h : R) (L : List R) (f : R → R) : dL (h :: L) f = dL L (fwdDiff h f) := rfl

theorem dL_sum {ι : Type*} (L : List R) (s : Finset ι) (f : ι → R → R) :
    dL L (∑ i ∈ s, f i) = ∑ i ∈ s, dL L (f i) := by
  induction L generalizing f with
  | nil => rfl
  | cons h L ih => simp only [dL_cons, fwdDiff_finsetSum, ih]

theorem dL_smul (L : List R) (c : R) (f : R → R) : dL L (c • f) = c • dL L f := by
  induction L generalizing f with
  | nil => rfl
  | cons h L ih => simp only [dL_cons, fwdDiff_const_smul, ih]

theorem fwdDiff_comm (h h' : R) (f : R → R) :
    fwdDiff h (fwdDiff h' f) = fwdDiff h' (fwdDiff h f) := by
  ext m
  simp only [fwdDiff]
  rw [add_right_comm m h h']
  ring

theorem dL_fwdDiff (L : List R) (h : R) (f : R → R) :
    dL L (fwdDiff h f) = fwdDiff h (dL L f) := by
  induction L generalizing f with
  | nil => rfl
  | cons h' L ih => rw [dL_cons, dL_cons, fwdDiff_comm, ih]

/-- One difference of a power: `Δ_h m^j = ∑_{i<j} C(j,i) h^{j-i} m^i`. -/
theorem fwdDiff_pow (h : R) (j : ℕ) :
    fwdDiff h (fun m : R => m ^ j) =
      ∑ i ∈ range j, ((j.choose i : R) * h ^ (j - i)) • fun m : R => m ^ i := by
  ext m
  simp only [fwdDiff, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, add_pow, sum_range_succ,
    Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, mul_one]
  rw [add_sub_cancel_right]
  exact sum_congr rfl fun i _ => by ring

theorem dL_pow (L : List R) :
    (∀ j < L.length, dL L (fun m : R => m ^ j) = 0) ∧
      dL L (fun m : R => m ^ L.length) = fun _ => (L.length ! : R) * L.prod := by
  induction L with
  | nil =>
    refine ⟨fun j hj => absurd hj (Nat.not_lt_zero _), ?_⟩
    funext m; simp [dL_nil]
  | cons h L ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have expand : ∀ j, dL (h :: L) (fun m : R => m ^ j) =
        ∑ i ∈ range j, ((j.choose i : R) * h ^ (j - i)) • dL L (fun m : R => m ^ i) := by
      intro j
      rw [dL_cons, fwdDiff_pow, dL_sum]
      exact sum_congr rfl fun i _ => dL_smul _ _ _
    refine ⟨fun j hj => ?_, ?_⟩
    · rw [expand]
      refine sum_eq_zero fun i hi => ?_
      rw [List.length_cons] at hj
      rw [ih1 i (by have := mem_range.mp hi; omega), smul_zero]
    · rw [expand, List.length_cons, sum_range_succ, sum_eq_zero, zero_add, ih2]
      · funext m
        simp only [Pi.smul_apply, smul_eq_mul, List.prod_cons, Nat.factorial_succ,
          Nat.choose_succ_self_right, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
          Nat.add_sub_cancel_left, pow_one]
        ring
      · intro i hi
        rw [ih1 i (mem_range.mp hi), smul_zero]

/-- The `n`-th difference (with `n` arbitrary steps) of a polynomial of degree `≤ n`. -/
theorem dL_poly (L : List R) (c : ℕ → R) :
    dL L (fun m => ∑ j ∈ range (L.length + 1), c j * m ^ j) =
      fun _ => c L.length * ((L.length ! : R) * L.prod) := by
  have hf : (fun m : R => ∑ j ∈ range (L.length + 1), c j * m ^ j) =
      ∑ j ∈ range (L.length + 1), c j • (fun m : R => m ^ j) := by
    funext m; simp [Finset.sum_apply, smul_eq_mul]
  rw [hf, dL_sum]
  simp_rw [dL_smul]
  rw [sum_range_succ, sum_eq_zero, zero_add, (dL_pow L).2]
  · funext m; simp [smul_eq_mul]
  · intro j hj
    rw [(dL_pow L).1 j (mem_range.mp hj), smul_zero]

/-- The coefficients of `P_k` (`eq:P-def`). -/
def PkCoeff (W r : R) (k j : ℕ) : R :=
  if j = 0 then 0 else (k.choose j : R) * W ^ (j - 1) * r ^ (k - j)

/-- `P_k(m) = ∑_{1≤j≤k} C(k,j) W^{j-1} r^{k-j} m^j` (`eq:P-def`, line 289). -/
def Pk (W r : R) (k : ℕ) (m : R) : R := ∑ j ∈ range (k + 1), PkCoeff W r k j * m ^ j

/-- `W · P_k(m) = (W m + r)^k - r^k`: `Pk` is the quotient in `eq:P-def`. -/
theorem W_mul_Pk (W r : R) (k : ℕ) (m : R) : W * Pk W r k m = (W * m + r) ^ k - r ^ k := by
  rw [Pk, add_pow, sum_range_succ', sum_range_succ']
  simp only [PkCoeff, ite_true, add_zero, pow_zero, one_mul, Nat.sub_zero,
    Nat.choose_zero_right, Nat.cast_one, mul_one, add_sub_cancel_right, Nat.add_sub_cancel,
    Nat.succ_ne_zero, ite_false, mul_sum]
  exact sum_congr rfl fun j _ => by ring

theorem PkCoeff_top (W r : R) (k : ℕ) (hk : 1 ≤ k) : PkCoeff W r k k = W ^ (k - 1) := by
  have : k ≠ 0 := by omega
  simp [PkCoeff, this]

/-- `Δ_{h_1}⋯Δ_{h_k} P_k(m) = k! W^{k-1} h_1⋯h_k` (v3 line 420), for every `m`, `r`. -/
theorem kdiff_Pk (W r : R) (k : ℕ) (hk : 1 ≤ k) (L : List R) (hL : L.length = k) (m : R) :
    dL L (Pk W r k) m = (k ! : R) * W ^ (k - 1) * L.prod := by
  subst hL
  have : Pk W r L.length = fun m => ∑ j ∈ range (L.length + 1), PkCoeff W r L.length j * m ^ j :=
    rfl
  rw [this, dL_poly, PkCoeff_top W r _ hk]
  ring

/-- Every `(k-1)`-th difference of `P_k` is affine in `m` with slope `k! W^{k-1} h_1⋯h_{k-1}`
(v3 line 418). -/
theorem kminus1_diff_Pk_affine (W r : R) (k : ℕ) (hk : 1 ≤ k) (L : List R)
    (hL : L.length = k - 1) (m : R) :
    dL L (Pk W r k) m = dL L (Pk W r k) 0 + (k ! : R) * W ^ (k - 1) * L.prod * m := by
  have hlen : (m :: L).length = k := by rw [List.length_cons]; omega
  have key := kdiff_Pk W r k hk (m :: L) hlen 0
  rw [dL_cons, dL_fwdDiff] at key
  simp only [fwdDiff, zero_add, List.prod_cons] at key
  rw [← sub_eq_iff_eq_add', key]
  ring

end H4P.HL

#print axioms H4P.HL.dL_pow
#print axioms H4P.HL.dL_poly
#print axioms H4P.HL.W_mul_Pk
#print axioms H4P.HL.kdiff_Pk
#print axioms H4P.HL.kminus1_diff_Pk_affine
