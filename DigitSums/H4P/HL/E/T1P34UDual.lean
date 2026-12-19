import DigitSums.H4P.HL.E.T1P34Clear
import DigitSums.H4P.HL.E.R9f_TZ

/-!
# T1P34 (`U`-type duals as generalized duals with shift invariance)

* `dual_eq_gDual` : the `U^{D_*}_{q[L]}` duals of [TZ18, Thm 2.6] (`R9f.dual`) are `gDual`s with
  `V(θ) = q(θ_{i,1} - θ_{i,2})`; `shiftInv_qL` gives their shift invariance.
* `gDual_U1` : a `U¹_{q[L]}` dual `E_{t ∈ [L]} s(x - qt)` written as a generalized dual on
  `{0,1}^m` (`s` at `ω = e_0`, `1` elsewhere), and `shiftInv_U1` : its shift invariance.
-/

open Finset

namespace H4P.HL.E.T1Dens

open H4P.HL.E.R9f.CFZBox

/-- The `qL` parametrization. -/
def VqL {m : ℕ} (q : ℤ) : (Fin m → ℤ × ℤ) → Fin m → ℤ := fun θ i => q * ((θ i).1 - (θ i).2)

/-- The box of `qL` parameters. -/
def ThL (m L : ℕ) : Finset (Fin m → ℤ × ℤ) :=
  Fintype.piFinset fun _ : Fin m => Icc (1 : ℤ) L ×ˢ Icc (1 : ℤ) L

theorem nI_eq (L : ℝ) (hL : 0 ≤ L) : R9f.nI L = Icc (1 : ℤ) (⌊L⌋₊ : ℕ) := by
  unfold R9f.nI; rw [Int.natCast_floor_eq_floor hL]

/-- The [TZ18, Thm 2.6] duals are generalized duals. -/
theorem dual_eq_gDual {N m : ℕ} (q : ℤ) (L : ℝ) (hL : 0 ≤ L) (g : ZMod N → ℝ) (x : ZMod N) :
    R9f.dual (m := m) (fun _ => q) (fun _ => R9f.nI L) g x =
      gDual (ThL m ⌊L⌋₊) (VqL q) (fun _ => g) x := by
  rw [nI_eq L hL]; rfl

/-- `e_0`. -/
def e0 (m : ℕ) : Fin m → Bool := fun i => decide (i.val = 0)

/-- The `U¹` parametrization: coordinate `0` is `-q t`, the others `q(t_{i,1} - t_{i,2})`. -/
def VU1 {m : ℕ} (q : ℤ) : (Fin m → ℤ × ℤ) → Fin m → ℤ := fun θ i =>
  if i.val = 0 then -(q * (θ i).1) else q * ((θ i).1 - (θ i).2)

/-- The `U¹` tuple: `s` at `e_0`, `1` elsewhere. -/
def fU1 {N m : ℕ} (s : ZMod N → ℝ) : (Fin m → Bool) → ZMod N → ℝ := fun ω =>
  if ω = e0 m then s else fun _ => 1

theorem abs_fU1_le {N m : ℕ} (s : ZMod N → ℝ) (hs : ∀ y, |s y| ≤ 1) (ω : Fin m → Bool)
    (y : ZMod N) : |fU1 s ω y| ≤ 1 := by
  unfold fU1; split_ifs
  · exact hs y
  · simp

theorem avg_pi_coord {m : ℕ} (i0 : Fin m) (I : Finset ℤ) (hI : I.Nonempty) (φ : ℤ → ℝ) :
    avg (Fintype.piFinset fun _ : Fin m => I ×ˢ I) (fun θ => φ (θ i0).1) = avg I φ := by
  classical
  have e : ∀ θ : Fin m → ℤ × ℤ, φ (θ i0).1 =
      ∏ j, (fun (j : Fin m) (pr : ℤ × ℤ) => if j = i0 then φ pr.1 else 1) j (θ j) := by
    intro θ
    rw [prod_eq_single i0 (fun j _ hj => by simp [hj]) (by simp)]
    simp
  simp_rw [e]
  rw [← prod_avg_eq' (fun _ : Fin m => I ×ˢ I) (fun j pr => if j = i0 then φ pr.1 else 1)]
  have h1 : ∀ j ∈ (univ : Finset (Fin m)), j ≠ i0 →
      avg (I ×ˢ I) (fun pr : ℤ × ℤ => if j = i0 then φ pr.1 else 1) = 1 := by
    intro j _ hj
    simp only [hj, if_false]
    exact avg_const (hI.product hI) 1
  rw [prod_eq_single i0 h1 (by simp)]
  simp only [if_true]
  rw [avg_product, avg_congr fun a _ => avg_const hI (φ a)]

theorem vtx_e0 {N m : ℕ} (x : ZMod N) (v : Fin m → ℤ) (i0 : Fin m) (hi0 : i0.val = 0) :
    vtx x v (e0 m) = x + ((v i0 : ℤ) : ZMod N) := by
  unfold vtx e0
  congr 2
  rw [sum_eq_single i0]
  · simp [hi0]
  · intro j _ hj
    have : j.val ≠ 0 := fun h => hj (Fin.ext (h.trans hi0.symm))
    simp [this]
  · simp

/-- **`U¹` duals as generalized duals.** -/
theorem gDual_U1 {N m L : ℕ} (hm : 1 ≤ m) (hL : 1 ≤ L) (q : ℤ) (s : ZMod N → ℝ) (x : ZMod N) :
    gDual (ThL m L) (VU1 q) (fU1 s) x =
      avg (Icc (1 : ℤ) L) (fun t => s (x - ((q * t : ℤ) : ZMod N))) := by
  set i0 : Fin m := ⟨0, hm⟩
  have hne : e0 m ≠ (fun _ => false) := by
    intro h; have := congrFun h i0; simp [e0, i0] at this
  unfold gDual
  have e : ∀ θ : Fin m → ℤ × ℤ,
      ∏ ω ∈ (univ : Finset (Fin m → Bool)).erase (fun _ => false), fU1 s ω (vtx x (VU1 q θ) ω) =
        s (x - ((q * (θ i0).1 : ℤ) : ZMod N)) := by
    intro θ
    rw [prod_eq_single (e0 m)]
    · simp only [fU1, if_true]
      rw [vtx_e0 x _ i0 rfl]
      simp [VU1, i0, sub_eq_add_neg]
    · intro ω _ hω; simp [fU1, hω]
    · intro h; exact absurd (mem_erase.2 ⟨hne, mem_univ _⟩) h
  simp_rw [e]
  exact avg_pi_coord i0 (Icc (1 : ℤ) L) (nonempty_Icc.2 (by exact_mod_cast hL))
    (fun t => s (x - ((q * t : ℤ) : ZMod N)))

/-- **Shift invariance of the `U¹` parametrization**, `δ = 2 m r T / L`. -/
theorem shiftInv_U1 {m L T : ℕ} (hL : 1 ≤ L) (q r : ℤ) (hr : 0 ≤ r) :
    ShiftInv (ThL m L) (VU1 q) (fun _ => q * r) (fun _ => Icc (1 : ℤ) T)
      (2 * m * r * T / L) := by
  intro p hp g hg
  set s : Fin m → ℤ := fun i =>
    if i.val = 0 then -(r * ((p i).1 - (p i).2)) else r * ((p i).1 - (p i).2)
  have hs : ∀ i, |((s i : ℤ) : ℝ)| ≤ r * T := by
    intro i
    have hpi := Fintype.mem_piFinset.1 hp i
    simp only [mem_product, mem_Icc] at hpi
    have h1 : |(p i).1 - (p i).2| ≤ (T : ℤ) := abs_le.2 ⟨by omega, by omega⟩
    have h2 : |s i| ≤ r * T := by
      have : |s i| = |r * ((p i).1 - (p i).2)| := by
        simp only [s]; split_ifs <;> simp [abs_neg]
      rw [this, abs_mul, abs_of_nonneg hr]; exact mul_le_mul_of_nonneg_left h1 hr
    rw [← Int.cast_abs]; exact_mod_cast h2
  have key := avg_shift_le hL (fun θ => g (VU1 q θ)) (fun θ => hg _) s
  have e : (fun θ : Fin m → ℤ × ℤ => g (fun i => VU1 q θ i + q * r * ((p i).1 - (p i).2))) =
      (fun θ => g (VU1 q (fun i => ((θ i).1 + s i, (θ i).2)))) := by
    funext θ; congr 1; funext i
    simp only [VU1, s]
    split_ifs <;> ring
  unfold ThL
  rw [e]
  refine key.trans ?_
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  calc ∑ i : Fin m, 2 * |((s i : ℤ) : ℝ)| / L
      ≤ ∑ _i : Fin m, 2 * ((r : ℝ) * T) / L := by
        refine sum_le_sum fun i _ => ?_
        exact div_le_div_of_nonneg_right (by linarith [hs i]) hLr.le
    _ = 2 * m * r * T / L := by simp; ring

end H4P.HL.E.T1Dens
