import Mathlib
import DigitSums.H4.Q13261.Q13261Cert
import DigitSums.H4.Q13261.FKKernel
import DigitSums.H4.Q13261.FKFejer
import DigitSums.H4.Q13261.FKSetup
import DigitSums.H4.Q13261.FKPartI

/-!
# Q13313 / FKPartIMain: Theorem (i):  `I_2(μ;H) ≤ 4 s_2(μ;H)`

For a finitely supported non-negative measure `μ = ∑ mᵢ δ_{xᵢ}` on the circle, points `xᵢ ∈ [0,1)`,
`H ≥ 1`, and `s_2 = ∑_{k<H} μ([k/H,(k+1)/H))²`:   `I_2(μ;H) ≤ 4 s_2`.
-/

namespace Q13313

open Finset Complex

variable {ι : Type*} [Fintype ι]

/-- index `⌊H x⌋` of the arc `[k/H,(k+1)/H)` containing `x ∈ [0,1)`. -/
noncomputable def arcIdx (H : ℕ) [NeZero H] (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i ∧ x i < 1) (i : ι) : Fin H :=
  ⟨⌊(H : ℝ) * x i⌋₊, by
    have hHpos : (0 : ℝ) < H := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne H)
    rw [Nat.floor_lt (by have := (hx i).1; positivity)]
    nlinarith [(hx i).2]⟩

lemma cd_sub_ge {H : ℕ} [NeZero H] {a b : Fin H} (h : b ≤ a) :
    cd (a - b) = min (a.val - b.val) (H - (a.val - b.val)) := by
  unfold cd; rw [Fin.coe_sub_iff_le.mpr h]

lemma cd_sub_lt {H : ℕ} [NeZero H] {a b : Fin H} (h : a < b) :
    cd (a - b) = min (b.val - a.val) (H - (b.val - a.val)) := by
  unfold cd
  rw [Fin.coe_sub_iff_lt.mpr h]
  have := a.2; have := b.2
  have e1 : H + a.val - b.val = H - (b.val - a.val) := by omega
  have e2 : H - (H - (b.val - a.val)) = b.val - a.val := by omega
  rw [e1, e2, min_comm]

lemma cd_sub_comm {H : ℕ} [NeZero H] (a b : Fin H) : cd (a - b) = cd (b - a) := by
  rcases lt_trichotomy a b with h | h | h
  · rw [cd_sub_lt h, cd_sub_ge h.le]
  · subst h; rfl
  · rw [cd_sub_ge h.le, cd_sub_lt h]

lemma arc_bounds {H : ℕ} [NeZero H] (u : ℝ) (hu : 0 ≤ u) :
    ((⌊(H : ℝ) * u⌋₊ : ℕ) : ℝ) / H ≤ u ∧ u < (((⌊(H : ℝ) * u⌋₊ : ℕ) : ℝ) + 1) / H := by
  have hHpos : (0 : ℝ) < H := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne H)
  have h1 := Nat.floor_le (a := (H : ℝ) * u) (by positivity)
  have h2 := Nat.lt_floor_add_one ((H : ℝ) * u)
  constructor
  · rw [div_le_iff₀ hHpos]; linarith
  · rw [lt_div_iff₀ hHpos]; linarith

/-- kernel comparison: `Phi_H(u - v) ≤ gk(cd(arc u - arc v))` for `u, v ∈ [0,1)`. -/
lemma Phi_le_gk {H : ℕ} [NeZero H] (u v : ℝ) (hu : 0 ≤ u ∧ u < 1) (hv : 0 ≤ v ∧ v < 1)
    (a b : Fin H) (ha : a.val = ⌊(H : ℝ) * u⌋₊) (hb : b.val = ⌊(H : ℝ) * v⌋₊) :
    Phi H (u - v) ≤ gk (cd (a - b)) := by
  have hH : 1 ≤ H := Nat.pos_of_ne_zero (NeZero.ne H)
  have hHpos : (0 : ℝ) < H := by exact_mod_cast hH
  have bu := arc_bounds (H := H) u hu.1
  have bv := arc_bounds (H := H) v hv.1
  rw [← ha] at bu; rw [← hb] at bv
  -- generic ordered statement
  have core : ∀ (a b : Fin H) (u v : ℝ), 0 ≤ u → u < 1 → 0 ≤ v → v < 1 → b ≤ a →
      ((a.val : ℕ) : ℝ) / H ≤ u → u < (((a.val : ℕ) : ℝ) + 1) / H →
      ((b.val : ℕ) : ℝ) / H ≤ v → v < (((b.val : ℕ) : ℝ) + 1) / H →
      Phi H (u - v) ≤ gk (cd (a - b)) := by
    intro a b u v hu0 hu1 hv0 hv1 hba hau1 hau2 hbv1 hbv2
    rw [cd_sub_ge hba]
    have hba' : b.val ≤ a.val := hba
    have hcast : (((a.val - b.val : ℕ)) : ℝ) = (a.val : ℝ) - b.val := by
      rw [Nat.cast_sub hba']
    apply Phi_core hH hba' a.2
    · rw [hcast]
      have : ((a.val : ℝ) - b.val - 1) / H < u - v := by
        rw [sub_div, sub_div]; rw [lt_sub_iff_add_lt]
        have : (a.val : ℝ) / H - b.val / H - 1 / H < u - v := by
          have h1 : (a.val : ℝ) / H - 1 / H < u - v + b.val / H := by
            have := hbv2
            rw [add_div] at this
            linarith [hau1, bu.2, hbv2]
          linarith
        linarith [this]
      exact this
    · rw [hcast]
      have h1 := hau2
      have h2 := hbv1
      rw [add_div] at h1
      rw [add_div, sub_div]
      linarith
    · linarith
  rcases le_total b a with hba | hab
  · exact core a b u v hu.1 hu.2 hv.1 hv.2 hba bu.1 bu.2 bv.1 bv.2
  · have := core b a v u hv.1 hv.2 hu.1 hu.2 hab bv.1 bv.2 bu.1 bu.2
    rw [cd_sub_comm]
    rw [← Phi_neg, neg_sub]
    exact this


/-- the mass of the arc `k`. -/
noncomputable def arcMass {H : ℕ} (arc : ι → Fin H) (m : ι → ℝ) (k : Fin H) : ℝ :=
  ∑ i ∈ univ.filter (fun i => arc i = k), m i

/-- `s_2 = ∑_k μ(I_k)²`. -/
noncomputable def s2 {H : ℕ} (arc : ι → Fin H) (m : ι → ℝ) : ℝ := ∑ k, arcMass arc m k ^ 2

lemma group_by_arcs {H : ℕ} (arc : ι → Fin H) (m : ι → ℝ) (f : Fin H → Fin H → ℝ) :
    ∑ i, ∑ k, m i * m k * f (arc i) (arc k) =
      ∑ a, ∑ b, f a b * arcMass arc m a * arcMass arc m b := by
  have h1 : ∀ F : ι → ℝ, ∑ i, F i = ∑ a : Fin H, ∑ i ∈ univ.filter (fun i => arc i = a), F i :=
    fun F => (Finset.sum_fiberwise univ arc F).symm
  rw [h1]
  refine sum_congr rfl fun a _ => ?_
  have : ∀ i ∈ univ.filter (fun i => arc i = a), ∑ k, m i * m k * f (arc i) (arc k) =
      ∑ b, f a b * arcMass arc m b * m i := by
    intro i hi
    have hia : arc i = a := (mem_filter.mp hi).2
    rw [h1 (fun k => m i * m k * f (arc i) (arc k))]
    refine sum_congr rfl fun b _ => ?_
    unfold arcMass
    simp only [Finset.mul_sum, Finset.sum_mul]
    refine sum_congr rfl fun k hk => ?_
    have hkb : arc k = b := (mem_filter.mp hk).2
    rw [hia, hkb]; ring
  rw [sum_congr rfl this, sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [← Finset.mul_sum]
  unfold arcMass
  ring


/-- **Theorem (i)** (Schur): `I_2(μ;H) ≤ 4 s_2`. -/
theorem partI {H : ℕ} [NeZero H] (m x : ι → ℝ) (hm : ∀ i, 0 ≤ m i)
    (hx : ∀ i, 0 ≤ x i ∧ x i < 1) :
    Imom H 1 m x ≤ 4 * s2 (arcIdx H x hx) m := by
  have hH : 1 ≤ H := Nat.pos_of_ne_zero (NeZero.ne H)
  rw [I_expand hH]
  set arc := arcIdx H x hx with harc
  have e1 : ∑ p : Fin 1 → ι × ι, (∏ j, (m (p j).1 * m (p j).2)) * Phi H (∑ j, (x (p j).1 - x (p j).2)) =
      ∑ a : ι × ι, (m a.1 * m a.2) * Phi H (x a.1 - x a.2) := by
    refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (ι × ι)) _ _ (fun p => ?_)
    simp
  rw [e1, Fintype.sum_prod_type]
  have e2 : ∑ i, ∑ k, (m i * m k) * Phi H (x i - x k) ≤
      ∑ i, ∑ k, m i * m k * (fun a b : Fin H => gk (cd (a - b))) (arc i) (arc k) := by
    refine sum_le_sum fun i _ => sum_le_sum fun k _ => ?_
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hm i) (hm k))
    exact Phi_le_gk (x i) (x k) (hx i) (hx k) (arc i) (arc k) rfl rfl
  refine e2.trans ?_
  rw [group_by_arcs arc m (fun a b : Fin H => gk (cd (a - b)))]
  have hsch := Q13261Cert.schur_symmetric_bound (H := H) (fun a b => gk (cd (a - b)))
    (arcMass arc m) 4 (fun a b => gk_nonneg _) (fun a b => by simp only [cd_sub_comm a b])
    (fun a => by
      have : ∑ b : Fin H, gk (cd (a - b)) = ∑ z : Fin H, gk (cd z) :=
        Equiv.sum_comp (Equiv.subLeft a) (fun z => gk (cd z))
      rw [this]; exact sum_gk_cd H)
  unfold s2
  exact hsch

end Q13313
