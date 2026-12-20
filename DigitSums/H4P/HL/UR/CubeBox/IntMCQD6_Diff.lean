import DigitSums.H4.GowersCS

/-!
# Duet D6 (20 Dec), d = 2 terminal: multiplicative derivatives on `ZMod L`

Bookkeeping for the von Neumann step (`IntMCQD6_VN`):
* `dif u H y = H y * conj (H (y + u))`, iterated `difs`;
* **`sum_gcube_dif`**: `Σ_u gcube_k (dif u H) = L · gcube_{k+1} H` (one cube direction is a
  derivative direction);
* **`sum_gcube_difs`**: `Σ_{u ∈ (ℤ/L)^n} gcube_k (difs u H) = L^n · gcube_{k+n} H`;
* **`sum_mul_le`**, **`sum_pi_mul_le`** (positivity trick replacing digit splitting): for
  `G ≥ 0`, `Σ_t G(a t) ≤ |a| Σ_u G(u)` (`a ≠ 0`), and the product form over `Fin n`.
-/

open Finset

namespace H4P.HL.UR.DC.IntMCQ.D6

open H4 H4.GCSAux

variable {L : ℕ}

/-- multiplicative derivative `y ↦ H y · conj H (y + u)`. -/
noncomputable def dif (u : ZMod L) (H : ZMod L → ℂ) : ZMod L → ℂ :=
  fun y => H y * (starRingEnd ℂ) (H (y + u))

/-- iterated multiplicative derivative (first direction `u 0` applied first). -/
noncomputable def difs : {n : ℕ} → (Fin n → ZMod L) → (ZMod L → ℂ) → ZMod L → ℂ
  | 0, _, H => H
  | _ + 1, u, H => difs (Fin.tail u) (dif (u 0) H)

theorem difs_zero (u : Fin 0 → ZMod L) (H : ZMod L → ℂ) : difs u H = H := rfl

theorem difs_succ {n : ℕ} (u : Fin (n + 1) → ZMod L) (H : ZMod L → ℂ) :
    difs u H = difs (Fin.tail u) (dif (u 0) H) := rfl

theorem norm_dif_le (u : ZMod L) (H : ZMod L → ℂ) (hH : ∀ y, ‖H y‖ ≤ 1) (y : ZMod L) :
    ‖dif u H y‖ ≤ 1 := by
  unfold dif
  rw [norm_mul, Complex.norm_conj]
  exact mul_le_one₀ (hH _) (norm_nonneg _) (hH _)

theorem norm_difs_le : ∀ {n : ℕ} (u : Fin n → ZMod L) (H : ZMod L → ℂ),
    (∀ y, ‖H y‖ ≤ 1) → ∀ y, ‖difs u H y‖ ≤ 1
  | 0, _, _, hH, y => hH y
  | _ + 1, u, H, hH, y => norm_difs_le (Fin.tail u) _ (norm_dif_le _ _ hH) y

theorem face_dif (k : ℕ) (t x : ZMod L) (h : Fin k → ZMod L) (H : ZMod L → ℂ) :
    face k L (fun _ => dif t H) x h =
      face k L (fun _ => H) x h * (starRingEnd ℂ) (face k L (fun _ => H) (x + t) h) := by
  unfold face dif
  rw [map_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun ω _ => ?_
  rw [cpow_mul, cpow_conj, cvert_add]

/-- **PROVED**: summing a `k`-cube of `dif u H` over `u` gives `L` times the `(k+1)`-cube. -/
theorem sum_gcube_dif [NeZero L] (k : ℕ) (H : ZMod L → ℂ) :
    ∑ u : ZMod L, gcube k L (dif u H) = (L : ℂ) * gcube (k + 1) L H := by
  have hL : (L : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne L
  unfold gcube
  rw [gip_eq_face (k + 1)]
  have hsplit : ∀ x : ZMod L, ∑ h : Fin (k + 1) → ZMod L, face (k + 1) L (fun _ => H) x h
      = ∑ t : ZMod L, ∑ h : Fin k → ZMod L, face k L (fun _ => dif t H) x h := by
    intro x
    rw [sum_split 0]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun h _ => ?_
    rw [face_split 0, face_dif]
  simp only [hsplit]
  rw [Finset.sum_comm]
  simp only [gip_eq_face, ← Finset.mul_sum]
  rw [← mul_assoc]
  congr 1
  field_simp
  ring

/-- **PROVED**: `Σ_{u ∈ (ℤ/L)^n} gcube_k (difs u H) = L^n · gcube_{k+n} H`. -/
theorem sum_gcube_difs [NeZero L] : ∀ (n k : ℕ) (H : ZMod L → ℂ),
    ∑ u : Fin n → ZMod L, gcube k L (difs u H) = (L : ℂ) ^ n * gcube (k + n) L H
  | 0, k, H => by simp [difs_zero]
  | n + 1, k, H => by
    rw [sum_split 0]
    have e : ∀ (t : ZMod L) (h : Fin n → ZMod L),
        difs (Fin.insertNth 0 t h : Fin (n + 1) → ZMod L) H = difs h (dif t H) := by
      intro t h
      rw [difs_succ, Fin.insertNth_zero', Fin.tail_cons, Fin.cons_zero]
    simp only [e, sum_gcube_difs n k]
    rw [← Finset.mul_sum, sum_gcube_dif, pow_succ]
    have : k + n + 1 = k + (n + 1) := by omega
    rw [this]
    ring

/-! ### The positivity trick for dilated directions -/

/-- the kernel of multiplication by a nonzero integer on `ZMod L` has at most `|a|` elements. -/
theorem card_ker_le [NeZero L] (a : ℤ) (ha : a ≠ 0) :
    (Finset.univ.filter (fun t : ZMod L => (a : ZMod L) * t = 0)).card ≤ a.natAbs := by
  have hLpos : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  have hapos : 0 < a.natAbs := Int.natAbs_pos.2 ha
  have hdvd : ∀ t : ZMod L, (a : ZMod L) * t = 0 → L ∣ a.natAbs * t.val := by
    intro t ht
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, ZMod.natCast_zmod_val]
    have key : ((a.natAbs : ℤ) : ZMod L) * t = 0 := by
      rcases Int.natAbs_eq a with h | h
      · rw [← h]; exact ht
      · have : (a.natAbs : ℤ) = -a := by omega
        rw [this, Int.cast_neg, neg_mul, ht, neg_zero]
    rwa [Int.cast_natCast] at key
  refine (Finset.card_le_card_of_injOn (fun t => a.natAbs * t.val / L) ?_ ?_).trans
    (Finset.card_range _).le
  · intro t ht
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ht
    simp only [Finset.coe_range, Set.mem_Iio]
    rw [Nat.div_lt_iff_lt_mul hLpos]
    exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt t) hapos
  · intro t1 h1 t2 h2 heq
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at h1 h2
    have e1 := Nat.div_mul_cancel (hdvd t1 h1)
    have e2 := Nat.div_mul_cancel (hdvd t2 h2)
    simp only at heq
    have : a.natAbs * t1.val = a.natAbs * t2.val := by rw [← e1, ← e2, heq]
    exact ZMod.val_injective L (Nat.eq_of_mul_eq_mul_left hapos this)

/-- each fibre of `t ↦ a t` has at most `|a|` elements. -/
theorem card_fiber_le [NeZero L] (a : ℤ) (ha : a ≠ 0) (u : ZMod L) :
    (Finset.univ.filter (fun t : ZMod L => (a : ZMod L) * t = u)).card ≤ a.natAbs := by
  by_cases hne : ∃ t0 : ZMod L, (a : ZMod L) * t0 = u
  · obtain ⟨t0, ht0⟩ := hne
    refine (Finset.card_le_card_of_injOn (fun t => t - t0) ?_ ?_).trans (card_ker_le a ha)
    · intro t ht
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ht ⊢
      rw [mul_sub, ht, ht0, sub_self]
    · intro t1 _ t2 _ h
      simpa using h
  · push Not at hne
    have : Finset.univ.filter (fun t : ZMod L => (a : ZMod L) * t = u) = ∅ :=
      Finset.filter_false_of_mem fun t _ => hne t
    rw [this, Finset.card_empty]
    exact Nat.zero_le _

/-- **PROVED** (positivity trick): `Σ_t G(a t) ≤ |a| Σ_u G(u)` for `G ≥ 0`, `a ≠ 0`. -/
theorem sum_mul_le [NeZero L] (a : ℤ) (ha : a ≠ 0) (G : ZMod L → ℝ) (hG : ∀ u, 0 ≤ G u) :
    ∑ t : ZMod L, G ((a : ZMod L) * t) ≤ (a.natAbs : ℝ) * ∑ u : ZMod L, G u := by
  rw [← Finset.sum_fiberwise (Finset.univ : Finset (ZMod L)) (fun t => (a : ZMod L) * t)
    (fun t => G ((a : ZMod L) * t)), Finset.mul_sum]
  refine Finset.sum_le_sum fun u _ => ?_
  have e : ∑ t ∈ Finset.univ.filter (fun t : ZMod L => (a : ZMod L) * t = u), G ((a : ZMod L) * t)
      = ∑ t ∈ Finset.univ.filter (fun t : ZMod L => (a : ZMod L) * t = u), G u :=
    Finset.sum_congr rfl fun t ht => by rw [(Finset.mem_filter.1 ht).2]
  rw [e, Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_fiber_le a ha u) (hG u)

/-- **PROVED**: the product form over `Fin n`. -/
theorem sum_pi_mul_le [NeZero L] : ∀ (n : ℕ) (a : Fin n → ℤ), (∀ j, a j ≠ 0) →
    ∀ (G : (Fin n → ZMod L) → ℝ), (∀ u, 0 ≤ G u) →
    ∑ t : Fin n → ZMod L, G (fun j => (a j : ZMod L) * t j)
      ≤ (∏ j, ((a j).natAbs : ℝ)) * ∑ u : Fin n → ZMod L, G u
  | 0, a, _, G, _ => by
    simp only [Finset.univ_unique, Finset.sum_singleton, Finset.univ_eq_empty,
      Finset.prod_empty, one_mul]
    exact le_of_eq (congrArg G (funext fun j => j.elim0))
  | n + 1, a, ha, G, hG => by
    rw [sum_split 0, sum_split 0]
    have e : ∀ (t : ZMod L) (h : Fin n → ZMod L),
        (fun j => (a j : ZMod L) * (Fin.insertNth 0 t h : Fin (n + 1) → ZMod L) j)
          = Fin.insertNth 0 ((a 0 : ZMod L) * t) (fun j => (a j.succ : ZMod L) * h j) := by
      intro t h
      funext j
      refine Fin.cases ?_ (fun j => ?_) j
      · simp
      · simp
    simp only [e]
    have hIH : ∀ t : ZMod L, ∑ h : Fin n → ZMod L,
        G (Fin.insertNth 0 ((a 0 : ZMod L) * t) (fun j => (a j.succ : ZMod L) * h j))
          ≤ (∏ j : Fin n, ((a j.succ).natAbs : ℝ)) *
            ∑ h : Fin n → ZMod L, G (Fin.insertNth 0 ((a 0 : ZMod L) * t) h) :=
      fun t => sum_pi_mul_le n (fun j => a j.succ) (fun j => ha j.succ)
        (fun h => G (Fin.insertNth 0 ((a 0 : ZMod L) * t) h)) (fun h => hG _)
    have hP0 : 0 ≤ ∏ j : Fin n, ((a j.succ).natAbs : ℝ) :=
      Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _
    calc ∑ t : ZMod L, ∑ h : Fin n → ZMod L,
          G (Fin.insertNth 0 ((a 0 : ZMod L) * t) (fun j => (a j.succ : ZMod L) * h j))
        ≤ ∑ t : ZMod L, (∏ j : Fin n, ((a j.succ).natAbs : ℝ)) *
            ∑ h : Fin n → ZMod L, G (Fin.insertNth 0 ((a 0 : ZMod L) * t) h) :=
          Finset.sum_le_sum fun t _ => hIH t
      _ = (∏ j : Fin n, ((a j.succ).natAbs : ℝ)) * ∑ h : Fin n → ZMod L,
            ∑ t : ZMod L, G (Fin.insertNth 0 ((a 0 : ZMod L) * t) h) := by
          rw [← Finset.mul_sum, Finset.sum_comm]
      _ ≤ (∏ j : Fin n, ((a j.succ).natAbs : ℝ)) * ∑ h : Fin n → ZMod L,
            ((a 0).natAbs : ℝ) * ∑ t : ZMod L, G (Fin.insertNth 0 t h) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun h _ =>
            sum_mul_le (a 0) (ha 0) (fun t => G (Fin.insertNth 0 t h)) (fun _ => hG _)) hP0
      _ = (∏ j, ((a j).natAbs : ℝ)) * ∑ t : ZMod L, ∑ h : Fin n → ZMod L,
            G (Fin.insertNth 0 t h) := by
          rw [Fin.prod_univ_succ, ← Finset.mul_sum, Finset.sum_comm]
          ring

end H4P.HL.UR.DC.IntMCQ.D6

#print axioms H4P.HL.UR.DC.IntMCQ.D6.sum_gcube_dif
#print axioms H4P.HL.UR.DC.IntMCQ.D6.sum_gcube_difs
#print axioms H4P.HL.UR.DC.IntMCQ.D6.sum_mul_le
#print axioms H4P.HL.UR.DC.IntMCQ.D6.sum_pi_mul_le
