import DigitSums.H4P.HL.E.R8c_Line

/-!
# Seat r8c: equidistribution of a periodic weight on a region with few line crossings

For `ψ : ℤ^κ → ℝ`, `D`-periodic in every coordinate with `|ψ| ≤ 1`, and a `[0,1]`-valued
weight `𝟙` whose restriction to every coordinate line of the box `∏ [lo_j, hi_j]` has total
variation `≤ V`:
  `|∑_{z ∈ box} 𝟙(z) ψ(z) - (∑_z 𝟙(z)) · D^{-|κ|} ∑_{k ∈ [0,D)^κ} ψ(k)| ≤ ∑_j |box|·2D(1+V)/n_j`
(`equi_main`). Proof: average `ψ` over one period in one direction at a time; each step costs
the line bound of `R8c_Line`; after all directions the average is constant.

This replaces the paper's cell count at l.317 (see `R8c_Line`). STATUS: PROVED; no Input.
-/

open Finset Function

namespace H4P.HL.E.R8c

section
variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- `D`-periodicity in every coordinate. -/
def Per (D : ℕ) (ψ : (κ → ℤ) → ℝ) : Prop := ∀ z j, ψ (update z j (z j + D)) = ψ z

/-- Average over one period in direction `j`. -/
noncomputable def avgDir (D : ℕ) (j : κ) (ψ : (κ → ℤ) → ℝ) (z : κ → ℤ) : ℝ :=
  (1 / (D : ℝ)) * ∑ t ∈ range D, ψ (update z j (z j + t))

/-- Window sums along a line are shift invariant. -/
theorem window_const {D : ℕ} {ψ : (κ → ℤ) → ℝ} (hψ : Per D ψ) (z : κ → ℤ) (j : κ) (s : ℤ) :
    ∑ t ∈ range D, ψ (update z j (s + t)) = ∑ t ∈ range D, ψ (update z j t) := by
  have step : ∀ s : ℤ, ∑ t ∈ range D, ψ (update z j (s + 1 + t)) =
      ∑ t ∈ range D, ψ (update z j (s + t)) := by
    intro s
    cases D with
    | zero => simp
    | succ D =>
      rw [sum_range_succ, sum_range_succ' (fun t => ψ (update z j (s + t)))]
      have hP := hψ (update z j s) j
      simp only [update_self, update_idem] at hP
      have e1 : ∀ t : ℕ, s + 1 + (t : ℤ) = s + ((t + 1 : ℕ) : ℤ) := fun t => by push_cast; ring
      simp only [e1]
      rw [hP]
      simp
  induction s using Int.induction_on with
  | zero => simp
  | succ i ih => rw [step, ih]
  | pred i ih =>
    have := step (-(i : ℤ) - 1)
    rw [show -(i : ℤ) - 1 + 1 = -(i : ℤ) by ring, ih] at this
    exact this.symm

theorem avgDir_update {D : ℕ} {ψ : (κ → ℤ) → ℝ} (hψ : Per D ψ) (j : κ) (z : κ → ℤ) (s : ℤ) :
    avgDir D j ψ (update z j s) = avgDir D j ψ z := by
  unfold avgDir
  simp only [update_self, update_idem]
  rw [window_const hψ z j s, window_const hψ z j (z j)]

theorem avgDir_update_other {D : ℕ} {ψ : (κ → ℤ) → ℝ} {j k : κ} (hjk : k ≠ j)
    (hinv : ∀ z s, ψ (update z k s) = ψ z) (z : κ → ℤ) (s : ℤ) :
    avgDir D j ψ (update z k s) = avgDir D j ψ z := by
  unfold avgDir
  congr 1
  refine sum_congr rfl fun t _ => ?_
  rw [update_of_ne hjk.symm, update_comm hjk, hinv]

theorem per_avgDir {D : ℕ} {ψ : (κ → ℤ) → ℝ} (hψ : Per D ψ) (j : κ) : Per D (avgDir D j ψ) := by
  intro z k
  by_cases hkj : k = j
  · subst hkj; exact avgDir_update hψ k z _
  · unfold avgDir
    congr 1
    refine sum_congr rfl fun t _ => ?_
    rw [update_of_ne (Ne.symm hkj) , update_comm hkj]
    have := hψ (update z j (z j + t)) k
    rwa [update_of_ne hkj] at this

theorem abs_avgDir_le {D : ℕ} (hD : 0 < D) {ψ : (κ → ℤ) → ℝ} (hb : ∀ z, |ψ z| ≤ 1) (j : κ)
    (z : κ → ℤ) : |avgDir D j ψ z| ≤ 1 := by
  unfold avgDir
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / D)]
  calc 1 / (D : ℝ) * |∑ t ∈ range D, ψ (update z j (z j + t))|
      ≤ 1 / D * ∑ _t ∈ range D, (1 : ℝ) := by
        gcongr
        exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun t _ => hb _)
    _ = 1 := by rw [sum_const, card_range, nsmul_eq_mul, mul_one]; field_simp

/-- The line decomposition: `∑_z F(z) = ∑_z |B_j|⁻¹ ∑_{s ∈ B_j} F(z[j ↦ s])`. -/
theorem sum_lines (B : κ → Finset ℤ) (j : κ) (F : (κ → ℤ) → ℝ) :
    ∑ z ∈ Fintype.piFinset B, ∑ s ∈ B j, F (update z j s) =
      (B j).card * ∑ z ∈ Fintype.piFinset B, F z := by
  have h := sum_nbij' (s := Fintype.piFinset B ×ˢ B j) (t := Fintype.piFinset B ×ˢ B j)
    (f := fun p : (κ → ℤ) × ℤ => F (update p.1 j p.2)) (g := fun p => F p.1)
    (fun p => (update p.1 j p.2, p.1 j)) (fun p => (update p.1 j p.2, p.1 j))
    (fun p hp => by
      simp only [mem_product, Fintype.mem_piFinset] at hp ⊢
      refine ⟨fun i => ?_, hp.1 j⟩
      rw [update_apply]; split_ifs with h
      · subst h; exact hp.2
      · exact hp.1 i)
    (fun p hp => by
      simp only [mem_product, Fintype.mem_piFinset] at hp ⊢
      refine ⟨fun i => ?_, hp.1 j⟩
      rw [update_apply]; split_ifs with h
      · subst h; exact hp.2
      · exact hp.1 i)
    (fun p _ => by simp)
    (fun p _ => by simp)
    (fun p _ => rfl)
  rw [sum_product, sum_product] at h
  simp only at h
  rw [h]
  simp only [sum_const, nsmul_eq_mul, ← mul_sum]

/-- `∑_{s ∈ [lo, lo+n)} h s = ∑_{k<n} h(lo + k)`. -/
theorem sum_Icc_eq_range (lo hi : ℤ) (h : ℤ → ℝ) :
    ∑ s ∈ Icc lo hi, h s = ∑ k ∈ range (hi + 1 - lo).toNat, h (lo + k) := by
  have : Icc lo hi = (range (hi + 1 - lo).toNat).image (fun k : ℕ => lo + k) := by
    ext s
    simp only [mem_Icc, mem_image, mem_range]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨(s - lo).toNat, by omega, by omega⟩
    · rintro ⟨k, hk, rfl⟩
      omega
  rw [this, sum_image]
  intro a _ b _ hab
  simpa using hab

/-- **One averaging step.** -/
theorem step_bound {D : ℕ} (hD : 0 < D) {Ψ : (κ → ℤ) → ℝ} (hΨ : Per D Ψ) (hb : ∀ z, |Ψ z| ≤ 1)
    (lo hi : κ → ℤ) (ind : (κ → ℤ) → ℝ) (hind : ∀ z, 0 ≤ ind z ∧ ind z ≤ 1) {V : ℝ} (j : κ)
    (hV : ∀ z, tv (fun k => ind (update z j (lo j + k))) (hi j + 1 - lo j).toNat ≤ V)
    (hn : lo j ≤ hi j) :
    |∑ z ∈ Fintype.piFinset (fun i => Icc (lo i) (hi i)), ind z * (Ψ z - avgDir D j Ψ z)| ≤
      (Fintype.piFinset (fun i => Icc (lo i) (hi i))).card * (2 * D * (1 + V)) /
        (hi j + 1 - lo j).toNat := by
  set B := fun i => Icc (lo i) (hi i)
  set n := (hi j + 1 - lo j).toNat
  have hnpos : (0 : ℝ) < n := by
    have : 0 < n := by omega
    exact_mod_cast this
  have hcard : ((B j).card : ℝ) = n := by
    simp only [B, n, Int.card_Icc]
  have hdec := sum_lines B j (fun z => ind z * (Ψ z - avgDir D j Ψ z))
  rw [hcard] at hdec
  have e : ∑ z ∈ Fintype.piFinset B, ind z * (Ψ z - avgDir D j Ψ z) =
      (1 / (n : ℝ)) * ∑ z ∈ Fintype.piFinset B, ∑ s ∈ B j,
        ind (update z j s) * (Ψ (update z j s) - avgDir D j Ψ (update z j s)) := by
    rw [hdec]; field_simp
  rw [e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / n)]
  have hline : ∀ z, |∑ s ∈ B j, ind (update z j s) *
      (Ψ (update z j s) - avgDir D j Ψ (update z j s))| ≤ 2 * D * (1 + V) := by
    intro z
    rw [sum_Icc_eq_range]
    set g : ℤ → ℝ := fun s => Ψ (update z j s) - avgDir D j Ψ (update z j s)
    have hg : ∀ s, |g s| ≤ 2 := fun s => by
      have := hb (update z j s); have := abs_avgDir_le hD hb j (update z j s)
      exact (abs_sub _ _).trans (by linarith)
    have hw : ∀ s, ∑ t ∈ range D, g (s + t) = 0 := by
      intro s
      simp only [g, sum_sub_distrib]
      have h1 : ∀ t : ℕ, avgDir D j Ψ (update z j (s + t)) = avgDir D j Ψ (update z j s) :=
        fun t => by rw [avgDir_update hΨ, avgDir_update hΨ]
      simp only [h1, sum_const, card_range, nsmul_eq_mul]
      unfold avgDir
      simp only [update_self, update_idem]
      have hD' : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
      field_simp
      ring
    have := line_bound hD g hg hw (fun k => ind (update z j (lo j + k))) (lo j) n
      (by rw [abs_of_nonneg (hind _).1]; exact (hind _).2)
    have htv := hV z
    unfold tv at htv
    calc _ ≤ D * 2 * (1 + ∑ k ∈ range n, |ind (update z j (lo j + ↑(k + 1))) -
          ind (update z j (lo j + ↑k))|) := this
      _ ≤ D * 2 * (1 + V) := by gcongr
      _ = 2 * D * (1 + V) := by ring
  calc 1 / (n : ℝ) * |∑ z ∈ Fintype.piFinset B, ∑ s ∈ B j, ind (update z j s) *
        (Ψ (update z j s) - avgDir D j Ψ (update z j s))|
      ≤ 1 / n * ∑ _z ∈ Fintype.piFinset B, 2 * D * (1 + V) := by
        gcongr
        exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z _ => hline z)
    _ = _ := by rw [sum_const, nsmul_eq_mul]; ring

/-- Iterated averages. -/
noncomputable def avgList (D : ℕ) (l : List κ) (ψ : (κ → ℤ) → ℝ) : (κ → ℤ) → ℝ :=
  l.foldr (avgDir D) ψ

theorem per_avgList {D : ℕ} {ψ : (κ → ℤ) → ℝ} (hψ : Per D ψ) (l : List κ) :
    Per D (avgList D l ψ) := by
  induction l with
  | nil => exact hψ
  | cons j l ih => exact per_avgDir ih j

theorem abs_avgList_le {D : ℕ} (hD : 0 < D) {ψ : (κ → ℤ) → ℝ} (hb : ∀ z, |ψ z| ≤ 1)
    (l : List κ) (z : κ → ℤ) : |avgList D l ψ z| ≤ 1 := by
  induction l generalizing z with
  | nil => exact hb z
  | cons j l ih => exact abs_avgDir_le hD ih j z

theorem avgList_inv {D : ℕ} {ψ : (κ → ℤ) → ℝ} (hψ : Per D ψ) (l : List κ) (j : κ) (hj : j ∈ l)
    (z : κ → ℤ) (s : ℤ) : avgList D l ψ (update z j s) = avgList D l ψ z := by
  induction l generalizing z s with
  | nil => simp at hj
  | cons k l ih =>
    show avgDir D k (avgList D l ψ) (update z j s) = avgDir D k (avgList D l ψ) z
    by_cases hjk : j = k
    · subst hjk; exact avgDir_update (per_avgList hψ l) j z s
    · have hj' : j ∈ l := by simpa [hjk] using hj
      exact avgDir_update_other hjk (fun z s => ih hj' z s) z s

/-- **Telescoping.** -/
theorem telescope {D : ℕ} (hD : 0 < D) {ψ : (κ → ℤ) → ℝ} (hψ : Per D ψ) (hb : ∀ z, |ψ z| ≤ 1)
    (lo hi : κ → ℤ) (hn : ∀ j, lo j ≤ hi j) (ind : (κ → ℤ) → ℝ)
    (hind : ∀ z, 0 ≤ ind z ∧ ind z ≤ 1) {V : ℝ}
    (hV : ∀ z j, tv (fun k => ind (update z j (lo j + k))) (hi j + 1 - lo j).toNat ≤ V)
    (l : List κ) :
    |∑ z ∈ Fintype.piFinset (fun i => Icc (lo i) (hi i)), ind z * ψ z -
        ∑ z ∈ Fintype.piFinset (fun i => Icc (lo i) (hi i)), ind z * avgList D l ψ z| ≤
      (l.map fun j => (Fintype.piFinset (fun i => Icc (lo i) (hi i))).card * (2 * D * (1 + V)) /
        ((hi j + 1 - lo j).toNat : ℝ)).sum := by
  induction l with
  | nil => simp [avgList]
  | cons j l ih =>
    simp only [List.map_cons, List.sum_cons]
    have hstep := step_bound hD (per_avgList hψ l) (abs_avgList_le hD hb l) lo hi ind hind j
      (hV · j) (hn j)
    have e : ∑ z ∈ Fintype.piFinset (fun i => Icc (lo i) (hi i)), ind z * avgList D l ψ z -
        ∑ z ∈ Fintype.piFinset (fun i => Icc (lo i) (hi i)), ind z * avgList D (j :: l) ψ z =
        ∑ z ∈ Fintype.piFinset (fun i => Icc (lo i) (hi i)),
          ind z * (avgList D l ψ z - avgDir D j (avgList D l ψ) z) := by
      rw [← sum_sub_distrib]; refine sum_congr rfl fun z _ => ?_
      show _ - ind z * avgDir D j (avgList D l ψ) z = _
      ring
    calc _ = |(∑ z ∈ Fintype.piFinset (fun i => Icc (lo i) (hi i)), ind z * ψ z -
            ∑ z ∈ Fintype.piFinset (fun i => Icc (lo i) (hi i)), ind z * avgList D l ψ z) +
          (∑ z ∈ Fintype.piFinset (fun i => Icc (lo i) (hi i)), ind z * avgList D l ψ z -
            ∑ z ∈ Fintype.piFinset (fun i => Icc (lo i) (hi i)),
              ind z * avgList D (j :: l) ψ z)| := by ring_nf
      _ ≤ _ := (abs_add_le _ _).trans (by rw [e]; linarith)

/-- A function invariant in every direction is constant. -/
theorem const_of_inv {Ψ : (κ → ℤ) → ℝ} (hinv : ∀ j z s, Ψ (update z j s) = Ψ z)
    (z z' : κ → ℤ) : Ψ z = Ψ z' := by
  have key : ∀ S : Finset κ, Ψ z = Ψ (fun i => if i ∈ S then z' i else z i) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih =>
      rw [ih]
      have : (fun i => if i ∈ insert a S then z' i else z i) =
          update (fun i => if i ∈ S then z' i else z i) a (z' a) := by
        ext i; by_cases hi : i = a
        · subst hi; simp
        · simp [hi, update_of_ne hi]
      rw [this, hinv]
  have := key univ
  simpa using this

/-- The period cube `[0, D)^κ`. -/
def cube (D : ℕ) : Finset (κ → ℤ) := Fintype.piFinset fun _ => Icc 0 ((D : ℤ) - 1)

theorem card_cube (D : ℕ) : (cube (κ := κ) D).card = D ^ Fintype.card κ := by
  unfold cube
  rw [Fintype.card_piFinset, prod_const, card_univ, Int.card_Icc]
  congr 1; omega

theorem cube_sum_avgDir {D : ℕ} (hD : 0 < D) {Ψ : (κ → ℤ) → ℝ} (hΨ : Per D Ψ) (j : κ) :
    ∑ k ∈ cube D, avgDir D j Ψ k = ∑ k ∈ cube D, Ψ k := by
  have hcj : ((Icc (0 : ℤ) ((D : ℤ) - 1)).card : ℝ) = D := by
    rw [Int.card_Icc]; congr 1; push_cast; omega
  have hD' : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  -- both sides via `sum_lines`
  have h1 := sum_lines (fun _ : κ => Icc (0 : ℤ) ((D : ℤ) - 1)) j (avgDir D j Ψ)
  have h2 := sum_lines (fun _ : κ => Icc (0 : ℤ) ((D : ℤ) - 1)) j Ψ
  simp only [hcj] at h1 h2
  have hl : ∀ k : κ → ℤ, ∑ s ∈ Icc (0 : ℤ) ((D : ℤ) - 1), avgDir D j Ψ (update k j s) =
      ∑ s ∈ Icc (0 : ℤ) ((D : ℤ) - 1), Ψ (update k j s) := by
    intro k
    simp only [avgDir_update hΨ, sum_const, Int.card_Icc, nsmul_eq_mul]
    have hn : ((D : ℤ) - 1 + 1 - 0).toNat = D := by omega
    rw [sum_Icc_eq_range, hn]
    unfold avgDir
    rw [window_const hΨ k j (k j)]
    simp only [zero_add]
    field_simp
  have := h1.symm.trans ((sum_congr rfl fun k _ => hl k).trans h2)
  unfold cube
  exact mul_left_cancel₀ hD' this

theorem cube_sum_avgList {D : ℕ} (hD : 0 < D) {ψ : (κ → ℤ) → ℝ} (hψ : Per D ψ) (l : List κ) :
    ∑ k ∈ cube D, avgList D l ψ k = ∑ k ∈ cube D, ψ k := by
  induction l with
  | nil => rfl
  | cons j l ih => exact (cube_sum_avgDir hD (per_avgList hψ l) j).trans ih

/-- **Equidistribution.** -/
theorem equi_main {D : ℕ} (hD : 0 < D) {ψ : (κ → ℤ) → ℝ} (hψ : Per D ψ) (hb : ∀ z, |ψ z| ≤ 1)
    (lo hi : κ → ℤ) (hn : ∀ j, lo j ≤ hi j) (ind : (κ → ℤ) → ℝ)
    (hind : ∀ z, 0 ≤ ind z ∧ ind z ≤ 1) {V : ℝ}
    (hV : ∀ z j, tv (fun k => ind (update z j (lo j + k))) (hi j + 1 - lo j).toNat ≤ V) :
    |∑ z ∈ Fintype.piFinset (fun i => Icc (lo i) (hi i)), ind z * ψ z -
        (∑ z ∈ Fintype.piFinset (fun i => Icc (lo i) (hi i)), ind z) *
          ((∑ k ∈ cube D, ψ k) / (D : ℝ) ^ Fintype.card κ)| ≤
      ∑ j, (Fintype.piFinset (fun i => Icc (lo i) (hi i))).card * (2 * D * (1 + V)) /
        ((hi j + 1 - lo j).toNat : ℝ) := by
  set l := (univ : Finset κ).toList
  have ht := telescope hD hψ hb lo hi hn ind hind hV l
  have hinv : ∀ j z s, avgList D l ψ (update z j s) = avgList D l ψ z :=
    fun j z s => avgList_inv hψ l j (by simp [l]) z s
  have hconst : ∀ z, avgList D l ψ z = (∑ k ∈ cube D, ψ k) / (D : ℝ) ^ Fintype.card κ := by
    intro z
    have hc := cube_sum_avgList hD hψ l
    have : ∀ k, avgList D l ψ k = avgList D l ψ z := fun k => const_of_inv hinv k z
    simp only [this, sum_const, card_cube, nsmul_eq_mul] at hc
    have hD' : ((D : ℝ) ^ Fintype.card κ) ≠ 0 := by
      have : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
      exact pow_ne_zero _ this
    rw [← hc]; push_cast; field_simp
  simp only [hconst] at ht
  rw [sum_mul]
  have hsum : (l.map fun j => (Fintype.piFinset (fun i => Icc (lo i) (hi i))).card *
      (2 * D * (1 + V)) / ((hi j + 1 - lo j).toNat : ℝ)).sum =
      ∑ j, (Fintype.piFinset (fun i => Icc (lo i) (hi i))).card * (2 * D * (1 + V)) /
        ((hi j + 1 - lo j).toNat : ℝ) := Finset.sum_map_toList _ _
  rw [hsum] at ht
  exact ht

end

end H4P.HL.E.R8c
