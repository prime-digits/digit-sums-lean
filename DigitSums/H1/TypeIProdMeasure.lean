import Mathlib

/-!
# Product Bernoulli masks: expectations, monotone comparison, and a concentration bound

Tools for `lem:restriction` (P1.tex l. 322). A random mask `S ⊆ s` retains each `i ∈ s`
independently with probability `π i`; `Ep π s f = 𝔼_S f(S)`.

* `Ep_le_Ep_of_monotone`: for a monotone `f`, raising the retention probabilities raises the
  expectation (the "thinning" and "domination by a product mask" steps of the proof).
* `Ep_pow_dist_mul_le`: if `A` has probability `a` under retention `p`, the distance
  `d(X, A) = min_{S ∈ A} |X \ S|` of an independent `q`-mask `X` (`q < p`) satisfies
  `𝔼 E^{d(X,A)} ≤ 1/a` with `E = (1-q)p/(q(1-p)) > 1`. Hence (Jensen)
  `𝔼 d(X,A) ≤ log(1/a) / log E` (`Ep_dist_le`). The paper obtains the same kind of bound,
  `𝔼|X \ Y| ≤ log(1/a)/D(q‖p)`, by a sequential coupling and the chain rule for relative
  entropy; we prove the needed inequality directly by induction on the coordinates.
-/

open Finset
open scoped BigOperators

noncomputable section

namespace DigitSums.H1.TypeI

variable {ι : Type} [DecidableEq ι]

/-- `𝔼_S f(S)` for the mask `S ⊆ s` retaining each `i` independently with probability `π i`. -/
def Ep (π : ι → ℝ) (s : Finset ι) (f : Finset ι → ℝ) : ℝ :=
  ∑ t ∈ s.powerset, ((∏ i ∈ t, π i) * ∏ i ∈ s \ t, (1 - π i)) * f t

lemma Ep_congr (π : ι → ℝ) (s : Finset ι) {f g : Finset ι → ℝ} (h : ∀ t ⊆ s, f t = g t) :
    Ep π s f = Ep π s g :=
  Finset.sum_congr rfl fun t ht => by rw [h t (Finset.mem_powerset.1 ht)]

lemma weight_nonneg {π : ι → ℝ} {s : Finset ι} (hπ : ∀ i ∈ s, 0 ≤ π i ∧ π i ≤ 1) {t : Finset ι}
    (ht : t ⊆ s) : 0 ≤ (∏ i ∈ t, π i) * ∏ i ∈ s \ t, (1 - π i) :=
  mul_nonneg (Finset.prod_nonneg fun i hi => (hπ i (ht hi)).1)
    (Finset.prod_nonneg fun i hi => by linarith [(hπ i (Finset.mem_sdiff.1 hi).1).2])

lemma Ep_mono {π : ι → ℝ} {s : Finset ι} (hπ : ∀ i ∈ s, 0 ≤ π i ∧ π i ≤ 1)
    {f g : Finset ι → ℝ} (h : ∀ t ⊆ s, f t ≤ g t) : Ep π s f ≤ Ep π s g :=
  Finset.sum_le_sum fun t ht => mul_le_mul_of_nonneg_left (h t (Finset.mem_powerset.1 ht))
    (weight_nonneg hπ (Finset.mem_powerset.1 ht))

lemma Ep_one (π : ι → ℝ) (s : Finset ι) : Ep π s (fun _ => 1) = 1 := by
  unfold Ep
  simp only [mul_one]
  rw [← Finset.prod_add π (fun i => 1 - π i) s]
  simp

lemma Ep_add (π : ι → ℝ) (s : Finset ι) (f g : Finset ι → ℝ) :
    Ep π s (fun t => f t + g t) = Ep π s f + Ep π s g := by
  unfold Ep; rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun t _ => by ring

lemma Ep_const_mul (π : ι → ℝ) (s : Finset ι) (c : ℝ) (f : Finset ι → ℝ) :
    Ep π s (fun t => c * f t) = c * Ep π s f := by
  unfold Ep; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ => by ring

lemma Ep_insert (π : ι → ℝ) {s : Finset ι} {a : ι} (ha : a ∉ s) (f : Finset ι → ℝ) :
    Ep π (insert a s) f = (1 - π a) * Ep π s f + π a * Ep π s (fun t => f (insert a t)) := by
  unfold Ep
  rw [Finset.sum_powerset_insert ha, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun t ht => ?_
    have hts : t ⊆ s := Finset.mem_powerset.1 ht
    have hat : a ∉ t := fun h => ha (hts h)
    have e1 : insert a s \ t = insert a (s \ t) := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_insert]
      constructor
      · rintro ⟨h1 | h1, h2⟩
        · exact Or.inl h1
        · exact Or.inr ⟨h1, h2⟩
      · rintro (h1 | ⟨h1, h2⟩)
        · subst h1; exact ⟨Or.inl rfl, hat⟩
        · exact ⟨Or.inr h1, h2⟩
    rw [e1, Finset.prod_insert (fun h => ha (Finset.mem_sdiff.1 h).1)]; ring
  · refine Finset.sum_congr rfl fun t ht => ?_
    have hts : t ⊆ s := Finset.mem_powerset.1 ht
    have hat : a ∉ t := fun h => ha (hts h)
    rw [Finset.prod_insert hat, Finset.insert_sdiff_insert, Finset.sdiff_insert_of_notMem ha]
    ring

/-- Monotone comparison of product masks (coordinatewise coupling): for a monotone `f` and
`π ≤ π'` pointwise, `𝔼_π f ≤ 𝔼_{π'} f`. -/
lemma Ep_le_Ep_of_monotone (π π' : ι → ℝ) (s : Finset ι)
    (hπ : ∀ i ∈ s, 0 ≤ π i ∧ π i ≤ 1) (hπ' : ∀ i ∈ s, 0 ≤ π' i ∧ π' i ≤ 1)
    (hle : ∀ i ∈ s, π i ≤ π' i) (f : Finset ι → ℝ) (hf : ∀ t t', t ⊆ t' → f t ≤ f t') :
    Ep π s f ≤ Ep π' s f := by
  induction s using Finset.induction_on generalizing f with
  | empty => simp [Ep]
  | insert a s ha ih =>
    have hπs : ∀ i ∈ s, 0 ≤ π i ∧ π i ≤ 1 := fun i hi => hπ i (Finset.mem_insert_of_mem hi)
    have hπ's : ∀ i ∈ s, 0 ≤ π' i ∧ π' i ≤ 1 := fun i hi => hπ' i (Finset.mem_insert_of_mem hi)
    have hles : ∀ i ∈ s, π i ≤ π' i := fun i hi => hle i (Finset.mem_insert_of_mem hi)
    rw [Ep_insert π ha, Ep_insert π' ha]
    have h1 := ih hπs hπ's hles f hf
    have h2 := ih hπs hπ's hles (fun t => f (insert a t))
      (fun t t' h => hf _ _ (Finset.insert_subset_insert a h))
    have h3 : Ep π' s f ≤ Ep π' s (fun t => f (insert a t)) :=
      Ep_mono hπ's fun t _ => hf _ _ (Finset.subset_insert a t)
    have ha0 := hπ a (Finset.mem_insert_self a s)
    have ha1 := hle a (Finset.mem_insert_self a s)
    nlinarith

/-! ### Distance to an event -/

/-- `d(X, A) = min_{S ⊆ s, S ∈ A} |X \ S|` (zero when `A` has no member inside `s`). -/
def distTo (s : Finset ι) (A : Finset ι → Prop) (X : Finset ι) : ℕ :=
  sInf {k | ∃ S ⊆ s, A S ∧ (X \ S).card = k}

lemma distTo_le {s : Finset ι} {A : Finset ι → Prop} (X : Finset ι) {S : Finset ι}
    (hS : S ⊆ s) (hA : A S) : distTo s A X ≤ (X \ S).card :=
  Nat.sInf_le ⟨S, hS, hA, rfl⟩

lemma distTo_spec {s : Finset ι} {A : Finset ι → Prop} (X : Finset ι) (h : ∃ S ⊆ s, A S) :
    ∃ S ⊆ s, A S ∧ (X \ S).card = distTo s A X := by
  obtain ⟨S, hS, hA⟩ := h
  exact Nat.sInf_mem (s := {k | ∃ S ⊆ s, A S ∧ (X \ S).card = k}) ⟨_, S, hS, hA, rfl⟩

lemma Ep_ind_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {s : Finset ι} {A : Finset ι → Prop}
    [DecidablePred A] (h : ∃ S ⊆ s, A S) :
    0 < Ep (fun _ => p) s (fun t => if A t then 1 else 0) := by
  obtain ⟨S, hS, hA⟩ := h
  unfold Ep
  have hpos : 0 < ((∏ i ∈ S, (fun _ => p) i) * ∏ i ∈ s \ S, (1 - (fun _ => p) i)) *
      (if A S then (1 : ℝ) else 0) := by
    rw [ite_eq_left_iff.2 (fun h => absurd hA h), mul_one]
    exact mul_pos (Finset.prod_pos fun _ _ => hp0) (Finset.prod_pos fun _ _ => by linarith)
  refine lt_of_lt_of_le hpos (Finset.single_le_sum (f := fun t =>
    ((∏ i ∈ t, (fun _ => p) i) * ∏ i ∈ s \ t, (1 - (fun _ => p) i)) *
      (if A t then (1 : ℝ) else 0)) (fun t ht => ?_) (Finset.mem_powerset.2 hS))
  refine mul_nonneg (weight_nonneg (fun _ _ => ⟨hp0.le, hp1.le⟩) (Finset.mem_powerset.1 ht)) ?_
  split_ifs <;> norm_num

/-- The base of the exponential moment, `E = (1-q)p / (q(1-p))`. -/
def baseE (p q : ℝ) : ℝ := (1 - q) * p / (q * (1 - p))

lemma one_lt_baseE {p q : ℝ} (hq : 0 < q) (hqp : q < p) (hp : p < 1) : 1 < baseE p q := by
  unfold baseE
  rw [one_lt_div (by nlinarith)]
  nlinarith

/-- Exponential moment of the distance to an event (proved by induction on the coordinates):
`𝔼_{X ∼ q} E^{d(X,A)} · ℙ_{S ∼ p}(S ∈ A) ≤ 1` for `0 < q < p < 1`. -/
theorem Ep_pow_dist_mul_le {p q : ℝ} (hq : 0 < q) (hqp : q < p) (hp : p < 1)
    (s : Finset ι) (A : Finset ι → Prop) [DecidablePred A] (hA : ∃ S ⊆ s, A S) :
    Ep (fun _ => q) s (fun X => baseE p q ^ distTo s A X) *
      Ep (fun _ => p) s (fun t => if A t then 1 else 0) ≤ 1 := by
  classical
  have hE1 := one_lt_baseE hq hqp hp
  set E := baseE p q with hEdef
  have hq1 : q < 1 := hqp.trans hp
  have hp0 : 0 < p := hq.trans hqp
  have hπq : ∀ (s : Finset ι), ∀ i ∈ s, 0 ≤ (fun _ : ι => q) i ∧ (fun _ : ι => q) i ≤ 1 :=
    fun _ _ _ => ⟨hq.le, hq1.le⟩
  have hπp : ∀ (s : Finset ι), ∀ i ∈ s, 0 ≤ (fun _ : ι => p) i ∧ (fun _ : ι => p) i ≤ 1 :=
    fun _ _ _ => ⟨hp0.le, hp.le⟩
  have hkey : (1 - q + q * E) * (1 - p) = 1 - q := by
    have h1 : q ≠ 0 := hq.ne'
    have h2 : 1 - p ≠ 0 := by linarith
    rw [hEdef, baseE]; field_simp; ring
  induction s using Finset.induction_on generalizing A with
  | empty =>
    obtain ⟨S, hS, hAS⟩ := hA
    have hS0 : S = ∅ := Finset.subset_empty.1 hS
    subst hS0
    have hd : distTo ∅ A ∅ = 0 := Nat.eq_zero_of_le_zero (by
      simpa using distTo_le (s := (∅ : Finset ι)) (A := A) ∅ (Finset.Subset.refl _) hAS)
    simp [Ep, hd, hAS]
  | insert a s ha ih =>
    set d := distTo (insert a s) A
    let A1 : Finset ι → Prop := fun t => A (insert a t)
    let AU : Finset ι → Prop := fun t => A t ∨ A (insert a t)
    -- the union event has a witness inside `s`
    have hAU : ∃ S ⊆ s, AU S := by
      obtain ⟨S, hS, hAS⟩ := hA
      by_cases haS : a ∈ S
      · refine ⟨S.erase a, fun x hx => ?_, Or.inr (by rwa [Finset.insert_erase haS])⟩
        have hx' := Finset.mem_erase.1 hx
        rcases Finset.mem_insert.1 (hS hx'.2) with h | h
        · exact absurd h hx'.1
        · exact h
      · refine ⟨S, fun x hx => ?_, Or.inl hAS⟩
        rcases Finset.mem_insert.1 (hS hx) with h | h
        · subst h; exact absurd hx haS
        · exact h
    -- pointwise comparisons of distances
    have hd0 : ∀ X ⊆ s, d X ≤ distTo s AU X := by
      intro X _
      obtain ⟨S, hS, hAS, hcard⟩ := distTo_spec X hAU
      rw [← hcard]
      rcases hAS with h | h
      · exact distTo_le X (hS.trans (Finset.subset_insert a s)) h
      · refine (distTo_le X (Finset.insert_subset_insert a hS) h).trans ?_
        exact Finset.card_le_card (Finset.sdiff_subset_sdiff (le_refl _)
          (Finset.subset_insert a S))
    have hdU : ∀ X ⊆ s, d (insert a X) ≤ distTo s AU X + 1 := by
      intro X _
      obtain ⟨S, hS, hAS, hcard⟩ := distTo_spec X hAU
      rw [← hcard]
      rcases hAS with h | h
      · refine (distTo_le _ (hS.trans (Finset.subset_insert a s)) h).trans ?_
        calc (insert a X \ S).card ≤ (insert a (X \ S)).card := by
              apply Finset.card_le_card; intro x hx
              simp only [Finset.mem_sdiff, Finset.mem_insert] at hx ⊢
              rcases hx with ⟨h1 | h1, h2⟩
              · exact Or.inl h1
              · exact Or.inr ⟨h1, h2⟩
          _ ≤ (X \ S).card + 1 := Finset.card_insert_le _ _
      · refine (distTo_le _ (Finset.insert_subset_insert a hS) h).trans ?_
        rw [Finset.insert_sdiff_insert]
        exact (Finset.card_le_card (Finset.sdiff_subset_sdiff (le_refl _)
          (Finset.subset_insert a S))).trans (Nat.le_succ _)
    have hd1 : ∀ X ⊆ s, (∃ S ⊆ s, A1 S) → d (insert a X) ≤ distTo s A1 X := by
      intro X _ h1
      obtain ⟨S, hS, hAS, hcard⟩ := distTo_spec X h1
      rw [← hcard]
      refine (distTo_le _ (Finset.insert_subset_insert a hS) hAS).trans ?_
      rw [Finset.insert_sdiff_insert]
      exact Finset.card_le_card (Finset.sdiff_subset_sdiff (le_refl _) (Finset.subset_insert a S))
    -- decompose both expectations on the new coordinate
    set FU := Ep (fun _ => q) s (fun X => E ^ distTo s AU X)
    set μU := Ep (fun _ => p) s (fun t => if AU t then 1 else 0)
    set μ0 := Ep (fun _ => p) s (fun t => if A t then 1 else 0)
    set μ1 := Ep (fun _ => p) s (fun t => if A1 t then 1 else 0)
    have hμ : Ep (fun _ => p) (insert a s) (fun t => if A t then 1 else 0) =
        (1 - p) * μ0 + p * μ1 := Ep_insert _ ha _
    have hF : Ep (fun _ => q) (insert a s) (fun X => E ^ d X) =
        (1 - q) * Ep (fun _ => q) s (fun X => E ^ d X) +
          q * Ep (fun _ => q) s (fun X => E ^ d (insert a X)) := Ep_insert _ ha _
    have hFa : Ep (fun _ => q) s (fun X => E ^ d X) ≤ FU :=
      Ep_mono (hπq s) fun X hX => pow_le_pow_right₀ hE1.le (hd0 X hX)
    have hFb : Ep (fun _ => q) s (fun X => E ^ d (insert a X)) ≤ E * FU := by
      rw [← Ep_const_mul]
      refine Ep_mono (hπq s) fun X hX => ?_
      rw [← pow_succ']
      exact pow_le_pow_right₀ hE1.le (hdU X hX)
    have hμ0 : μ0 ≤ μU := Ep_mono (hπp s) fun t _ => by
      by_cases h : A t
      · simp [h, AU]
      · split_ifs <;> norm_num
    have hμ1 : μ1 ≤ μU := Ep_mono (hπp s) fun t _ => by
      by_cases h : A (insert a t)
      · simp [A1, h, AU]
      · simp only [A1, h, ite_false]; split_ifs <;> norm_num
    have ihU := ih AU hAU
    have hFU0 : 0 ≤ FU := Ep_mono (f := fun _ => 0) (hπq s) (fun X _ => by positivity) |>.trans'
      (by simp [Ep])
    have hμUpos : 0 < μU := Ep_ind_pos hp0 hp hAU
    have hμ0nn : 0 ≤ μ0 := Ep_mono (f := fun _ => 0) (hπp s) (fun t _ => by split_ifs <;> norm_num)
      |>.trans' (by simp [Ep])
    have hμ1nn : 0 ≤ μ1 := Ep_mono (f := fun _ => 0) (hπp s) (fun t _ => by split_ifs <;> norm_num)
      |>.trans' (by simp [Ep])
    rw [hF, hμ]
    by_cases h1 : ∃ S ⊆ s, A1 S
    · -- general case: both bounds on the new coordinate
      set F1 := Ep (fun _ => q) s (fun X => E ^ distTo s A1 X)
      have ih1 := ih A1 h1
      have hFc : Ep (fun _ => q) s (fun X => E ^ d (insert a X)) ≤ F1 :=
        Ep_mono (hπq s) fun X hX => pow_le_pow_right₀ hE1.le (hd1 X hX h1)
      have hμ1pos : 0 < μ1 := Ep_ind_pos hp0 hp h1
      have hF1nn : 0 ≤ F1 := Ep_mono (f := fun _ => 0) (hπq s) (fun X _ => by positivity)
        |>.trans' (by simp [Ep])
      set Ga := Ep (fun _ => q) s (fun X => E ^ d X)
      set Gb := Ep (fun _ => q) s (fun X => E ^ d (insert a X))
      have hGa0 : 0 ≤ Ga := Ep_mono (f := fun _ => 0) (hπq s) (fun X _ => by positivity)
        |>.trans' (by simp [Ep])
      have hGb0 : 0 ≤ Gb := Ep_mono (f := fun _ => 0) (hπq s) (fun X _ => by positivity)
        |>.trans' (by simp [Ep])
      have hM : (1 - p) * μ0 + p * μ1 ≤ (1 - p) * μU + p * μ1 := by nlinarith
      have hFF : 0 ≤ (1 - q) * Ga + q * Gb := by nlinarith
      calc ((1 - q) * Ga + q * Gb) * ((1 - p) * μ0 + p * μ1)
          ≤ ((1 - q) * Ga + q * Gb) * ((1 - p) * μU + p * μ1) :=
            mul_le_mul_of_nonneg_left hM hFF
        _ ≤ 1 := by
          by_cases hcase : μU ≤ E * μ1
          · -- use `Gb ≤ F1`
            have hb : ((1 - q) * Ga + q * Gb) ≤ (1 - q) / μU + q / μ1 := by
              have e1 : FU ≤ 1 / μU := by rw [le_div_iff₀ hμUpos]; linarith
              have e2 : F1 ≤ 1 / μ1 := by rw [le_div_iff₀ hμ1pos]; linarith
              have : (1 - q) * Ga ≤ (1 - q) * (1 / μU) :=
                mul_le_mul_of_nonneg_left (hFa.trans e1) (by linarith)
              have : q * Gb ≤ q * (1 / μ1) := mul_le_mul_of_nonneg_left (hFc.trans e2) hq.le
              calc _ ≤ (1 - q) * (1 / μU) + q * (1 / μ1) := by linarith
                _ = _ := by ring
            have hpoly : ((1 - q) / μU + q / μ1) * ((1 - p) * μU + p * μ1) ≤ 1 := by
              rw [div_add_div _ _ hμUpos.ne' hμ1pos.ne', div_mul_eq_mul_div,
                div_le_one (mul_pos hμUpos hμ1pos)]
              have hE' : q * (1 - p) * μU ≤ (1 - q) * p * μ1 := by
                have := mul_le_mul_of_nonneg_left hcase (by nlinarith : 0 ≤ q * (1 - p))
                rw [hEdef, baseE] at this
                have hqp' : q * (1 - p) ≠ 0 := by nlinarith
                calc q * (1 - p) * μU ≤ q * (1 - p) * ((1 - q) * p / (q * (1 - p)) * μ1) := this
                  _ = (1 - q) * p * μ1 := by field_simp
              nlinarith [mul_nonneg (sub_nonneg.2 hμ1) (sub_nonneg.2 hE')]
            calc ((1 - q) * Ga + q * Gb) * ((1 - p) * μU + p * μ1)
                ≤ ((1 - q) / μU + q / μ1) * ((1 - p) * μU + p * μ1) :=
                  mul_le_mul_of_nonneg_right hb (by nlinarith)
              _ ≤ 1 := hpoly
          · -- use `Gb ≤ E FU`
            push Not at hcase
            have hb : ((1 - q) * Ga + q * Gb) ≤ (1 - q + q * E) * FU := by
              have := mul_le_mul_of_nonneg_left hFa (by linarith : (0:ℝ) ≤ 1 - q)
              have := mul_le_mul_of_nonneg_left hFb hq.le
              nlinarith
            have hm : (1 - p) * μU + p * μ1 ≤ (1 - p) * μU + p * μU / E := by
              have : μ1 ≤ μU / E := by
                rw [le_div_iff₀ (by linarith), mul_comm]; exact hcase.le
              have := mul_le_mul_of_nonneg_left this hp0.le
              rw [mul_div_assoc]; linarith
            have hE0 : 0 < E := by linarith
            calc ((1 - q) * Ga + q * Gb) * ((1 - p) * μU + p * μ1)
                ≤ ((1 - q + q * E) * FU) * ((1 - p) * μU + p * μU / E) :=
                  mul_le_mul hb hm (by nlinarith) (by nlinarith)
              _ = (FU * μU) * ((1 - q + q * E) * (1 - p + p / E)) := by field_simp
              _ = FU * μU := by
                  have : (1 - q + q * E) * (1 - p + p / E) = 1 := by
                    rw [hEdef, baseE]; field_simp; ring
                  rw [this, mul_one]
              _ ≤ 1 := ihU
    · -- the event never contains the new coordinate: only the union bound is needed
      push Not at h1
      have hμ1z : μ1 = 0 := by
        have : μ1 = Ep (fun _ => p) s (fun _ => 0) :=
          Ep_congr _ _ fun t ht => by simp [A1, h1 t ht]
        rw [this]; simp [Ep]
      rw [hμ1z, mul_zero, add_zero]
      have hb : ((1 - q) * Ep (fun _ => q) s (fun X => E ^ d X) +
          q * Ep (fun _ => q) s (fun X => E ^ d (insert a X))) ≤ (1 - q + q * E) * FU := by
        have := mul_le_mul_of_nonneg_left hFa (by linarith : (0:ℝ) ≤ 1 - q)
        have := mul_le_mul_of_nonneg_left hFb hq.le
        nlinarith
      calc _ ≤ ((1 - q + q * E) * FU) * ((1 - p) * μU) :=
            mul_le_mul hb (mul_le_mul_of_nonneg_left hμ0 (by linarith))
              (by nlinarith) (by nlinarith)
        _ = (FU * μU) * ((1 - q + q * E) * (1 - p)) := by ring
        _ ≤ 1 := by
          rw [hkey]; nlinarith [mul_nonneg hFU0 hμUpos.le]

/-- Jensen: `𝔼 d(X, A) · log E ≤ log(1/a)`. -/
theorem Ep_dist_le {p q : ℝ} (hq : 0 < q) (hqp : q < p) (hp : p < 1)
    (s : Finset ι) (A : Finset ι → Prop) [DecidablePred A] (hA : ∃ S ⊆ s, A S) :
    Ep (fun _ => q) s (fun X => (distTo s A X : ℝ)) * Real.log (baseE p q) ≤
      - Real.log (Ep (fun _ => p) s (fun t => if A t then 1 else 0)) := by
  have hE1 := one_lt_baseE hq hqp hp
  have hq1 : q < 1 := hqp.trans hp
  have hp0 : 0 < p := hq.trans hqp
  set a := Ep (fun _ => p) s (fun t => if A t then 1 else 0)
  have ha := Ep_ind_pos hp0 hp hA
  have hmain := Ep_pow_dist_mul_le hq hqp hp s A hA
  -- Jensen for `exp`
  have hw0 : ∀ t ∈ s.powerset, 0 ≤ (∏ i ∈ t, (fun _ => q) i) * ∏ i ∈ s \ t, (1 - (fun _ => q) i) :=
    fun t ht => weight_nonneg (fun _ _ => ⟨hq.le, hq1.le⟩) (Finset.mem_powerset.1 ht)
  have hw1 : ∑ t ∈ s.powerset, (∏ i ∈ t, (fun _ => q) i) * ∏ i ∈ s \ t, (1 - (fun _ => q) i)
      = 1 := by
    have := Ep_one (fun _ => q) s; unfold Ep at this; simpa using this
  have hJ := (convexOn_exp).map_sum_le hw0 hw1
    (p := fun t => (distTo s A t : ℝ) * Real.log (baseE p q))
    (fun _ _ => Set.mem_univ _)
  have hlhs : ∑ t ∈ s.powerset, ((∏ i ∈ t, (fun _ => q) i) * ∏ i ∈ s \ t, (1 - (fun _ => q) i)) •
      ((distTo s A t : ℝ) * Real.log (baseE p q)) =
      Ep (fun _ => q) s (fun X => (distTo s A X : ℝ)) * Real.log (baseE p q) := by
    unfold Ep; rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun t _ => by rw [smul_eq_mul]; ring
  have hrhs : ∑ t ∈ s.powerset, ((∏ i ∈ t, (fun _ => q) i) * ∏ i ∈ s \ t, (1 - (fun _ => q) i)) •
      Real.exp ((distTo s A t : ℝ) * Real.log (baseE p q)) =
      Ep (fun _ => q) s (fun X => baseE p q ^ distTo s A X) := by
    unfold Ep
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [smul_eq_mul, mul_comm (distTo s A t : ℝ), Real.exp_mul, Real.exp_log (by linarith)]
    norm_cast
  rw [hlhs, hrhs] at hJ
  have h2 : Ep (fun _ => q) s (fun X => baseE p q ^ distTo s A X) ≤ a⁻¹ := by
    rw [← one_div, le_div_iff₀ ha]; exact hmain
  have h3 := hJ.trans h2
  have := Real.log_le_log (Real.exp_pos _) h3
  rw [Real.log_exp, Real.log_inv] at this
  exact this

end DigitSums.H1.TypeI
