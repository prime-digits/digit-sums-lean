/-
  ReadB/Density.lean — paper §8 (sec:programs), branching-program half:
  thm:rect  ⟹  thm:density (BP half).

  Deviation in constants (allowed: the statement is existential in ε): we apply thm:rect
  with L = 2C instead of the paper's L = 8C, and ε = c/(k+3) instead of (2k+4)ε < c.
-/
import ReadB.Spec

open Finset

namespace ReadB

variable {n m : ℕ}

instance instFintypeLit : Fintype (Lit n) :=
  Fintype.ofEquiv (Fin n × Bool)
    { toFun := fun p => ⟨p.1, p.2⟩, invFun := fun l => (l.var, l.val),
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }

/-! ### Walks -/

theorem IsWalk.nil_iff {E : List (Edge n m)} {u v : Fin m} : IsWalk E u [] v ↔ u = v :=
  Iff.rfl

theorem IsWalk.append {E : List (Edge n m)} :
    ∀ {u v t : Fin m} {w₁ w₂ : List (Edge n m)},
      IsWalk E u w₁ v → IsWalk E v w₂ t → IsWalk E u (w₁ ++ w₂) t
  | _, _, _, [], _, h₁, h₂ => by
      have h : _ = _ := h₁
      subst h; simpa using h₂
  | _, _, _, _ :: _, _, h₁, h₂ => ⟨h₁.1, h₁.2.1, IsWalk.append h₁.2.2 h₂⟩

theorem IsWalk.split {E : List (Edge n m)} :
    ∀ {u t : Fin m} {w₁ w₂ : List (Edge n m)},
      IsWalk E u (w₁ ++ w₂) t → ∃ v, IsWalk E u w₁ v ∧ IsWalk E v w₂ t
  | u, _, [], _, h => ⟨u, rfl, h⟩
  | _, _, _ :: _, _, h =>
      let ⟨v, h₁, h₂⟩ := IsWalk.split h.2.2
      ⟨v, ⟨h.1, h.2.1, h₁⟩, h₂⟩

theorem IsWalk.flatMap_range {E : List (Edge n m)} (vs : ℕ → Fin m)
    (ws : ℕ → List (Edge n m)) :
    ∀ k : ℕ, (∀ j < k, IsWalk E (vs j) (ws j) (vs (j + 1))) →
      IsWalk E (vs 0) ((List.range k).flatMap ws) (vs k)
  | 0, _ => rfl
  | k + 1, h => by
      rw [List.range_succ, List.flatMap_append]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      exact IsWalk.append (IsWalk.flatMap_range vs ws k fun j hj => h j (by omega))
        (h k (by omega))

theorem IsWalk.of_flatMap_range {E : List (Edge n m)} (ws : ℕ → List (Edge n m)) :
    ∀ (k : ℕ) {u t : Fin m}, IsWalk E u ((List.range k).flatMap ws) t →
      ∃ vs : ℕ → Fin m, vs 0 = u ∧ vs k = t ∧ ∀ j < k, IsWalk E (vs j) (ws j) (vs (j + 1))
  | 0, u, t, h => ⟨fun _ => u, rfl, h, fun j hj => absurd hj (by omega)⟩
  | k + 1, u, t, h => by
      rw [List.range_succ, List.flatMap_append] at h
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at h
      obtain ⟨v, h₁, h₂⟩ := IsWalk.split h
      obtain ⟨vs, h0, hk, hj⟩ := IsWalk.of_flatMap_range ws k h₁
      refine ⟨fun j => if j ≤ k then vs j else t, by simp [h0], by simp, ?_⟩
      intro j hj'
      by_cases hjk : j < k
      · simp only [show j ≤ k by omega, show j + 1 ≤ k by omega, ite_true]
        exact hj j hjk
      · have : j = k := by omega
        subst this
        simp only [le_refl, ite_true, show ¬ j + 1 ≤ j by omega, ite_false, hk]
        exact h₂

/-! ### Cost and literals -/

theorem lits_append (a b : List (Edge n m)) : lits (a ++ b) = lits a ++ lits b :=
  List.filterMap_append

theorem cost_append (a b : List (Edge n m)) : cost (a ++ b) = cost a + cost b := by
  simp [cost, lits_append]

theorem mem_lits {w : List (Edge n m)} {l : Lit n} : l ∈ lits w ↔ ∃ e ∈ w, e.lab = some l :=
  List.mem_filterMap

/-- Peel off a prefix of cost `min q (cost w)`. -/
theorem exists_prefix_cost :
    ∀ (w : List (Edge n m)) (q : ℕ),
      ∃ w₁ w₂, w = w₁ ++ w₂ ∧ cost w₁ ≤ q ∧ cost w₂ = cost w - q
  | [], q => ⟨[], [], rfl, by simp [cost, lits], by simp [cost, lits]⟩
  | e :: es, 0 => ⟨[], e :: es, rfl, by simp [cost, lits], by simp⟩
  | e :: es, q + 1 => by
      cases hl : e.lab with
      | none =>
        obtain ⟨a, b, h, ha, hb⟩ := exists_prefix_cost es (q + 1)
        refine ⟨e :: a, b, by simp [h], ?_, ?_⟩
        · simpa [cost, lits, List.filterMap_cons, hl] using ha
        · simpa [cost, lits, List.filterMap_cons, hl] using hb
      | some l =>
        obtain ⟨a, b, h, ha, hb⟩ := exists_prefix_cost es q
        refine ⟨e :: a, b, by simp [h], ?_, ?_⟩
        · simp only [cost, lits, List.filterMap_cons, hl, List.length_cons] at ha ⊢
          omega
        · simp only [cost, lits, List.filterMap_cons, hl, List.length_cons] at hb ⊢
          omega

/-- Cut a list of cost `≤ (k+1) q` into `k+1` consecutive pieces of cost `≤ q`. -/
theorem exists_split (q : ℕ) :
    ∀ (k : ℕ) (w : List (Edge n m)), cost w ≤ (k + 1) * q →
      ∃ ws : ℕ → List (Edge n m), w = (List.range (k + 1)).flatMap ws ∧
        ∀ j < k + 1, cost (ws j) ≤ q
  | 0, w, h => ⟨fun _ => w, by simp, fun j _ => by simpa using h⟩
  | k + 1, w, h => by
      obtain ⟨w₁, w₂, hw, h₁, h₂⟩ := exists_prefix_cost w q
      obtain ⟨ws, hws, hc⟩ := exists_split q k w₂ (by
        have h' : cost w ≤ (k + 1) * q + q := by rw [← Nat.succ_mul]; exact h
        rw [h₂]; omega)
      refine ⟨fun j => if j = 0 then w₁ else ws (j - 1), ?_, ?_⟩
      · rw [hw, hws]
        conv_rhs => rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
        simp
      · intro j hj
        by_cases h0 : j = 0
        · simp [h0, h₁]
        · simp only [h0, ite_false]; exact hc (j - 1) (by omega)

/-! ### Segment DNFs and records -/

open Classical in
/-- Terms: literal sets of consistent walks `u → v` of cost `≤ q`. -/
noncomputable def segDNF (B : BP n) (q : ℕ) (u v : Fin B.m) : DNF n :=
  univ.filter fun t =>
    ∃ w, IsWalk B.edges u w v ∧ Consistent w ∧ cost w ≤ q ∧ (lits w).toFinset = t

/-- The `k` DNFs of a record `ρ = (v_0, …, v_k)`. -/
noncomputable def recDNF (B : BP n) (q : ℕ) {k : ℕ} (ρ : Fin (k + 1) → Fin B.m) :
    Fin k → DNF n :=
  fun j => segDNF B q (ρ j.castSucc) (ρ j.succ)

theorem segDNF_terms {B : BP n} {q : ℕ} {u v : Fin B.m} {t : Term n}
    (ht : t ∈ segDNF B q u v) : t.Consistent ∧ t.width ≤ q := by
  classical
  simp only [segDNF, mem_filter, mem_univ, true_and] at ht
  obtain ⟨w, -, hcons, hcost, rfl⟩ := ht
  refine ⟨fun l hl l' hl' hv => hcons l (List.mem_toFinset.1 hl) l' (List.mem_toFinset.1 hl') hv,
    ?_⟩
  unfold Term.width Term.tested
  calc ((lits w).toFinset.image Lit.var).card ≤ (lits w).toFinset.card := card_image_le
    _ ≤ (lits w).length := List.toFinset_card_le _
    _ ≤ q := hcost

/-- Literals all true at a word form a consistent list. -/
theorem consistent_of_holds {w : List (Edge n m)} {x : Word n}
    (h : ∀ l ∈ lits w, l.holds x) : Consistent w := by
  intro l hl l' hl' hv
  have h1 := h l hl
  have h2 := h l' hl'
  unfold Lit.holds at h1 h2
  rw [← h1, ← h2, hv]

/-- Soundness of the decomposition: a word in the intersection for a source-to-sink record
is accepted (concatenate the segments). -/
theorem accepts_of_mem_inter {B : BP n} {q k : ℕ} {ρ : Fin (k + 1) → Fin B.m}
    (h0 : ρ 0 = B.source) (hk : ρ (Fin.last k) = B.sink) {x : Word n}
    (hx : x ∈ inter (recDNF B q ρ)) : B.Accepts x := by
  classical
  simp only [inter, mem_filter, mem_univ, true_and] at hx
  -- choose a walk for each segment
  have hseg : ∀ j : Fin k, ∃ w, IsWalk B.edges (ρ j.castSucc) w (ρ j.succ) ∧
      ∀ l ∈ lits w, l.holds x := by
    intro j
    obtain ⟨t, ht, hsat⟩ := hx j
    simp only [recDNF, segDNF, mem_filter, mem_univ, true_and] at ht
    obtain ⟨w, hw, -, -, rfl⟩ := ht
    exact ⟨w, hw, fun l hl => hsat l (List.mem_toFinset.2 hl)⟩
  choose W hW using hseg
  let vs : ℕ → Fin B.m := fun i => ρ ⟨min i k, by omega⟩
  let ws : ℕ → List (Edge n B.m) := fun i => if h : i < k then W ⟨i, h⟩ else []
  have hchain := IsWalk.flatMap_range (E := B.edges) vs ws k (by
    intro j hj
    have e1 : vs j = ρ (⟨j, hj⟩ : Fin k).castSucc := by
      simp only [vs]; congr 1; ext; simp; omega
    have e2 : vs (j + 1) = ρ (⟨j, hj⟩ : Fin k).succ := by
      simp only [vs]; congr 1; ext; simp; omega
    simp only [ws, hj, dite_eq_left, e1, e2]
    exact (hW ⟨j, hj⟩).1)
  have hv0 : vs 0 = B.source := by
    rw [← h0]; simp only [vs]; congr 1
  have hvk : vs k = B.sink := by
    rw [← hk]; simp only [vs]; congr 1; ext; simp
  rw [hv0, hvk] at hchain
  refine ⟨_, hchain, ?_⟩
  intro l hl
  obtain ⟨e, he, hel⟩ := mem_lits.1 hl
  obtain ⟨j, hj, hej⟩ := List.mem_flatMap.1 he
  have hjk : j < k := List.mem_range.1 hj
  simp only [ws, hjk, dite_eq_left] at hej
  exact (hW ⟨j, hjk⟩).2 l (mem_lits.2 ⟨e, hej, hel⟩)

/-- Cover: a word with an accepting path of cost `≤ (k+1) q` lies in the intersection of
its own record. -/
theorem exists_record {B : BP n} {q k : ℕ} {x : Word n} {w : List (Edge n B.m)}
    (hw : B.AcceptingPath x w) (hc : cost w ≤ (k + 1) * q) :
    ∃ ρ : Fin (k + 1 + 1) → Fin B.m, ρ 0 = B.source ∧ ρ (Fin.last (k + 1)) = B.sink ∧
      x ∈ inter (recDNF B q ρ) := by
  classical
  obtain ⟨ws, rfl, hws⟩ := exists_split q k w hc
  obtain ⟨vs, h0, hk, hj⟩ := IsWalk.of_flatMap_range ws (k + 1) hw.1
  refine ⟨fun i => vs i, h0, hk, ?_⟩
  simp only [inter, mem_filter, mem_univ, true_and]
  intro j
  have hpiece : ∀ l ∈ lits (ws j), l.holds x := by
    intro l hl
    obtain ⟨e, he, hel⟩ := mem_lits.1 hl
    exact hw.2 l (mem_lits.2 ⟨e, List.mem_flatMap.2 ⟨j, List.mem_range.2 j.2, he⟩, hel⟩)
  refine ⟨(lits (ws j)).toFinset, ?_, fun l hl => hpiece l (List.mem_toFinset.1 hl)⟩
  simp only [recDNF, segDNF, mem_filter, mem_univ, true_and]
  refine ⟨ws j, ?_, consistent_of_holds hpiece, hws j j.2, rfl⟩
  simpa using hj j j.2

/-! ### Rectangles -/

theorem HasRect.mono {S T : Set (Word n)} {D D' : ℝ} (h : HasRect S D) (hST : S ⊆ T)
    (hD : D' ≤ D) : HasRect T D' := by
  obtain ⟨A, B, ξ, Y, Z, h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨A, B, ξ, Y, Z, h1, h2, h3, hD.trans h4, hD.trans h5,
    fun y hy z hz => hST (h6 y hy z hz)⟩

/-! ### The theorem -/

/-- **thm:rect ⟹ thm:density (branching-program half).** -/
theorem density_of_rect (hR : RectStatement) : DensityStatementBP := by
  classical
  intro C hC
  obtain ⟨k, hk2, c, hc, n₀, hrect⟩ := hR (2 * C) (by linarith)
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hkpos : (0 : ℝ) < (k' + 1 : ℕ) := by positivity
  set ε : ℝ := c / ((k' + 1 : ℕ) + 3) with hε
  have hεpos : 0 < ε := by positivity
  refine ⟨ε, hεpos, n₀ + k' + 2, ?_⟩
  intro n hn D hD hlogD f hf B hsound hsize
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hnk : ((k' + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast (show k' + 1 ≤ n by omega)
  set q : ℕ := ⌊2 * C * n / (k' + 1 : ℕ)⌋₊ with hq
  -- each record's intersection is small
  have hsmall : ∀ ρ : Fin (k' + 1 + 1) → Fin B.m, ρ 0 = B.source →
      ρ (Fin.last (k' + 1)) = B.sink →
      ((inter (recDNF B q ρ)).card : ℝ) < 2 ^ n * Real.exp (-(c * n)) := by
    intro ρ h0 hk
    by_contra hcon
    push Not at hcon
    have hterms : ∀ j, ∀ t ∈ recDNF B q ρ j,
        t.Consistent ∧ (t.width : ℝ) ≤ 2 * C * n / (k' + 1 : ℕ) := by
      intro j t ht
      obtain ⟨h1, h2⟩ := segDNF_terms ht
      refine ⟨h1, ?_⟩
      calc (t.width : ℝ) ≤ q := by exact_mod_cast h2
        _ ≤ _ := Nat.floor_le (by positivity)
    have hR' := hrect n (by omega) (recDNF B q ρ) hterms hcon
    apply hf
    refine hR'.mono ?_ ?_
    · intro x hx
      exact hsound x (accepts_of_mem_inter h0 hk hx)
    · calc (D : ℝ) = Real.exp (Real.log D) := by
            rw [Real.exp_log (by exact_mod_cast (show 0 < D by omega))]
        _ ≤ Real.exp (ε * n) := Real.exp_le_exp.2 hlogD
        _ ≤ Real.exp (c * n) := by
            apply Real.exp_le_exp.2
            apply mul_le_mul_of_nonneg_right _ hnpos.le
            rw [hε, div_le_iff₀ (by positivity)]
            nlinarith
  -- cost condition: C n ≤ (k'+1) q
  have hcostq : C * n ≤ ((k' + 1 : ℕ) : ℝ) * q := by
    have hy : 2 ≤ 2 * C * n / (k' + 1 : ℕ) := by
      rw [le_div_iff₀ hkpos]; nlinarith
    have hfl := Nat.lt_floor_add_one (2 * C * n / (k' + 1 : ℕ))
    rw [← hq] at hfl
    have : 2 * C * n / (k' + 1 : ℕ) / 2 ≤ q := by linarith
    calc C * n = ((k' + 1 : ℕ) : ℝ) * (2 * C * n / (k' + 1 : ℕ) / 2) := by
          field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left this hkpos.le
  -- cover
  set R := (univ : Finset (Fin (k' + 1 + 1) → Fin B.m)).filter
    (fun ρ => ρ 0 = B.source ∧ ρ (Fin.last (k' + 1)) = B.sink) with hR
  have hcover : (univ.filter fun x => ∃ w, B.AcceptingPath x w ∧ (cost w : ℝ) ≤ C * n) ⊆
      R.biUnion fun ρ => inter (recDNF B q ρ) := by
    intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx
    obtain ⟨w, hw, hcw⟩ := hx
    have : cost w ≤ (k' + 1) * q := by
      have : (cost w : ℝ) ≤ ((k' + 1 : ℕ) : ℝ) * q := hcw.trans hcostq
      exact_mod_cast this
    obtain ⟨ρ, h0, hk, hxρ⟩ := exists_record hw this
    exact mem_biUnion.2 ⟨ρ, by simp [hR, h0, hk], hxρ⟩
  have hm : (B.m : ℝ) ≤ Real.exp (ε * n) := by
    calc (B.m : ℝ) ≤ B.size := by exact_mod_cast Nat.le_add_right _ _
      _ ≤ _ := hsize
  have hRcard : (R.card : ℝ) ≤ Real.exp (ε * n) ^ (k' + 1 + 1) := by
    calc (R.card : ℝ) ≤ (univ : Finset (Fin (k' + 1 + 1) → Fin B.m)).card := by
          exact_mod_cast card_filter_le _ _
      _ = (B.m : ℝ) ^ (k' + 1 + 1) := by simp
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hm _
  calc (((univ : Finset (Word n)).filter
          (fun x => ∃ w, B.AcceptingPath x w ∧ (cost w : ℝ) ≤ C * n)).card : ℝ)
      ≤ ((R.biUnion fun ρ => inter (recDNF B q ρ)).card : ℝ) := by
        exact_mod_cast card_le_card hcover
    _ ≤ ∑ ρ ∈ R, ((inter (recDNF B q ρ)).card : ℝ) := by
        exact_mod_cast card_biUnion_le
    _ ≤ ∑ _ρ ∈ R, 2 ^ n * Real.exp (-(c * n)) := by
        apply sum_le_sum
        intro ρ hρ
        simp only [hR, mem_filter, mem_univ, true_and] at hρ
        exact (hsmall ρ hρ.1 hρ.2).le
    _ = R.card * (2 ^ n * Real.exp (-(c * n))) := by simp
    _ ≤ Real.exp (ε * n) ^ (k' + 1 + 1) * (2 ^ n * Real.exp (-(c * n))) :=
        mul_le_mul_of_nonneg_right hRcard (by positivity)
    _ = 2 ^ n * Real.exp (((k' + 1 + 1 : ℕ) : ℝ) * (ε * n) - c * n) := by
        rw [← Real.exp_nat_mul, sub_eq_add_neg, Real.exp_add]; ring
    _ < 2 ^ n * Real.exp (-(ε * n)) := by
        apply mul_lt_mul_of_pos_left _ (by positivity)
        apply Real.exp_lt_exp.2
        have hc' : c = ε * (((k' + 1 : ℕ) : ℝ) + 3) := by
          rw [hε]; field_simp
        rw [hc']
        push_cast
        nlinarith [mul_pos hεpos hnpos]

end ReadB
