/-
  ReadB/Restrict.lean — restriction of a branching program by a substitution
  (paper §9, proof of thm:main: "restrict the program: delete each edge whose literal on a
  variable outside block p is false under φ, and make each such edge with a true literal
  unconditional").  A substitution sends each old variable to a new variable or a constant.
-/
import ReadB.Density

namespace ReadB

variable {N n : ℕ}

/-- Each of the `N` old variables becomes one of `n` new variables or a constant. -/
abbrev Subst (N n : ℕ) := Fin N → Fin n ⊕ Bool

/-- The old word obtained from a new word `y` under `σ`. -/
def Subst.apply (σ : Subst N n) (y : Word n) : Word N := fun v =>
  match σ v with
  | .inl j => y j
  | .inr c => c

/-- Restriction of one edge (`none` = deleted). -/
def restrictEdge {m : ℕ} (σ : Subst N n) (e : Edge N m) : Option (Edge n m) :=
  match e.lab with
  | none => some ⟨e.src, e.dst, none⟩
  | some l =>
    match σ l.var with
    | .inl j => some ⟨e.src, e.dst, some ⟨j, l.val⟩⟩
    | .inr c => if c = l.val then some ⟨e.src, e.dst, none⟩ else none

theorem restrictEdge_spec {m : ℕ} {σ : Subst N n} {e : Edge N m} {e' : Edge n m}
    (h : restrictEdge σ e = some e') :
    e'.src = e.src ∧ e'.dst = e.dst ∧
      (∀ l', e'.lab = some l' → ∃ l, e.lab = some l ∧ σ l.var = .inl l'.var ∧ l.val = l'.val) := by
  unfold restrictEdge at h
  rcases hl : e.lab with _ | l
  · rw [hl] at h; simp only [Option.some.injEq] at h; subst h; simp
  · rw [hl] at h
    simp only at h
    rcases hs : σ l.var with j | c
    · rw [hs] at h; simp only [Option.some.injEq] at h; subst h
      refine ⟨rfl, rfl, ?_⟩
      intro l' hl'
      simp only [Option.some.injEq] at hl'
      exact ⟨l, rfl, by rw [hs, ← hl'], by rw [← hl']⟩
    · rw [hs] at h
      simp only at h
      split_ifs at h with hc
      simp only [Option.some.injEq] at h; subst h; simp

/-- The restricted program (same vertices, source and sink). -/
def BP.restrict (B : BP N) (σ : Subst N n) : BP n where
  m := B.m
  edges := B.edges.filterMap (restrictEdge σ)
  source := B.source
  sink := B.sink
  acyclic := by
    -- lift a closed walk of the restriction to a closed walk of `B`
    have lift : ∀ (w' : List (Edge n B.m)) (u v : Fin B.m),
        IsWalk (B.edges.filterMap (restrictEdge σ)) u w' v →
        ∃ w : List (Edge N B.m), IsWalk B.edges u w v ∧ w.length = w'.length := by
      intro w'
      induction w' with
      | nil => intro u v h; exact ⟨[], h, rfl⟩
      | cons e' es ih =>
        intro u v h
        obtain ⟨hmem, hsrc, hrest⟩ := h
        obtain ⟨e, he, hee⟩ := List.mem_filterMap.1 hmem
        obtain ⟨h1, h2, -⟩ := restrictEdge_spec hee
        obtain ⟨w, hw, hlen⟩ := ih _ _ hrest
        exact ⟨e :: w, ⟨he, by rw [← h1, hsrc], by rw [← h2]; exact hw⟩, by simp [hlen]⟩
    intro u w' h
    obtain ⟨w, hw, hlen⟩ := lift w' u u h
    have := B.acyclic u w hw
    subst this
    exact List.length_eq_zero_iff.1 hlen.symm

theorem BP.restrict_size_le (B : BP N) (σ : Subst N n) : (B.restrict σ).size ≤ B.size := by
  unfold BP.size BP.restrict
  simp only
  have := List.length_filterMap_le (restrictEdge σ) B.edges
  omega

/-- Soundness transfer: an accepting path of the restriction for `y` lifts to an accepting
path of `B` for `σ.apply y`. -/
theorem BP.restrict_accepts {B : BP N} {σ : Subst N n} {y : Word n}
    (h : (B.restrict σ).Accepts y) : B.Accepts (σ.apply y) := by
  obtain ⟨w', hw', hlit⟩ := h
  have lift : ∀ (w' : List (Edge n B.m)) (u v : Fin B.m),
      IsWalk (B.edges.filterMap (restrictEdge σ)) u w' v → (∀ l ∈ lits w', l.holds y) →
      ∃ w : List (Edge N B.m), IsWalk B.edges u w v ∧ ∀ l ∈ lits w, l.holds (σ.apply y) := by
    intro w'
    induction w' with
    | nil => intro u v h _; exact ⟨[], h, by simp [lits]⟩
    | cons e' es ih =>
      intro u v h hl
      obtain ⟨hmem, hsrc, hrest⟩ := h
      obtain ⟨e, he, hee⟩ := List.mem_filterMap.1 hmem
      obtain ⟨h1, h2, h3⟩ := restrictEdge_spec hee
      obtain ⟨w, hw, hwl⟩ := ih _ _ hrest (fun l hl' => hl l (by
        simp only [lits, List.filterMap_cons] at hl' ⊢
        split <;> simp_all))
      refine ⟨e :: w, ⟨he, by rw [← h1, hsrc], by rw [← h2]; exact hw⟩, ?_⟩
      intro l hl'
      simp only [lits, List.filterMap_cons] at hl'
      rcases hlab : e.lab with _ | l₀
      · rw [hlab] at hl'; exact hwl l hl'
      · rw [hlab] at hl'
        rcases List.mem_cons.1 hl' with rfl | hl''
        · -- the literal of `e`
          unfold restrictEdge at hee
          rw [hlab] at hee
          simp only at hee
          rcases hs : σ l.var with j | c
          · rw [hs] at hee
            simp only [Option.some.injEq] at hee
            have : (⟨j, l.val⟩ : Lit n).holds y := hl _ (by
              simp only [lits, List.filterMap_cons, ← hee]; simp)
            simp only [Lit.holds, Subst.apply, hs] at this ⊢
            exact this
          · rw [hs] at hee
            simp only at hee
            split_ifs at hee with hc
            simp only [Lit.holds, Subst.apply, hs, hc]
        · exact hwl l hl''
  obtain ⟨w, hw, hwl⟩ := lift w' _ _ hw' hlit
  exact ⟨w, hw, hwl⟩

/-- Cost transfer: an accepting path of `B` for `σ.apply y` gives an accepting path of the
restriction for `y` whose cost is the number of tests of substituted variables. -/
theorem BP.restrict_path {B : BP N} {σ : Subst N n} {y : Word n} {w : List (Edge N B.m)}
    (h : B.AcceptingPath (σ.apply y) w) :
    ∃ w', (B.restrict σ).AcceptingPath y w' ∧
      cost w' ≤ (lits w).countP (fun l => (σ l.var).isLeft) := by
  have key : ∀ (w : List (Edge N B.m)) (u v : Fin B.m), IsWalk B.edges u w v →
      (∀ l ∈ lits w, l.holds (σ.apply y)) →
      ∃ w', IsWalk (B.edges.filterMap (restrictEdge σ)) u w' v ∧
        (∀ l ∈ lits w', l.holds y) ∧
        cost w' ≤ (lits w).countP (fun l => (σ l.var).isLeft) := by
    intro w
    induction w with
    | nil => intro u v h _; exact ⟨[], h, by simp [lits], by simp [cost, lits]⟩
    | cons e es ih =>
      intro u v h hl
      obtain ⟨hmem, hsrc, hrest⟩ := h
      have hl' : ∀ l ∈ lits es, l.holds (σ.apply y) := fun l hl' => hl l (by
        simp only [lits, List.filterMap_cons] at hl' ⊢; split <;> simp_all)
      obtain ⟨w', hw', hwl, hwc⟩ := ih _ _ hrest hl'
      rcases hlab : e.lab with _ | l
      · refine ⟨⟨e.src, e.dst, none⟩ :: w', ⟨List.mem_filterMap.2 ⟨e, hmem, by
            simp [restrictEdge, hlab]⟩, hsrc, hw'⟩, ?_, ?_⟩
        · intro l hl''; simp only [lits, List.filterMap_cons] at hl''; exact hwl l hl''
        · simp only [cost, lits, List.filterMap_cons, hlab] at hwc ⊢; exact hwc
      · have hx : l.holds (σ.apply y) := hl l (by simp [lits, List.filterMap_cons, hlab])
        rcases hs : σ l.var with j | c
        · refine ⟨⟨e.src, e.dst, some ⟨j, l.val⟩⟩ :: w', ⟨List.mem_filterMap.2 ⟨e, hmem, by
              simp [restrictEdge, hlab, hs]⟩, hsrc, hw'⟩, ?_, ?_⟩
          · intro l' hl''
            simp only [lits, List.filterMap_cons, List.mem_cons] at hl''
            rcases hl'' with rfl | hl''
            · simp only [Lit.holds, Subst.apply, hs] at hx ⊢; exact hx
            · exact hwl l' hl''
          · simp only [cost, lits, List.filterMap_cons, hlab, List.length_cons,
              List.countP_cons, hs, Sum.isLeft_inl, decide_true, if_true] at hwc ⊢
            omega
        · have hc : c = l.val := by
            simp only [Lit.holds, Subst.apply, hs] at hx; exact hx
          refine ⟨⟨e.src, e.dst, none⟩ :: w', ⟨List.mem_filterMap.2 ⟨e, hmem, by
              simp [restrictEdge, hlab, hs, hc]⟩, hsrc, hw'⟩, ?_, ?_⟩
          · intro l' hl''; simp only [lits, List.filterMap_cons] at hl''; exact hwl l' hl''
          · simp only [cost, lits, List.filterMap_cons, hlab, List.countP_cons, hs,
              Sum.isLeft_inr] at hwc ⊢
            omega
  obtain ⟨w', hw', hwl, hwc⟩ := key w _ _ h.1 h.2
  exact ⟨w', ⟨hw', hwl⟩, hwc⟩

end ReadB
