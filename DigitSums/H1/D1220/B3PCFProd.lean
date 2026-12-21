import DigitSums.H1.D1220.B3SubcaseBCore

/-!
# D1220 / (b3): PCF-4, product of trigonometric sums (Paper 1 Step 2, "multiplying out")

A trigonometric sum is a list `Θ` of (coefficient, frequency); `evalT Θ x = Σ c e(θ x)`.
`prodT A B` is the product expansion: `evalT (prodT A B) = evalT A * evalT B`,
mass `‖prodT A B‖₁ = ‖A‖₁‖B‖₁`, frequencies `θ_a + θ_b`.  `prodList` multiplies a list of factors.
-/

namespace D1220.B3

noncomputable def evalT (Θ : List (ℂ × ℝ)) (x : ℝ) : ℂ := (Θ.map fun p => p.1 * ep (p.2 * x)).sum
noncomputable def massT (Θ : List (ℂ × ℝ)) : ℝ := (Θ.map fun p => ‖p.1‖).sum

def prodT (A B : List (ℂ × ℝ)) : List (ℂ × ℝ) :=
  A.flatMap fun a => B.map fun b => (a.1 * b.1, a.2 + b.2)

def prodList : List (List (ℂ × ℝ)) → List (ℂ × ℝ)
  | [] => [(1, 0)]
  | A :: As => prodT A (prodList As)

theorem evalT_nil (x : ℝ) : evalT [] x = 0 := by simp [evalT]
theorem evalT_append (A B : List (ℂ × ℝ)) (x : ℝ) : evalT (A ++ B) x = evalT A x + evalT B x := by
  simp [evalT, List.map_append, List.sum_append]
theorem massT_append (A B : List (ℂ × ℝ)) : massT (A ++ B) = massT A + massT B := by
  simp [massT, List.map_append, List.sum_append]

theorem evalT_cons (c : ℂ × ℝ) (L : List (ℂ × ℝ)) (x : ℝ) :
    evalT (c :: L) x = c.1 * ep (c.2 * x) + evalT L x := by simp [evalT]
theorem massT_cons (c : ℂ × ℝ) (L : List (ℂ × ℝ)) : massT (c :: L) = ‖c.1‖ + massT L := by
  simp [massT]

theorem evalT_shift (a : ℂ × ℝ) (B : List (ℂ × ℝ)) (x : ℝ) :
    evalT (B.map fun b => (a.1 * b.1, a.2 + b.2)) x = a.1 * ep (a.2 * x) * evalT B x := by
  induction B with
  | nil => simp [evalT]
  | cons b B ih =>
    rw [List.map_cons, evalT_cons, evalT_cons, ih,
      show (a.2 + b.2) * x = a.2 * x + b.2 * x by ring, ep_add]
    ring

theorem massT_shift (a : ℂ × ℝ) (B : List (ℂ × ℝ)) :
    massT (B.map fun b => (a.1 * b.1, a.2 + b.2)) = ‖a.1‖ * massT B := by
  induction B with
  | nil => simp [massT]
  | cons b B ih =>
    rw [List.map_cons, massT_cons, massT_cons, ih, norm_mul]; ring

theorem prodT_cons (a : ℂ × ℝ) (A B : List (ℂ × ℝ)) :
    prodT (a :: A) B = (B.map fun b => (a.1 * b.1, a.2 + b.2)) ++ prodT A B := by
  simp [prodT]

theorem evalT_prodT (A B : List (ℂ × ℝ)) (x : ℝ) : evalT (prodT A B) x = evalT A x * evalT B x := by
  induction A with
  | nil => simp [prodT, evalT]
  | cons a A ih =>
    rw [prodT_cons, evalT_append, ih, evalT_shift, evalT_cons]; ring

theorem massT_prodT (A B : List (ℂ × ℝ)) : massT (prodT A B) = massT A * massT B := by
  induction A with
  | nil => simp [prodT, massT]
  | cons a A ih =>
    rw [prodT_cons, massT_append, ih, massT_shift, massT_cons]; ring

theorem evalT_prodList (L : List (List (ℂ × ℝ))) (x : ℝ) :
    evalT (prodList L) x = (L.map fun A => evalT A x).prod := by
  induction L with
  | nil => simp [prodList, evalT, ep]
  | cons A L ih => simp only [prodList, evalT_prodT, ih, List.map_cons, List.prod_cons]

theorem massT_prodList (L : List (List (ℂ × ℝ))) :
    massT (prodList L) = (L.map massT).prod := by
  induction L with
  | nil => simp [prodList, massT]
  | cons A L ih => simp only [prodList, massT_prodT, ih, List.map_cons, List.prod_cons]

/-- Frequencies of `prodList L`: sums of one frequency from each factor. -/
theorem freq_prodT (A B : List (ℂ × ℝ)) (p : ℂ × ℝ) (hp : p ∈ prodT A B) :
    ∃ a ∈ A, ∃ b ∈ B, p.2 = a.2 + b.2 := by
  simp only [prodT, List.mem_flatMap, List.mem_map] at hp
  obtain ⟨a, ha, b, hb, rfl⟩ := hp
  exact ⟨a, ha, b, hb, rfl⟩

end D1220.B3
