/-
  ReadB/Corollary.lean — cor:readb from thm:main (paper l.66–68), with the same constant.
-/
import ReadB.Spec

open Finset

namespace ReadB

/-- A list of literals has length equal to the sum over variables of the number of its
literals on that variable. -/
theorem length_eq_sum_countP {N : ℕ} (L : List (Lit N)) :
    L.length = ∑ i : Fin N, L.countP (fun l => l.var = i) := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.length_cons, List.countP_cons, ih, Finset.sum_add_distrib]
    congr 1
    simp

/-- An accepting path is consistent (paper l.50). -/
theorem BP.AcceptingPath.consistent {N : ℕ} {B : BP N} {x : Word N}
    {w : List (Edge N B.m)} (h : B.AcceptingPath x w) : Consistent w := by
  intro l hl l' hl' hv
  have h1 := h.2 l hl
  have h2 := h.2 l' hl'
  unfold Lit.holds at h1 h2
  rw [← h1, ← h2, hv]

/-- In a semantic read-`b` program an accepting path has cost at most `b N`. -/
theorem BP.SemanticReadB.cost_le {N b : ℕ} {B : BP N} (hB : B.SemanticReadB b)
    {x : Word N} {w : List (Edge N B.m)} (h : B.AcceptingPath x w) : cost w ≤ b * N := by
  unfold cost
  rw [length_eq_sum_countP]
  calc ∑ i : Fin N, (lits w).countP (fun l => l.var = i)
      ≤ ∑ _i : Fin N, b := Finset.sum_le_sum fun i _ => hB w h.1 h.consistent i
    _ = b * N := by simp [mul_comm]

/-- **cor:readb from thm:main**, with `c_b` the constant of thm:main at `C = b`. -/
theorem readb_of_main {P : List Bool → Prop} (hmain : MainStatement P) :
    ReadBStatement P := by
  intro b hb
  obtain ⟨c, hc, N₀, hN⟩ := hmain (b : ℝ) (by exact_mod_cast hb)
  refine ⟨c, hc, N₀, fun N hN₀ B hB hacc => hN N hN₀ B hacc ?_⟩
  intro x hx
  obtain ⟨w, hw⟩ := (hacc x).2 hx
  refine ⟨w, hw, ?_⟩
  exact_mod_cast hB.cost_le hw

end ReadB
