import Mathlib

/-!
# Q12910: `thm:k3-dual-axis`, algebraic part (Paper 4 App. M).
`Ek`, `Ck` verbatim from `H4P.SpecD5` (AppM.lean); `betaK'` is `betaK` with `eta1 b γ` replaced by a real `η`
(so the file needs no import of the project tree; the gate instantiates `η := eta1 b γ`, with `0 ≤ eta1`
from `Q12909` `eta1_nonneg`).
Proved: `β_k < 1 ↔ η < 1/C_k` (for `0 ≤ η`), `C_k ≤ C_k^BDG`, equality at k=3 and k≥7, `C_k` pos.
NOT proved here: the analytic bound itself and the "in particular" claim (η₁ ≪ loglog b / log b).
-/
namespace H4P.SpecD5.K3Alg

def Ek (k : ℕ) : ℕ := min (2 ^ (k - 1)) (2 * (k - 1) * (k - 2))
def Ck (k : ℕ) : ℕ := 2 * (2 * (k - 1) ^ 2 + (k - 2) * Ek k)

noncomputable def betaK' (k : ℕ) (η : ℝ) : ℝ :=
  ((k : ℝ) - 1) * (1 + 2 * η * (2 * ((k : ℝ) - 1) + Ek k)) / ((k : ℝ) + 2 * (Ek k : ℝ) * η)

theorem Ck_cast (k : ℕ) (hk : 3 ≤ k) :
    (Ck k : ℝ) = 2 * (2 * ((k : ℝ) - 1) ^ 2 + ((k : ℝ) - 2) * (Ek k : ℝ)) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
  have h1 : j + 3 - 1 = j + 2 := by omega
  have h2 : j + 3 - 2 = j + 1 := by omega
  simp only [Ck, h1, h2]
  push_cast
  ring

theorem Ck_pos (k : ℕ) (hk : 3 ≤ k) : 0 < (Ck k : ℝ) := by
  rw [Ck_cast k hk]
  have : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have : (0 : ℝ) ≤ Ek k := Nat.cast_nonneg _
  nlinarith

theorem betaK'_lt_one_iff (k : ℕ) (hk : 3 ≤ k) (η : ℝ) (hη : 0 ≤ η) :
    betaK' k η < 1 ↔ η < 1 / (Ck k : ℝ) := by
  have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hE : (0 : ℝ) ≤ Ek k := Nat.cast_nonneg _
  have hden : 0 < (k : ℝ) + 2 * (Ek k : ℝ) * η := by nlinarith [mul_nonneg hE hη]
  have hC := Ck_pos k hk
  unfold betaK'
  rw [div_lt_one hden, lt_div_iff₀ hC, Ck_cast k hk]
  constructor <;> intro h <;> nlinarith

theorem betaK'_pos (k : ℕ) (hk : 3 ≤ k) (η : ℝ) (hη : 0 ≤ η) : 0 < betaK' k η := by
  have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hE : (0 : ℝ) ≤ Ek k := Nat.cast_nonneg _
  have hden : 0 < (k : ℝ) + 2 * (Ek k : ℝ) * η := by nlinarith [mul_nonneg hE hη]
  unfold betaK'
  apply div_pos _ hden
  apply mul_pos (by linarith)
  have : 0 ≤ 2 * η * (2 * ((k : ℝ) - 1) + Ek k) := by
    apply mul_nonneg (by linarith); linarith
  linarith

/-- `C_k^BDG = 4(k-1)(k²-3k+3)`. -/
def CkBDG (k : ℕ) : ℕ := 4 * (k - 1) * (k ^ 2 - 3 * k + 3)

theorem Ek_le_quad (k : ℕ) : Ek k ≤ 2 * (k - 1) * (k - 2) := min_le_right _ _

theorem Ck_le_BDG (k : ℕ) (hk : 3 ≤ k) : Ck k ≤ CkBDG k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
  have h := Ek_le_quad (j + 3)
  have h1 : j + 3 - 1 = j + 2 := by omega
  have h2 : j + 3 - 2 = j + 1 := by omega
  have h3 : (j + 3) ^ 2 - 3 * (j + 3) + 3 = j ^ 2 + 3 * j + 3 := by
    have : (j + 3) ^ 2 = (j ^ 2 + 3 * j) + 3 * (j + 3) := by ring
    omega
  simp only [h1, h2] at h
  simp only [Ck, CkBDG, h1, h2, h3]
  calc 2 * (2 * (j + 2) ^ 2 + (j + 1) * Ek (j + 3))
      ≤ 2 * (2 * (j + 2) ^ 2 + (j + 1) * (2 * (j + 2) * (j + 1))) := by gcongr
    _ = 4 * (j + 2) * (j ^ 2 + 3 * j + 3) := by ring

theorem Ck_eq_BDG_three : Ck 3 = CkBDG 3 := by decide

theorem Ck_eq_BDG_of_ge7 (k : ℕ) (hk : 7 ≤ k) : Ck k = CkBDG k := by
  have aux : ∀ n : ℕ, 2 * (n + 6) * (n + 5) ≤ 2 ^ (n + 6) := by
    intro n
    induction n with
    | zero => decide
    | succ m ih =>
      have : 2 ^ (m + 1 + 6) = 2 * 2 ^ (m + 6) := by ring
      rw [this]; nlinarith
  have hlt : 2 * (k - 1) * (k - 2) ≤ 2 ^ (k - 1) := by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 7 := ⟨k - 7, by omega⟩
    have e3 : j + 7 - 1 = j + 6 := by omega
    have e4 : j + 7 - 2 = j + 5 := by omega
    rw [e3, e4]
    exact aux j
  have hE : Ek k = 2 * (k - 1) * (k - 2) := min_eq_right hlt
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
  have h1 : j + 3 - 1 = j + 2 := by omega
  have h2 : j + 3 - 2 = j + 1 := by omega
  have h3 : (j + 3) ^ 2 - 3 * (j + 3) + 3 = j ^ 2 + 3 * j + 3 := by
    have : (j + 3) ^ 2 = (j ^ 2 + 3 * j) + 3 * (j + 3) := by ring
    omega
  simp only [h1, h2] at hE
  simp only [Ck, CkBDG, hE, h1, h2, h3]
  ring

#print axioms betaK'_lt_one_iff
#print axioms Ck_le_BDG
#print axioms Ck_eq_BDG_of_ge7
#print axioms betaK'_pos

end H4P.SpecD5.K3Alg
