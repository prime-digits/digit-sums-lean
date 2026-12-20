/-
  ReadB/Language.lean — paper §9: the marking predicate (statement of lem:mark), translation
  invariance of rectangles, and the inputs 𝒴 (template words) on which 𝒫 is the marking
  predicate of the exclusive-or of the blocks.
-/
import ReadB.Encode
import ReadB.Restrict

open Polynomial Finset

namespace ReadB

/-- `ξ ∈ Mark`: the first `β` coefficients of `∑_{i<D²} a_i ξ^i mod g` vanish, where
`g = y^n + (bits gb)` and `a_i = bits (ab i)` (paper lem:mark, with the field elements and the
modulus given by their coefficient vectors). -/
noncomputable def markPred (n β D : ℕ) (gb : Word n) (ab : ℕ → Word n) (ξ : Word n) : Prop :=
  ∀ j < β, ((∑ i ∈ range (D ^ 2), bitsPoly (List.ofFn (ab i)) * bitsPoly (List.ofFn ξ) ^ i)
      %ₘ (X ^ n + bitsPoly (List.ofFn gb))).coeff j = 0

open Classical in
/-- **lem:mark** (statement only; the form used by the proof of thm:main).  For `λ ∈ (0,1)` and
an integer `D > 8/λ`, for all large `n`, with `β = ⌊λn⌋`, there are `g` and `a_0,…,a_{D²-1}` such
that `Mark` has at least `2^{n-β-1}` elements and contains no rectangle of leg size `≥ D`. -/
def MarkStatement : Prop :=
  ∀ lam : ℝ, 0 < lam → lam < 1 → ∀ D : ℕ, 8 / lam < D → ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∃ (gb : Word n) (ab : ℕ → Word n),
      (2 : ℝ) ^ n / 2 ^ (⌊lam * n⌋₊ + 1)
          ≤ ((univ : Finset (Word n)).filter (markPred n ⌊lam * n⌋₊ D gb ab)).card ∧
      ¬ HasRect {ξ | markPred n ⌊lam * n⌋₊ D gb ab ξ} D

/-- Coordinatewise exclusive-or with a fixed word. -/
def wxor {n : ℕ} (y c : Word n) : Word n := fun j => xor (y j) (c j)

theorem wxor_wxor {n : ℕ} (y c : Word n) : wxor (wxor y c) c = y := by
  funext j; simp [wxor]

/-- Adding a fixed word maps rectangles to rectangles with the same leg size (paper §2.1). -/
theorem HasRect.of_wxor {n : ℕ} {P : Word n → Prop} (c : Word n) {D : ℝ}
    (h : HasRect {y | P (wxor y c)} D) : HasRect {ξ | P ξ} D := by
  classical
  obtain ⟨A, B, ξ, Y, Z, hAB, hA, hB, hY, hZ, hS⟩ := h
  let fA : (A → Bool) → (A → Bool) := fun y a => xor (y a) (c a)
  let fB : (B → Bool) → (B → Bool) := fun z b => xor (z b) (c b)
  have iA : Function.Injective fA := fun y y' h => by
    funext a; have := congrFun h a; simpa [fA] using this
  have iB : Function.Injective fB := fun z z' h => by
    funext b; have := congrFun h b; simpa [fB] using this
  refine ⟨A, B, wxor ξ c, Y.image fA, Z.image fB, hAB, hA, hB, ?_, ?_, ?_⟩
  · rwa [card_image_of_injective _ iA]
  · rwa [card_image_of_injective _ iB]
  · intro y' hy' z' hz'
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hy'
    obtain ⟨z, hz, rfl⟩ := mem_image.1 hz'
    have := hS y hy z hz
    simp only [Set.mem_setOf_eq] at this ⊢
    convert this using 1
    funext i
    simp only [rectWord, wxor, fA, fB]
    split_ifs <;> rfl

/-! ### Template inputs -/

/-- Extend a word by `false`. -/
def ext {n : ℕ} (w : Word n) : ℕ → Bool := fun j => if h : j < n then w ⟨j, h⟩ else false

/-- The input of length `N` with header `(D, β)`, modulus bits `gb`, coefficient bits `ab`,
blocks `b 0, …, b (s-1)` (`s = D²+1`) and ignored bits `0`. -/
def tmpl (N ℓ n D β : ℕ) (gb : Word n) (ab : ℕ → Word n) (b : ℕ → Word n) : Word N := fun v =>
  if (v : ℕ) < ℓ then D.testBit (ℓ - 1 - v)
  else if (v : ℕ) < 2 * ℓ then β.testBit (ℓ - 1 - (v - ℓ))
  else if (v : ℕ) < 2 * ℓ + n then ext gb (v - 2 * ℓ)
  else if (v : ℕ) < 2 * ℓ + n + D ^ 2 * n then
    ext (ab ((v - 2 * ℓ - n) / n)) ((v - 2 * ℓ - n) % n)
  else if (v : ℕ) < 2 * ℓ + n + D ^ 2 * n + (D ^ 2 + 1) * n then
    ext (b ((v - 2 * ℓ - n - D ^ 2 * n) / n)) ((v - 2 * ℓ - n - D ^ 2 * n) % n)
  else false

theorem xorBlocks_congr {n s : ℕ} {f g : ℕ → List Bool} (h : ∀ p < s, f p = g p) :
    xorBlocks n s f = xorBlocks n s g := by
  unfold xorBlocks
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_append, ih (fun p hp => h p (by omega))]
    simp [h s (by omega)]

theorem div_mod_block {n i j : ℕ} (hj : j < n) : (i * n + j) / n = i ∧ (i * n + j) % n = j := by
  have hn : 0 < n := by omega
  constructor
  · rw [mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt hj, add_zero]
  · rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]

/-- On template inputs, `𝒫` is the marking predicate of the exclusive-or of the blocks. -/
theorem InP_tmpl {N ℓ n D β : ℕ} (gb : Word n) (ab : ℕ → Word n) (b : ℕ → Word n)
    (hℓ : ℓ = Nat.clog 2 (N + 1)) (hn : n = (N - 2 * ℓ) / (2 * (D ^ 2 + 1)))
    (hD2 : 2 ≤ D) (hDℓ : D < 2 ^ ℓ) (hβℓ : β < 2 ^ ℓ) (hN : 2 * ℓ ≤ N) (hn1 : 1 ≤ n)
    (hβ1 : 1 ≤ β) (hβn : β ≤ n) :
    InP (List.ofFn (tmpl N ℓ n D β gb ab b)) ↔ markPred n β D gb ab (bxor b (D ^ 2 + 1)) := by
  set x := tmpl N ℓ n D β gb ab b with hx
  have htot : 2 * ℓ + n + D ^ 2 * n + (D ^ 2 + 1) * n ≤ N := by
    have := Nat.div_mul_le_self (N - 2 * ℓ) (2 * (D ^ 2 + 1))
    rw [← hn] at this
    have e : n * (2 * (D ^ 2 + 1)) = 2 * (D ^ 2 * n) + 2 * n := by ring
    rw [e] at this
    have e2 : (D ^ 2 + 1) * n = D ^ 2 * n + n := by ring
    rw [e2]
    omega
  have hD2n : D ^ 2 * n + (D ^ 2 + 1) * n ≤ N := by omega
  -- header
  have h0 : seg (List.ofFn x) 0 ℓ = List.ofFn (fun j : Fin ℓ => D.testBit (ℓ - 1 - j)) := by
    rw [seg_ofFn _ _ _ (by omega)]
    congr 1; funext j
    simp [hx, tmpl, j.2]
  have h1 : seg (List.ofFn x) ℓ ℓ = List.ofFn (fun j : Fin ℓ => β.testBit (ℓ - 1 - j)) := by
    rw [seg_ofFn _ _ _ (by omega)]
    congr 1; funext j
    simp only [hx, tmpl]
    rw [if_neg (by omega), if_pos (by omega)]
    congr 2; omega
  have hg : seg (List.ofFn x) (2 * ℓ) n = List.ofFn gb := by
    rw [seg_ofFn _ _ _ (by omega)]
    congr 1; funext j
    simp only [hx, tmpl]
    rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    simp [ext]
  have ha : ∀ i < D ^ 2, seg (List.ofFn x) (2 * ℓ + n + i * n) n = List.ofFn (ab i) := by
    intro i hi
    have him : (i + 1) * n ≤ D ^ 2 * n := Nat.mul_le_mul_right _ hi
    rw [seg_ofFn _ _ _ (by nlinarith)]
    congr 1; funext j
    simp only [hx, tmpl]
    have hj := j.2
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by nlinarith)]
    have e : 2 * ℓ + n + i * n + ↑j - 2 * ℓ - n = i * n + j := by omega
    rw [e, (div_mod_block hj).1, (div_mod_block hj).2]
    simp [ext]
  have hb : ∀ p < D ^ 2 + 1, seg (List.ofFn x) (2 * ℓ + n + D ^ 2 * n + p * n) n
      = List.ofFn (b p) := by
    intro p hp
    have hpm : (p + 1) * n ≤ (D ^ 2 + 1) * n := Nat.mul_le_mul_right _ hp
    rw [seg_ofFn _ _ _ (by nlinarith)]
    congr 1; funext j
    simp only [hx, tmpl]
    have hj := j.2
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by nlinarith),
      if_pos (by nlinarith)]
    have e : 2 * ℓ + n + D ^ 2 * n + p * n + ↑j - 2 * ℓ - n - D ^ 2 * n = p * n + j := by omega
    rw [e, (div_mod_block hj).1, (div_mod_block hj).2]
    simp [ext]
  have hDr : bitsNat (seg (List.ofFn x) 0 ℓ) = D := by rw [h0]; exact bitsNat_testBit ℓ D hDℓ
  have hβr : bitsNat (seg (List.ofFn x) ℓ ℓ) = β := by rw [h1]; exact bitsNat_testBit ℓ β hβℓ
  have hsum : ∀ ξ : (ZMod 2)[X],
      ∑ i ∈ range (D ^ 2), bitsPoly (seg (List.ofFn x) (2 * ℓ + n + i * n) n) * ξ ^ i
        = ∑ i ∈ range (D ^ 2), bitsPoly (List.ofFn (ab i)) * ξ ^ i := fun ξ =>
    sum_congr rfl fun i hi => by rw [ha i (mem_range.1 hi)]
  have hxor : xorBlocks n (D ^ 2 + 1) (fun p => seg (List.ofFn x) (2 * ℓ + n + D ^ 2 * n + p * n) n)
      = List.ofFn (bxor b (D ^ 2 + 1)) := by
    rw [xorBlocks_congr (g := fun p => List.ofFn (b p)) hb, xorBlocks_ofFn]
  unfold InP
  simp only [List.length_ofFn, ← hℓ, hDr, hβr, ← hn, hg, hsum, hxor]
  unfold markPred
  constructor
  · intro h; exact h.2.2.2.2.2
  · intro h; exact ⟨hD2, hN, hn1, hβ1, hβn, h⟩

end ReadB
