import Mathlib
import DigitSums.H1.D1220.RQSpec
import DigitSums.H1.D1220.RQAssembly

/-!
# D1220 — `N_boxCS` proved (box / Gowers–Cauchy–Schwarz on `ℤ/Nℤ`)

* `box_cs_sum`: on any finite abelian group `G`, for 1-bounded `F₁,F₂,F₃`,
  `‖Σ_{y∈G³} f(y₁+y₂+y₃)F₁(y₂,y₃)F₂(y₁,y₃)F₃(y₁,y₂)‖⁸ ≤ |G|²⁰ Re Σ_{x,h} Π_ω C^{|ω|} f(x+ω·h)`
  (three Cauchy–Schwarz steps, each removing one `Fᵢ`, then `y'ᵢ = yᵢ + hᵢ`, `x = y₁+y₂+y₃`).
* `n_boxCS : N_boxCS` (transfer to the `range N`/`% N` encoding via `ZMod N`).
* `thm_real_quad_assembly'`: `thm_real_quad_assembly` with the `N_boxCS` hypothesis discharged.
-/

open scoped BigOperators ComplexConjugate
open Finset

namespace DigitSums.H1.D1220.RQ.BoxCS

/-! ### Generic Cauchy–Schwarz helpers -/

theorem cs_step {ι : Type*} [Fintype ι] (A B : ι → ℂ) (hA : ∀ i, ‖A i‖ ≤ 1) :
    ‖∑ i, A i * B i‖ ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i, ‖B i‖ ^ 2 := by
  have h1 : ‖∑ i, A i * B i‖ ≤ ∑ i, ‖B i‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hA i)
  have h2 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset ι)) (f := fun i => ‖B i‖)
  calc ‖∑ i, A i * B i‖ ^ 2 ≤ (∑ i, ‖B i‖) ^ 2 := by
        gcongr
    _ ≤ _ := by simpa using h2

theorem normSq_sum_eq {κ : Type*} [Fintype κ] (g : κ → ℂ) :
    (((‖∑ k, g k‖ ^ 2 : ℝ)) : ℂ) = ∑ k, ∑ k', g k * conj (g k') := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, Finset.sum_mul_sum]

theorem norm_mul_le_one {a b : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) : ‖a * b‖ ≤ 1 := by
  rw [norm_mul]; nlinarith [norm_nonneg a, norm_nonneg b]

theorem norm_conj_le_one {a : ℂ} (ha : ‖a‖ ≤ 1) : ‖conj a‖ ≤ 1 := by
  rwa [RCLike.norm_conj]

variable {α : Type*} [Fintype α]

theorem cs2 (A B : α → α → ℂ) (hA : ∀ a b, ‖A a b‖ ≤ 1) :
    ‖∑ a, ∑ b, A a b * B a b‖ ^ 2 ≤ (Fintype.card α : ℝ) ^ 2 * ∑ a, ∑ b, ‖B a b‖ ^ 2 := by
  have h := cs_step (fun x : α × α => A x.1 x.2) (fun x => B x.1 x.2) (fun x => hA _ _)
  have e1 : ∑ x : α × α, A x.1 x.2 * B x.1 x.2 = ∑ a, ∑ b, A a b * B a b :=
    Fintype.sum_prod_type' (fun a b => A a b * B a b)
  have e2 : ∑ x : α × α, ‖B x.1 x.2‖ ^ 2 = ∑ a, ∑ b, ‖B a b‖ ^ 2 :=
    Fintype.sum_prod_type' (fun a b => ‖B a b‖ ^ 2)
  rw [e1, e2, Fintype.card_prod] at h
  rw [sq (Fintype.card α : ℝ)]; exact_mod_cast h

theorem cs3 (A B : α → α → α → ℂ) (hA : ∀ a b c, ‖A a b c‖ ≤ 1) :
    ‖∑ a, ∑ b, ∑ c, A a b c * B a b c‖ ^ 2 ≤
      (Fintype.card α : ℝ) ^ 3 * ∑ a, ∑ b, ∑ c, ‖B a b c‖ ^ 2 := by
  have h := cs_step (fun x : α × α × α => A x.1 x.2.1 x.2.2) (fun x => B x.1 x.2.1 x.2.2)
    (fun x => hA _ _ _)
  have e1 : ∑ x : α × α × α, A x.1 x.2.1 x.2.2 * B x.1 x.2.1 x.2.2 =
      ∑ a, ∑ b, ∑ c, A a b c * B a b c :=
    (Fintype.sum_prod_type' (fun a (p : α × α) => A a p.1 p.2 * B a p.1 p.2)).trans
      (Finset.sum_congr rfl fun a _ => Fintype.sum_prod_type' (fun b c => A a b c * B a b c))
  have e2 : ∑ x : α × α × α, ‖B x.1 x.2.1 x.2.2‖ ^ 2 = ∑ a, ∑ b, ∑ c, ‖B a b c‖ ^ 2 :=
    (Fintype.sum_prod_type' (fun a (p : α × α) => ‖B a p.1 p.2‖ ^ 2)).trans
      (Finset.sum_congr rfl fun a _ => Fintype.sum_prod_type' (fun b c => ‖B a b c‖ ^ 2))
  rw [e1, e2, Fintype.card_prod, Fintype.card_prod] at h
  have : (Fintype.card α : ℝ) ^ 3 = (Fintype.card α : ℝ) * ((Fintype.card α : ℝ) * (Fintype.card α : ℝ)) := by ring
  rw [this]; exact_mod_cast h

theorem cs4 (A B : α → α → α → α → ℂ) (hA : ∀ a b c d, ‖A a b c d‖ ≤ 1) :
    ‖∑ a, ∑ b, ∑ c, ∑ d, A a b c d * B a b c d‖ ^ 2 ≤
      (Fintype.card α : ℝ) ^ 4 * ∑ a, ∑ b, ∑ c, ∑ d, ‖B a b c d‖ ^ 2 := by
  have h := cs_step (fun x : α × α × α × α => A x.1 x.2.1 x.2.2.1 x.2.2.2)
    (fun x => B x.1 x.2.1 x.2.2.1 x.2.2.2) (fun x => hA _ _ _ _)
  have e1 : ∑ x : α × α × α × α, A x.1 x.2.1 x.2.2.1 x.2.2.2 * B x.1 x.2.1 x.2.2.1 x.2.2.2 =
      ∑ a, ∑ b, ∑ c, ∑ d, A a b c d * B a b c d :=
    (Fintype.sum_prod_type' (fun a (p : α × α × α) =>
        A a p.1 p.2.1 p.2.2 * B a p.1 p.2.1 p.2.2)).trans
      (Finset.sum_congr rfl fun a _ =>
        (Fintype.sum_prod_type' (fun b (p : α × α) => A a b p.1 p.2 * B a b p.1 p.2)).trans
          (Finset.sum_congr rfl fun b _ =>
            Fintype.sum_prod_type' (fun c d => A a b c d * B a b c d)))
  have e2 : ∑ x : α × α × α × α, ‖B x.1 x.2.1 x.2.2.1 x.2.2.2‖ ^ 2 =
      ∑ a, ∑ b, ∑ c, ∑ d, ‖B a b c d‖ ^ 2 :=
    (Fintype.sum_prod_type' (fun a (p : α × α × α) => ‖B a p.1 p.2.1 p.2.2‖ ^ 2)).trans
      (Finset.sum_congr rfl fun a _ =>
        (Fintype.sum_prod_type' (fun b (p : α × α) => ‖B a b p.1 p.2‖ ^ 2)).trans
          (Finset.sum_congr rfl fun b _ =>
            Fintype.sum_prod_type' (fun c d => ‖B a b c d‖ ^ 2)))
  rw [e1, e2, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod] at h
  have : (Fintype.card α : ℝ) ^ 4 = (Fintype.card α : ℝ) * ((Fintype.card α : ℝ) *
      ((Fintype.card α : ℝ) * (Fintype.card α : ℝ))) := by ring
  rw [this]; exact_mod_cast h

theorem reorder3 (φ : α → α → α → ℂ) :
    ∑ a, ∑ b, ∑ c, φ a b c = ∑ b, ∑ c, ∑ a, φ a b c :=
  calc ∑ a, ∑ b, ∑ c, φ a b c = ∑ b, ∑ a, ∑ c, φ a b c := Finset.sum_comm
    _ = ∑ b, ∑ c, ∑ a, φ a b c := Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem reorder4 (φ : α → α → α → α → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, φ a b c d = ∑ c, ∑ d, ∑ b, ∑ a, φ a b c d :=
  calc ∑ a, ∑ b, ∑ c, ∑ d, φ a b c d = ∑ b, ∑ a, ∑ c, ∑ d, φ a b c d := Finset.sum_comm
    _ = ∑ b, ∑ c, ∑ d, ∑ a, φ a b c d :=
        Finset.sum_congr rfl fun b _ => reorder3 (fun a c d => φ a b c d)
    _ = ∑ c, ∑ b, ∑ d, ∑ a, φ a b c d := Finset.sum_comm
    _ = ∑ c, ∑ d, ∑ b, ∑ a, φ a b c d := Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem reorder6 (φ : α → α → α → α → α → α → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ f, φ a b c d e f =
      ∑ a, ∑ c, ∑ e, ∑ b, ∑ d, ∑ f, φ a b c d e f :=
  Finset.sum_congr rfl fun a _ =>
    (Finset.sum_comm).trans (Finset.sum_congr rfl fun c _ =>
      (reorder3 (fun e b d => ∑ f, φ a b c d e f)).symm)

theorem shift_sum {G : Type*} [AddCommGroup G] [Fintype G] (φ : G → ℂ) (a : G) :
    ∑ y, φ y = ∑ h, φ (a + h) :=
  (Fintype.sum_equiv (Equiv.addLeft a) (fun h => φ (a + h)) φ (fun _ => rfl)).symm

/-! ### Box Cauchy–Schwarz on a finite abelian group -/

section Box
variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- The Gowers `U³` integrand (same order/conjugation pattern as `gowersU3Norm8`). -/
def gprod (f : G → ℂ) (x h₁ h₂ h₃ : G) : ℂ :=
  f x * conj (f (x + h₁)) * conj (f (x + h₂)) * f (x + h₁ + h₂) * conj (f (x + h₃)) *
    f (x + h₁ + h₃) * f (x + h₂ + h₃) * conj (f (x + h₁ + h₂ + h₃))

def g1 (f : G → ℂ) (F₂ F₃ : G → G → ℂ) (y₂ y₃ y₁ : G) : ℂ :=
  f (y₁ + y₂ + y₃) * F₂ y₁ y₃ * F₃ y₁ y₂

def W2 (F₂ : G → G → ℂ) (y₁ y₁' y₃ : G) : ℂ := F₂ y₁ y₃ * conj (F₂ y₁' y₃)

def g2 (f : G → ℂ) (F₃ : G → G → ℂ) (y₁ y₁' y₃ y₂ : G) : ℂ :=
  f (y₁ + y₂ + y₃) * conj (f (y₁' + y₂ + y₃)) * (F₃ y₁ y₂ * conj (F₃ y₁' y₂))

def W3 (F₃ : G → G → ℂ) (y₁ y₁' y₂ y₂' : G) : ℂ :=
  F₃ y₁ y₂ * conj (F₃ y₁' y₂) * (conj (F₃ y₁ y₂') * F₃ y₁' y₂')

def P4 (f : G → ℂ) (y₁ y₁' y₂ y₂' y₃ : G) : ℂ :=
  f (y₁ + y₂ + y₃) * conj (f (y₁' + y₂ + y₃)) * (conj (f (y₁ + y₂' + y₃)) * f (y₁' + y₂' + y₃))

theorem box_cs_sum (f : G → ℂ) (F₁ F₂ F₃ : G → G → ℂ)
    (h₁ : ∀ u v, ‖F₁ u v‖ ≤ 1) (h₂ : ∀ u v, ‖F₂ u v‖ ≤ 1) (h₃ : ∀ u v, ‖F₃ u v‖ ≤ 1) :
    ‖∑ y₁, ∑ y₂, ∑ y₃, f (y₁ + y₂ + y₃) * F₁ y₂ y₃ * F₂ y₁ y₃ * F₃ y₁ y₂‖ ^ 8 ≤
      (Fintype.card G : ℝ) ^ 20 * (∑ x, ∑ a, ∑ b, ∑ c, gprod f x a b c).re := by
  set n : ℝ := (Fintype.card G : ℝ) with hn
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  -- Step A
  have eA : ∑ y₁, ∑ y₂, ∑ y₃, f (y₁ + y₂ + y₃) * F₁ y₂ y₃ * F₂ y₁ y₃ * F₃ y₁ y₂ =
      ∑ y₂, ∑ y₃, F₁ y₂ y₃ * ∑ y₁, g1 f F₂ F₃ y₂ y₃ y₁ := by
    calc _ = ∑ y₂, ∑ y₃, ∑ y₁, f (y₁ + y₂ + y₃) * F₁ y₂ y₃ * F₂ y₁ y₃ * F₃ y₁ y₂ :=
          reorder3 _
      _ = _ := Finset.sum_congr rfl fun y₂ _ => Finset.sum_congr rfl fun y₃ _ => by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun y₁ _ => by simp only [g1]; ring
  set R1 : ℝ := ∑ y₂, ∑ y₃, ‖∑ y₁, g1 f F₂ F₃ y₂ y₃ y₁‖ ^ 2 with hR1
  have hA : ‖∑ y₁, ∑ y₂, ∑ y₃, f (y₁ + y₂ + y₃) * F₁ y₂ y₃ * F₂ y₁ y₃ * F₃ y₁ y₂‖ ^ 2 ≤
      n ^ 2 * R1 := by
    rw [eA]; exact cs2 _ _ h₁
  have hR1nn : 0 ≤ R1 := by positivity
  -- Step B
  have eB : (R1 : ℂ) = ∑ y₁, ∑ y₁', ∑ y₃, W2 F₂ y₁ y₁' y₃ * ∑ y₂, g2 f F₃ y₁ y₁' y₃ y₂ := by
    calc (R1 : ℂ) = ∑ y₂, ∑ y₃, ∑ y₁, ∑ y₁',
          g1 f F₂ F₃ y₂ y₃ y₁ * conj (g1 f F₂ F₃ y₂ y₃ y₁') := by
          simp_rw [hR1, Complex.ofReal_sum, normSq_sum_eq]
      _ = ∑ y₁, ∑ y₁', ∑ y₃, ∑ y₂,
          g1 f F₂ F₃ y₂ y₃ y₁ * conj (g1 f F₂ F₃ y₂ y₃ y₁') := reorder4 _
      _ = _ := Finset.sum_congr rfl fun y₁ _ => Finset.sum_congr rfl fun y₁' _ =>
          Finset.sum_congr rfl fun y₃ _ => by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun y₂ _ => by
              simp only [g1, g2, W2, map_mul]; ring
  set R2 : ℝ := ∑ y₁, ∑ y₁', ∑ y₃, ‖∑ y₂, g2 f F₃ y₁ y₁' y₃ y₂‖ ^ 2 with hR2
  have hR2nn : 0 ≤ R2 := by positivity
  have hB : R1 ^ 2 ≤ n ^ 3 * R2 := by
    have h := cs3 (W2 F₂) (fun y₁ y₁' y₃ => ∑ y₂, g2 f F₃ y₁ y₁' y₃ y₂)
      (fun a b c => norm_mul_le_one (h₂ _ _) (norm_conj_le_one (h₂ _ _)))
    rw [← eB, Complex.norm_real, Real.norm_of_nonneg hR1nn] at h
    exact h
  -- Step D
  have eD : (R2 : ℂ) = ∑ y₁, ∑ y₁', ∑ y₂, ∑ y₂', W3 F₃ y₁ y₁' y₂ y₂' * ∑ y₃, P4 f y₁ y₁' y₂ y₂' y₃ := by
    calc (R2 : ℂ) = ∑ y₁, ∑ y₁', ∑ y₃, ∑ y₂, ∑ y₂',
          g2 f F₃ y₁ y₁' y₃ y₂ * conj (g2 f F₃ y₁ y₁' y₃ y₂') := by
          simp_rw [hR2, Complex.ofReal_sum, normSq_sum_eq]
      _ = ∑ y₁, ∑ y₁', ∑ y₂, ∑ y₂', ∑ y₃,
          g2 f F₃ y₁ y₁' y₃ y₂ * conj (g2 f F₃ y₁ y₁' y₃ y₂') :=
          Finset.sum_congr rfl fun y₁ _ => Finset.sum_congr rfl fun y₁' _ => reorder3 _
      _ = _ := Finset.sum_congr rfl fun y₁ _ => Finset.sum_congr rfl fun y₁' _ =>
          Finset.sum_congr rfl fun y₂ _ => Finset.sum_congr rfl fun y₂' _ => by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun y₃ _ => by
              simp only [g2, W3, P4, map_mul, Complex.conj_conj]; ring
  set R3 : ℝ := ∑ y₁, ∑ y₁', ∑ y₂, ∑ y₂', ‖∑ y₃, P4 f y₁ y₁' y₂ y₂' y₃‖ ^ 2 with hR3
  have hR3nn : 0 ≤ R3 := by positivity
  have hC : R2 ^ 2 ≤ n ^ 4 * R3 := by
    have h := cs4 (W3 F₃) (fun y₁ y₁' y₂ y₂' => ∑ y₃, P4 f y₁ y₁' y₂ y₂' y₃)
      (fun a b c d => norm_mul_le_one (norm_mul_le_one (h₃ _ _) (norm_conj_le_one (h₃ _ _)))
        (norm_mul_le_one (norm_conj_le_one (h₃ _ _)) (h₃ _ _)))
    rw [← eD, Complex.norm_real, Real.norm_of_nonneg hR2nn] at h
    exact h
  -- Step F
  have eF : (R3 : ℂ) = (n : ℂ) ^ 2 * ∑ x, ∑ a, ∑ b, ∑ c, gprod f x a b c := by
    calc (R3 : ℂ) = ∑ y₁, ∑ y₁', ∑ y₂, ∑ y₂', ∑ y₃, ∑ y₃',
          P4 f y₁ y₁' y₂ y₂' y₃ * conj (P4 f y₁ y₁' y₂ y₂' y₃') := by
          simp_rw [hR3, Complex.ofReal_sum, normSq_sum_eq]
      _ = ∑ y₁, ∑ h₁, ∑ y₂, ∑ h₂, ∑ y₃, ∑ h₃,
          P4 f y₁ (y₁ + h₁) y₂ (y₂ + h₂) y₃ * conj (P4 f y₁ (y₁ + h₁) y₂ (y₂ + h₂) (y₃ + h₃)) :=
          Finset.sum_congr rfl fun y₁ _ => (shift_sum _ y₁).trans
            (Finset.sum_congr rfl fun h₁ _ => Finset.sum_congr rfl fun y₂ _ =>
              (shift_sum _ y₂).trans (Finset.sum_congr rfl fun h₂ _ =>
                Finset.sum_congr rfl fun y₃ _ => shift_sum _ y₃))
      _ = ∑ y₁, ∑ y₂, ∑ y₃, ∑ h₁, ∑ h₂, ∑ h₃,
          P4 f y₁ (y₁ + h₁) y₂ (y₂ + h₂) y₃ * conj (P4 f y₁ (y₁ + h₁) y₂ (y₂ + h₂) (y₃ + h₃)) :=
          reorder6 _
      _ = ∑ y₁, ∑ y₂, ∑ y₃, ∑ h₁, ∑ h₂, ∑ h₃, gprod f (y₁ + y₂ + y₃) h₁ h₂ h₃ :=
          Finset.sum_congr rfl fun y₁ _ => Finset.sum_congr rfl fun y₂ _ =>
          Finset.sum_congr rfl fun y₃ _ => Finset.sum_congr rfl fun h₁ _ =>
          Finset.sum_congr rfl fun h₂ _ => Finset.sum_congr rfl fun h₃ _ => by
            have a1 : y₁ + h₁ + y₂ + y₃ = y₁ + y₂ + y₃ + h₁ := by abel
            have a2 : y₁ + (y₂ + h₂) + y₃ = y₁ + y₂ + y₃ + h₂ := by abel
            have a3 : y₁ + h₁ + (y₂ + h₂) + y₃ = y₁ + y₂ + y₃ + h₁ + h₂ := by abel
            have a4 : y₁ + y₂ + (y₃ + h₃) = y₁ + y₂ + y₃ + h₃ := by abel
            have a5 : y₁ + h₁ + y₂ + (y₃ + h₃) = y₁ + y₂ + y₃ + h₁ + h₃ := by abel
            have a6 : y₁ + (y₂ + h₂) + (y₃ + h₃) = y₁ + y₂ + y₃ + h₂ + h₃ := by abel
            have a7 : y₁ + h₁ + (y₂ + h₂) + (y₃ + h₃) = y₁ + y₂ + y₃ + h₁ + h₂ + h₃ := by abel
            simp only [P4, gprod, map_mul, Complex.conj_conj, a1, a2, a3, a4, a5, a6, a7]
            ring
      _ = ∑ y₁, ∑ y₂, ∑ x, ∑ h₁, ∑ h₂, ∑ h₃, gprod f x h₁ h₂ h₃ :=
          Finset.sum_congr rfl fun y₁ _ => Finset.sum_congr rfl fun y₂ _ =>
            (shift_sum (fun x => ∑ h₁, ∑ h₂, ∑ h₃, gprod f x h₁ h₂ h₃) (y₁ + y₂)).symm
      _ = _ := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hn]
          push_cast; ring
  have hF : R3 = n ^ 2 * (∑ x, ∑ a, ∑ b, ∑ c, gprod f x a b c).re := by
    have := congrArg Complex.re eF
    rw [Complex.ofReal_re] at this
    rw [this, ← Complex.ofReal_pow, Complex.re_ofReal_mul]
  -- chain
  set S := ‖∑ y₁, ∑ y₂, ∑ y₃, f (y₁ + y₂ + y₃) * F₁ y₂ y₃ * F₂ y₁ y₃ * F₃ y₁ y₂‖
  have hS8 : S ^ 8 ≤ (n ^ 2 * R1) ^ 4 := by
    calc S ^ 8 = (S ^ 2) ^ 4 := by ring
      _ ≤ (n ^ 2 * R1) ^ 4 := by gcongr
  have hR14 : R1 ^ 4 ≤ (n ^ 3 * R2) ^ 2 := by
    calc R1 ^ 4 = (R1 ^ 2) ^ 2 := by ring
      _ ≤ (n ^ 3 * R2) ^ 2 := by gcongr
  have hR22 : (n ^ 3 * R2) ^ 2 ≤ n ^ 6 * (n ^ 4 * R3) := by
    calc (n ^ 3 * R2) ^ 2 = n ^ 6 * R2 ^ 2 := by ring
      _ ≤ n ^ 6 * (n ^ 4 * R3) := by gcongr
  calc S ^ 8 ≤ (n ^ 2 * R1) ^ 4 := hS8
    _ = n ^ 8 * R1 ^ 4 := by ring
    _ ≤ n ^ 8 * (n ^ 6 * (n ^ 4 * R3)) := by gcongr; exact hR14.trans hR22
    _ = n ^ 20 * (∑ x, ∑ a, ∑ b, ∑ c, gprod f x a b c).re := by rw [hF]; ring

end Box

/-! ### Transfer to `ℤ/Nℤ` encoded on `range N` -/

theorem sum_range_zmod (N : ℕ) [NeZero N] (g : ℕ → ℂ) :
    ∑ y ∈ range N, g y = ∑ z : ZMod N, g z.val := by
  refine Finset.sum_nbij' (fun y => (y : ZMod N)) (fun z => z.val) ?_ ?_ ?_ ?_ ?_
  · intro y _; exact Finset.mem_univ _
  · intro z _; exact Finset.mem_coe.2 (Finset.mem_range.2 (ZMod.val_lt z))
  · intro y hy; exact ZMod.val_cast_of_lt (Finset.mem_range.1 hy)
  · intro z _; exact ZMod.natCast_zmod_val z
  · intro y hy; rw [ZMod.val_cast_of_lt (Finset.mem_range.1 hy)]

theorem gowers_eq (N : ℕ) [NeZero N] (f : ℕ → ℂ) :
    DigitSums.H1.V36a.Item6.gowersU3Norm8 N f =
      (1 / (N : ℝ) ^ 4) * (∑ x : ZMod N, ∑ a : ZMod N, ∑ b : ZMod N, ∑ c : ZMod N,
        gprod (fun z : ZMod N => f z.val) x a b c).re := by
  have hN0 : N ≠ 0 := NeZero.ne N
  have hmod : ∀ z : ZMod N, z.val % N = z.val := fun z => Nat.mod_eq_of_lt (ZMod.val_lt z)
  unfold DigitSums.H1.V36a.Item6.gowersU3Norm8
  rw [if_neg hN0]
  simp only [sum_range_zmod N, Bool.false_eq_true, ↓reduceIte]
  rw [show (1 / ((N : ℝ) : ℂ) ^ 4 : ℂ) = (((1 / (N : ℝ) ^ 4 : ℝ)) : ℂ) by push_cast; ring,
    Complex.re_ofReal_mul]
  refine congrArg (fun t : ℂ => (1 / (N : ℝ) ^ 4) * t.re) ?_
  refine Fintype.sum_congr _ _ fun x => Fintype.sum_congr _ _ fun a => Fintype.sum_congr _ _
    fun b => Fintype.sum_congr _ _ fun c => ?_
  have v3 : ∀ x a b : ZMod N, (x + a + b).val = (x.val + a.val + b.val) % N := by
    intro x a b; rw [ZMod.val_add, ZMod.val_add, Nat.mod_add_mod]
  have v4 : ∀ x a b c : ZMod N, (x + a + b + c).val = (x.val + a.val + b.val + c.val) % N := by
    intro x a b c; rw [ZMod.val_add, v3, Nat.mod_add_mod]
  unfold gprod
  beta_reduce
  rw [hmod x, ZMod.val_add x a, ZMod.val_add x b, v3 x a b, ZMod.val_add x c, v3 x a c, v3 x b c,
    v4 x a b c]

/-- **`N_boxCS` holds** (box Cauchy–Schwarz on `ℤ/Nℤ`). -/
theorem n_boxCS : N_boxCS := by
  intro N f F₁ F₂ F₃ hN hF1 hF2 hF3
  have : NeZero N := ⟨hN.ne'⟩
  set Gs : ℝ := (∑ x : ZMod N, ∑ a : ZMod N, ∑ b : ZMod N, ∑ c : ZMod N,
        gprod (fun z : ZMod N => f z.val) x a b c).re with hGs
  have main : ‖∑ y₁ : ZMod N, ∑ y₂ : ZMod N, ∑ y₃ : ZMod N, f (y₁ + y₂ + y₃).val *
      F₁ y₂.val y₃.val * F₂ y₁.val y₃.val * F₃ y₁.val y₂.val‖ ^ 8 ≤ (N : ℝ) ^ 20 * Gs := by
    have h := box_cs_sum (fun z : ZMod N => f z.val) (fun u v : ZMod N => F₁ u.val v.val)
      (fun u v : ZMod N => F₂ u.val v.val) (fun u v : ZMod N => F₃ u.val v.val)
      (fun _ _ => hF1 _ _) (fun _ _ => hF2 _ _) (fun _ _ => hF3 _ _)
    rw [ZMod.card] at h
    exact h
  have eS : ∑ y₁ ∈ Finset.range N, ∑ y₂ ∈ Finset.range N, ∑ y₃ ∈ Finset.range N,
      f ((y₁ + y₂ + y₃) % N) * F₁ y₂ y₃ * F₂ y₁ y₃ * F₃ y₁ y₂ =
      ∑ y₁ : ZMod N, ∑ y₂ : ZMod N, ∑ y₃ : ZMod N, f (y₁ + y₂ + y₃).val *
        F₁ y₂.val y₃.val * F₂ y₁.val y₃.val * F₃ y₁.val y₂.val := by
    simp only [sum_range_zmod N, ZMod.val_add, Nat.mod_add_mod]
  rw [gowers_eq N f, ← hGs, eS, norm_mul]
  set S := ‖∑ y₁ : ZMod N, ∑ y₂ : ZMod N, ∑ y₃ : ZMod N, f (y₁ + y₂ + y₃).val *
        F₁ y₂.val y₃.val * F₂ y₁.val y₃.val * F₃ y₁.val y₂.val‖
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hn3 : ‖(1 / (N : ℂ) ^ 3)‖ = 1 / (N : ℝ) ^ 3 := by
    rw [norm_div, norm_one, norm_pow, Complex.norm_natCast]
  rw [hn3, mul_pow]
  calc (1 / (N : ℝ) ^ 3) ^ 8 * S ^ 8 ≤ (1 / (N : ℝ) ^ 3) ^ 8 * ((N : ℝ) ^ 20 * Gs) :=
        mul_le_mul_of_nonneg_left main (by positivity)
    _ = 1 / (N : ℝ) ^ 4 * Gs := by field_simp

end DigitSums.H1.D1220.RQ.BoxCS

namespace DigitSums.H1.D1220.RQ

/-- **`thm:real-quad` (Thm 1.5)** with `N_boxCS` discharged: remaining inputs are Leng's theorem,
`prop:rq-col` and the three-pass node (`hpassesOf`), `N_siegelRough`, `N_roughZQ`. -/
theorem thm_real_quad_assembly' (κ : ℝ) (exc : ℕ → Option ((ℕ → ℂ) × ℝ))
    (hLeng : ∀ e : ℕ → Option ((ℕ → ℂ) × ℝ), e = exc ∨ e = (fun _ => none) →
      Lit_Leng2212_09635v3_Thm2 e)
    (hcol : RQ_col)
    (hpassesOf : RQ_col → ∀ e : ℕ → Option ((ℕ → ℂ) × ℝ), Lit_Leng2212_09635v3_Thm2 e → N_passes e)
    (hsieg : N_siegelRough κ exc) (hZQ : N_roughZQ κ) :
    ThmRealQuad κ exc :=
  thm_real_quad_assembly κ exc hLeng hcol hpassesOf BoxCS.n_boxCS hsieg hZQ

end DigitSums.H1.D1220.RQ

#print axioms DigitSums.H1.D1220.RQ.BoxCS.box_cs_sum
#print axioms DigitSums.H1.D1220.RQ.BoxCS.n_boxCS
#print axioms DigitSums.H1.D1220.RQ.thm_real_quad_assembly'
