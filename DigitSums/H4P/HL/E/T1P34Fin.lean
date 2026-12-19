import DigitSums.H4P.HL.E.T1P34Gen

/-!
# T1P34 (finiteness and padding helpers for [TZ18, Thm 2.6])

* `polySet_finite` : polynomial families of bounded degree and coefficients form a finite set;
  `exists_uniform_threshold` : so thresholds depending on the family can be taken uniform.
* `totalDegree_rename_castSucc` : renaming along `Fin.castSucc` keeps the total degree (padding
  `s_0` variables to `s_0 + 1 ≥ 1`, as [TZ18, Thm 2.6] needs `r ≥ 1`).
* `avg_hBox_succ` : the dummy last variable averages out.
-/

open Finset MvPolynomial

namespace H4P.HL.E.T1Dens

open H4P.HL.E.R9f.CFZBox
open T1Core (aOf SOf hBox)

theorem polySet_finite (s0 D' n : ℕ) (B : ℝ) :
    {P : Fin D' → MvPolynomial (Fin s0) ℤ |
      ∀ i, (P i).totalDegree ≤ n ∧ ∀ s, |((P i).coeff s : ℝ)| ≤ B}.Finite := by
  classical
  set S := {P : Fin D' → MvPolynomial (Fin s0) ℤ |
      ∀ i, (P i).totalDegree ≤ n ∧ ∀ s, |((P i).coeff s : ℝ)| ≤ B}
  let mono : (Fin s0 → Fin (n + 1)) → (Fin s0 →₀ ℕ) := fun e =>
    Finsupp.equivFunOnFinite.symm (fun a => (e a : ℕ))
  let Φ : (Fin D' → MvPolynomial (Fin s0) ℤ) → Fin D' → (Fin s0 → Fin (n + 1)) → ℤ :=
    fun P i e => (P i).coeff (mono e)
  have hsupp : ∀ (p : MvPolynomial (Fin s0) ℤ), p.totalDegree ≤ n → ∀ s ∈ p.support,
      ∀ a, s a < n + 1 := by
    intro p hp s hs a
    have h1 := le_totalDegree hs
    have h2 := le_sum_self s a
    omega
  have hinj : Set.InjOn Φ S := by
    intro P hP P' hP' hPP
    funext i
    ext s
    by_cases hs : ∀ a, s a < n + 1
    · have := congrFun (congrFun hPP i) (fun a => ⟨s a, hs a⟩)
      have e : mono (fun a => ⟨s a, hs a⟩) = s := by
        ext a; simp [mono]
      simpa [Φ, e] using this
    · push Not at hs
      obtain ⟨a, ha⟩ := hs
      have h1 : s ∉ (P i).support := fun h => absurd (hsupp _ (hP i).1 s h a) (by omega)
      have h2 : s ∉ (P' i).support := fun h => absurd (hsupp _ (hP' i).1 s h a) (by omega)
      rw [notMem_support_iff] at h1 h2
      rw [h1, h2]
  refine Set.Finite.of_finite_image ?_ hinj
  set I : Set ℤ := Set.Icc (-⌊B⌋) ⌊B⌋
  have hI : I.Finite := Set.finite_Icc _ _
  refine Set.Finite.subset (Set.Finite.pi (t := fun _ : Fin D' =>
    Set.pi Set.univ (fun _ : Fin s0 → Fin (n + 1) => I)) fun _ => Set.Finite.pi fun _ => hI) ?_
  rintro f ⟨P, hP, rfl⟩
  simp only [Set.mem_pi, Set.mem_univ, true_implies]
  intro i e
  have hc := (hP i).2 (mono e)
  simp only [I, Set.mem_Icc, Φ]
  have hc' : |(P i).coeff (mono e)| ≤ ⌊B⌋ := by
    rw [Int.le_floor]; push_cast; exact hc
  exact ⟨by linarith [neg_abs_le ((P i).coeff (mono e))], (le_abs_self _).trans hc'⟩

theorem exists_uniform_threshold {α : Type*} {S : Set α} (hS : S.Finite) (Q : α → ℝ → Prop)
    (h : ∀ P ∈ S, ∃ t : ℝ, ∀ M : ℝ, t ≤ M → Q P M) :
    ∃ t : ℝ, 0 ≤ t ∧ ∀ P ∈ S, ∀ M : ℝ, t ≤ M → Q P M := by
  classical
  choose! tf htf using h
  refine ⟨∑ P ∈ hS.toFinset, |tf P|, sum_nonneg fun _ _ => abs_nonneg _, fun P hP M hM => ?_⟩
  refine htf P hP M (le_trans ?_ hM)
  refine (le_abs_self _).trans ?_
  exact single_le_sum (f := fun P => |tf P|) (fun _ _ => abs_nonneg _)
    (hS.mem_toFinset.2 hP)

theorem totalDegree_rename_castSucc {s0 : ℕ} (P : MvPolynomial (Fin s0) ℤ) :
    (rename (Fin.castSucc : Fin s0 → Fin (s0 + 1)) P).totalDegree = P.totalDegree := by
  classical
  refine le_antisymm (totalDegree_rename_le _ _) ?_
  rcases eq_or_ne P 0 with rfl | hP
  · simp
  obtain ⟨s, hs, hsup⟩ := Finset.exists_mem_eq_sup P.support (support_nonempty.2 hP)
    (fun s => s.sum fun _ e => e)
  have hcoef : (rename Fin.castSucc P).coeff (Finsupp.mapDomain Fin.castSucc s) ≠ 0 := by
    rw [coeff_rename_mapDomain _ (Fin.castSucc_injective _)]
    exact mem_support_iff.1 hs
  have := le_totalDegree (mem_support_iff.2 hcoef)
  rw [Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)] at this
  rw [totalDegree, hsup]
  exact this

theorem avg_hBox_succ (s0 M : ℕ) (hM : 1 ≤ M) (Φ : (Fin s0 → ℤ) → ℝ) :
    avg (hBox (s0 + 1) M) (fun h => Φ (h ∘ Fin.castSucc)) = avg (hBox s0 M) Φ := by
  have e := avg_nbij' (S := hBox (s0 + 1) M) (T := hBox s0 M ×ˢ Icc (1 : ℤ) M)
    (fun h => (h ∘ Fin.castSucc, h (Fin.last s0))) (fun p => Fin.snoc p.1 p.2)
    (fun h hh => by
      simp only [hBox, Fintype.mem_piFinset, mem_product, Function.comp_apply] at hh ⊢
      exact ⟨fun a => hh _, hh _⟩)
    (fun p hp => by
      simp only [hBox, Fintype.mem_piFinset, mem_product] at hp ⊢
      intro a
      refine Fin.lastCases ?_ (fun a => ?_) a
      · simpa using hp.2
      · simpa using hp.1 a)
    (fun h _ => Fin.snoc_init_self h)
    (fun p _ => by ext <;> simp)
    (fun p => Φ p.1)
  calc avg (hBox (s0 + 1) M) (fun h => Φ (h ∘ Fin.castSucc))
      = avg (hBox s0 M ×ˢ Icc (1 : ℤ) M) (fun p => Φ p.1) := e
    _ = avg (hBox s0 M) (fun a => avg (Icc (1 : ℤ) M) (fun _ => Φ a)) := avg_product _ _ _
    _ = avg (hBox s0 M) Φ :=
        avg_congr fun h _ => avg_const (nonempty_Icc.2 (by exact_mod_cast hM)) _

end H4P.HL.E.T1Dens
