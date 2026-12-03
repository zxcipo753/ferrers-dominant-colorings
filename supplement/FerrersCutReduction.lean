import FerrersCutCore

namespace FerrersCuts

/-- Maximizing over all subsets of demand vertices keeps each positive surplus. -/
theorem subsetCut_iff {N : ℕ} (f : Fin N → ℤ) (B : ℤ) :
    (∀ A : Finset (Fin N), ∑ i ∈ A, f i ≤ B) ↔ (∑ i, pos (f i)) ≤ B := by
  classical
  constructor
  · intro h
    let A := Finset.univ.filter (fun i : Fin N => 0 < f i)
    have heq : (∑ i ∈ A, f i) = ∑ i, pos (f i) := by
      dsimp [A]
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      unfold pos; split_ifs <;> omega
    simpa only [heq] using h A
  · intro h A
    have hp : (∑ i ∈ A, f i) ≤ ∑ i ∈ A, pos (f i) :=
      Finset.sum_le_sum (fun _ _ => le_max_left _ _)
    exact hp.trans ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A)
      (fun _ _ _ => le_max_right _ _)).trans h)

/-- The four physical vertex placements for a hub and its gate are optimized
independently: supply, full local capacities or the clipped gate. -/
theorem threePlacements (P O full regular : ℤ) (ho : 0 ≤ full-regular) :
    min (min P full) (min (O+regular) (P+full-regular)) =
    min P (min full (O+regular)) := by omega

theorem allSubsetCuts_iff {N : ℕ} (f : Mode → Mode → Mode → Fin N → ℤ)
    (B : Mode → Mode → Mode → ℤ) :
    (∀ z t v A, (∑ i ∈ A, f z t v i) ≤ B z t v) ↔
    (∀ z t v, (∑ i, pos (f z t v i)) ≤ B z t v) := by
  constructor
  · intro h z t v; exact (subsetCut_iff _ _).mp (h z t v)
  · intro h z t v; exact (subsetCut_iff _ _).mpr (h z t v)

theorem lowerBoundIdentity (mode : Mode) (l h p : ℤ) :
    l + pick mode 0 (min h p - min l p) (h-l) =
      pick mode l (pos (l-p)) 0 + pick mode 0 (min h p) h := by
  cases mode <;> dsimp [pick, pos] <;> omega

theorem nativeCut_iff {N : ℕ} (q d c : Fin N → ℤ) (B : ℤ) :
    (∑ i, max (d i) (q i-c i)) ≤ B ↔
    ∀ A : Finset (Fin N), (∑ i ∈ A, (q i-c i-d i)) ≤ B - ∑ i, d i := by
  rw [subsetCut_iff]
  have one (i : Fin N) : max (d i) (q i-c i) = d i + pos (q i-c i-d i) := by
    unfold pos; omega
  simp only [one, Finset.sum_add_distrib]
  omega

/-- The direct and gated arcs of a single supply encode precisely a clipped
budget, also for a different threshold in each coordinate. -/
theorem hubRouting_iff {N : ℕ} (l h p r : Fin N → ℤ) (K : ℤ)
    (bounds : ∀ i, l i ≤ h i) :
    ((∀ i, l i ≤ r i ∧ r i ≤ h i) ∧ (∑ i, pos (r i-p i)) ≤ K) ↔
    ∃ x y : Fin N → ℤ,
      (∀ i, 0 ≤ x i ∧ x i ≤ min (h i) (p i) - min (l i) (p i) ∧
       0 ≤ y i ∧ y i ≤ (h i-l i)-(min (h i) (p i) - min (l i) (p i)) ∧
       r i = l i+x i+y i) ∧ (∑ i, y i) ≤ K - ∑ i, pos (l i-p i) := by
  constructor
  · rintro ⟨hr,hK⟩
    refine ⟨fun i => min (r i) (p i)-min (l i) (p i),
      fun i => pos (r i-p i)-pos (l i-p i), ?_, ?_⟩
    · intro i; obtain ⟨hl,hh⟩ := hr i
      dsimp [pos]; omega
    · rw [Finset.sum_sub_distrib]; omega
  · rintro ⟨x,y,hr,hy⟩
    constructor
    · intro i; obtain ⟨h1,h2,h3,h4,h5⟩ := hr i; omega
    · have hp : (∑ i, pos (r i-p i)) ≤ ∑ i, (y i+pos (l i-p i)) := by
        apply Finset.sum_le_sum
        intro i _
        obtain ⟨h1,h2,h3,h4,h5⟩ := hr i
        unfold pos; omega
      rw [Finset.sum_add_distrib] at hp
      omega

#print axioms allSubsetCuts_iff
#print axioms nativeCut_iff
#print axioms hubRouting_iff
end FerrersCuts
