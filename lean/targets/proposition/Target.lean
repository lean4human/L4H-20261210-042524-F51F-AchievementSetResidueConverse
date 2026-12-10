import Mathlib

open Set MeasureTheory
open scoped BigOperators

def AchievementResidueTarget.blockSums {m : ℕ} (k : Fin m → ℕ) : Finset ℕ :=
  Finset.univ.image (fun b : Fin m → Bool => ∑ i, if b i then k i else 0)

noncomputable def AchievementResidueTarget.sourceTerm {m : ℕ} (hm : 0 < m) (k : Fin m → ℕ)
    (n t : ℕ) : ℝ :=
  (k ⟨t % m, Nat.mod_lt t hm⟩ : ℝ) / (n : ℝ) ^ (t / m + 1)

def AchievementResidueTarget.achievement {m : ℕ} (hm : 0 < m) (k : Fin m → ℕ) (n : ℕ) : Set ℝ :=
  {x | ∃ A : Set ℕ, HasSum (fun t : A => AchievementResidueTarget.sourceTerm hm k n t.val) x}

def wishpool_target_prop : Prop :=
  ∀ (m : ℕ) (hm : 0 < m) (k : Fin m → ℕ) (n : ℕ),
    (∀ i, 0 < k i) → Antitone k → 1 < n → (AchievementResidueTarget.blockSums k).card = n →
    (∀ i, ¬ n ∣ k i) → 0 < volume (AchievementResidueTarget.achievement hm k n) →
    (AchievementResidueTarget.blockSums k).image (fun s => s % n) = Finset.range n
