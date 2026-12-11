import Mathlib

def wishpool_target_prop : Prop :=
  let cellRegion (cell : ℤ × ℤ × Bool) : Set (ℝ × ℝ) :=
    {p |
      let u := p.1 - (cell.1 : ℝ)
      let v := p.2 - (cell.2.1 : ℝ)
      0 ≤ u ∧ u ≤ 1 ∧ 0 ≤ v ∧ v ≤ 1 ∧
        (if cell.2.2 = true then u + v ≤ 1 else 1 ≤ u + v)}
  let region (cells : Finset (ℤ × ℤ × Bool)) : Set (ℝ × ℝ) :=
    {p | ∃ cell ∈ cells, p ∈ cellRegion cell}
  let hexagon (n : ℕ) : Set (ℝ × ℝ) :=
    {p | |p.1| ≤ (n : ℝ) ∧ |p.2| ≤ (n : ℝ) ∧ |p.1 + p.2| ≤ (n : ℝ)}
  let squaredDistance (p q : ℝ × ℝ) : ℝ :=
    let u := p.1 - q.1
    let v := p.2 - q.2
    u ^ 2 + u * v + v ^ 2
  let congruent (A B : Set (ℝ × ℝ)) : Prop :=
    ∃ f : (ℝ × ℝ) ≃ (ℝ × ℝ),
      (∀ p q, squaredDistance (f p) (f q) = squaredDistance p q) ∧ f '' A = B
  ∀ n : ℕ, 1 ≤ n →
    ¬ ∃ pieces : Fin 4 → Finset (ℤ × ℤ × Bool),
      (∀ i, (pieces i).Nonempty ∧ Convex ℝ (region (pieces i))) ∧
      (∀ p, p ∈ hexagon n ↔ ∃ i, p ∈ region (pieces i)) ∧
      (∀ i j, i ≠ j →
        Disjoint (interior (region (pieces i))) (interior (region (pieces j))) ∧
          ¬ congruent (region (pieces i)) (region (pieces j))) ∧
      (∃ smallest largest : Fin 4,
        (∀ i, (pieces smallest).card ≤ (pieces i).card ∧
          (pieces i).card ≤ (pieces largest).card) ∧
        (pieces largest).card = (pieces smallest).card + 1)
