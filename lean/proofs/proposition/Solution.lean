-- trureturing-ref: 6f26302efe1eebff1dffa3247566146fd76a0698
import Target
import D5.S3.Geometry.Polygons.Roldan.FourPiece.CellGeometry
import D5.S3.Geometry.Polygons.Roldan.FourPiece.Main

open D5.S3.Geometry.Polygons.Roldan.Lattice
open D5.S3.Geometry.Polygons.Roldan.FourPiece
open D5.S3.Geometry.Polygons.Roldan (no_four_piece_defect_one)

/-- The target uses `true` for the lower triangle, while `Cell.upper` uses `false`. -/
private def a150CellEquiv : (ℤ × ℤ × Bool) ≃ Cell where
  toFun c := ⟨c.1, c.2.1, !c.2.2⟩
  invFun c := (c.x, c.y, !c.upper)
  left_inv := by
    rintro ⟨x, y, b⟩
    cases b <;> rfl
  right_inv := by
    rintro ⟨x, y, b⟩
    cases b <;> rfl

private def a150CellRegion (c : ℤ × ℤ × Bool) : Set Plane :=
  {z |
    let u := z.1 - (c.1 : ℝ)
    let v := z.2 - (c.2.1 : ℝ)
    0 ≤ u ∧ u ≤ 1 ∧ 0 ≤ v ∧ v ≤ 1 ∧
      (if c.2.2 = true then u + v ≤ 1 else 1 ≤ u + v)}

private def a150Region (s : Finset (ℤ × ℤ × Bool)) : Set Plane :=
  {z | ∃ c ∈ s, z ∈ a150CellRegion c}

private theorem a150_mem_cell_region (c : ℤ × ℤ × Bool) (z : Plane) :
    z ∈ (a150CellEquiv c).region ↔ z ∈ a150CellRegion c := by
  rcases c with ⟨x, y, b⟩
  cases b <;>
    simp [a150CellEquiv, a150CellRegion, Cell.region, Cell.bounds, Cell.bit,
      Bounds.region, between, Int.cast_add] <;>
    (constructor
     · rintro ⟨⟨hx₁, hx₂⟩, ⟨hy₁, hy₂⟩, hs₁, hs₂⟩
       exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
     · rintro ⟨hx₁, hx₂, hy₁, hy₂, hs⟩
       exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
         by linarith, by linarith⟩)

private theorem a150_realization_map (s : Finset (ℤ × ℤ × Bool)) :
    realization (s.map a150CellEquiv.toEmbedding) = a150Region s := by
  ext z
  simp only [realization, Set.mem_iUnion, exists_prop, Finset.mem_map,
    Equiv.toEmbedding_apply, a150Region, Set.mem_setOf_eq]
  constructor
  · rintro ⟨d, ⟨c, hc, rfl⟩, hz⟩
    exact ⟨c, hc, (a150_mem_cell_region c z).mp hz⟩
  · rintro ⟨c, hc, hz⟩
    exact ⟨a150CellEquiv c, ⟨c, hc, rfl⟩, (a150_mem_cell_region c z).mpr hz⟩

theorem wishpool_solution : wishpool_target_prop := by
  classical
  dsimp only [wishpool_target_prop]
  intro n hn
  rintro ⟨pieces, hpieces, hcover, hpair, smallest, largest, hextrema, hgap⟩
  let p : Pieces4 := fun i => (pieces i).map a150CellEquiv.toEmbedding
  have hregion (i : Fin 4) : piece p i = a150Region (pieces i) :=
    a150_realization_map (pieces i)
  have hnInt : 0 < (n : ℤ) := by
    exact_mod_cast (show 0 < n by omega)
  have hhex (z : Plane) :
      z ∈ (hex (n : ℤ)).region ↔
        |z.1| ≤ (n : ℝ) ∧ |z.2| ≤ (n : ℝ) ∧ |z.1 + z.2| ≤ (n : ℝ) := by
    simp [hex, Bounds.region, between, abs_le]
  have hcoverage : (⋃ i, piece p i) = (hex (n : ℤ)).region := by
    refine Set.ext fun z => ?_
    rw [Set.mem_iUnion]
    calc
      (∃ i : Fin 4, z ∈ piece p i) ↔ ∃ i : Fin 4, z ∈ a150Region (pieces i) :=
        exists_congr (fun i => by rw [hregion i])
      _ ↔ |z.1| ≤ (n : ℝ) ∧ |z.2| ≤ (n : ℝ) ∧ |z.1 + z.2| ≤ (n : ℝ) :=
        (hcover z).symm
      _ ↔ z ∈ (hex (n : ℤ)).region := (hhex z).symm
  have hdisjoint : Pairwise fun i j =>
      Disjoint (interior (piece p i)) (interior (piece p j)) := by
    intro i j hij
    rw [hregion i, hregion j]
    exact (hpair i j hij).1
  have hp : Partitions (n : ℤ) p :=
    partitions_of_regions hcoverage hdisjoint (fun i => (hpieces i).1.map)
      (fun i => by
        rw [hregion i]
        exact (hpieces i).2)
  have hnc : Noncongruent p := by
    intro i j hij h
    obtain ⟨f, himage, hdistance⟩ := h
    rw [hregion i, hregion j] at himage
    apply (hpair i j hij).2
    refine ⟨f, ?_, himage⟩
    intro x y
    have hd := hdistance x y
    simp only [normSq, Prod.fst_sub, Prod.snd_sub] at hd
    nlinarith only [hd]
  have harea (i : Fin 4) : area p i = ((pieces i).card : ℤ) := by
    simp only [area, p, Finset.card_map]
  have hmin : leastArea p = area p smallest := by
    refine le_antisymm (least_le_area p smallest) ?_
    obtain ⟨i, hi⟩ := leastArea_attained p
    rw [← hi, harea smallest, harea i]
    exact_mod_cast (hextrema i).1
  have hmax : greatestArea p = area p largest := by
    refine le_antisymm ?_ (area_le_greatest p largest)
    obtain ⟨i, hi⟩ := greatestArea_attained p
    rw [← hi, harea largest, harea i]
    exact_mod_cast (hextrema i).2
  have hgapInt : area p largest = area p smallest + 1 := by
    rw [harea largest, harea smallest]
    exact_mod_cast hgap
  have hdefect : defect p = 1 := by
    rw [defect, hmin, hmax, hgapInt]
    omega
  exact no_four_piece_defect_one hnInt hp hnc hdefect
