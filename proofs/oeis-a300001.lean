import OMAStatements.S_oeis_a300001

/-!
The separated tiling has at most one connected segment on each of
three families of lattice lines. Each vertex of the dissection uses
two segment endpoints. Counting corners then gives n + 2 ≤ 3m.

A thin strip of unit tiles gives unrestricted constructions with the
desired counts after merging up to three disjoint patches. Refining a
unit corner yields separated constructions with three additional tiles.
-/

namespace OMA.A300001Proof

open Finset OMA.S_oeis_a300001

private instance (t : Tile) (u v : ℕ) (d : Bool) : Decidable (t.containsCell u v d) := by
  unfold Tile.containsCell
  infer_instance

private instance (t : Tile) (m : ℕ) : Decidable (t.fits m) := by
  unfold Tile.fits
  infer_instance

private instance (t : Tile) (a : Axis) (l k : ℕ) : Decidable (t.coversEdge a l k) := by
  cases a <;> unfold Tile.coversEdge <;> infer_instance

private instance (t : Tile) (p : ℕ × ℕ) : Decidable (t.isCorner p) := by
  unfold Tile.isCorner
  infer_instance

/-- A tile, tested at a point whose coordinates are scaled by three. -/
private def containsScaled (t : Tile) (x y : ℤ) : Prop :=
  if t.down then
    x ≤ 3 * ((t.i : ℤ) + t.s) ∧ y ≤ 3 * ((t.j : ℤ) + t.s) ∧
    3 * ((t.i : ℤ) + t.j + t.s) ≤ x + y
  else
    3 * (t.i : ℤ) ≤ x ∧ 3 * (t.j : ℤ) ≤ y ∧
    x + y ≤ 3 * ((t.i : ℤ) + t.j + t.s)

private instance (t : Tile) (x y : ℤ) : Decidable (containsScaled t x y) := by
  unfold containsScaled
  infer_instance

private def offset (sector : Fin 6) : ℤ × ℤ :=
  ![(1, 1), (-1, 2), (-2, 1), (-1, -1), (1, -2), (2, -1)] sector

private def inSector (t : Tile) (p : ℕ × ℕ) (sector : Fin 6) : Prop :=
  containsScaled t (3 * (p.1 : ℤ) + (offset sector).1)
    (3 * (p.2 : ℤ) + (offset sector).2)

private instance (t : Tile) (p : ℕ × ℕ) (sector : Fin 6) :
    Decidable (inSector t p sector) := by
  unfold inSector
  infer_instance

private def coversRay (t : Tile) (p : ℕ × ℕ) (ray : Fin 6) : Prop :=
  ![t.coversEdge .fixedY p.2 p.1,
    t.coversEdge .fixedX p.1 p.2,
    0 < p.1 ∧ t.coversEdge .fixedSum (p.1 + p.2) (p.1 - 1),
    0 < p.1 ∧ t.coversEdge .fixedY p.2 (p.1 - 1),
    0 < p.2 ∧ t.coversEdge .fixedX p.1 (p.2 - 1),
    0 < p.2 ∧ t.coversEdge .fixedSum (p.1 + p.2) p.1] ray

private theorem coversRay_iff (t : Tile) (p : ℕ × ℕ) (k : Fin 6) :
    coversRay t p k ↔ ((inSector t p (k - 1) ∧ ¬ inSector t p k) ∨
      (inSector t p k ∧ ¬ inSector t p (k - 1))) := by
  rcases t with ⟨down, i, j, s⟩
  rcases p with ⟨u, v⟩
  cases down <;> fin_cases k <;>
    simp [coversRay, inSector, containsScaled, offset, Tile.coversEdge] <;> omega

private def cellTile (u v : ℕ) (down : Bool) : Tile := ⟨down, u, v, 1⟩

private theorem contains_cell_iff (t : Tile) (u v : ℕ) (down : Bool) :
    t.containsCell u v down ↔
      containsScaled t (3 * (u : ℤ) + (if down then 2 else 1))
        (3 * (v : ℤ) + (if down then 2 else 1)) := by
  rcases t with ⟨td, i, j, s⟩
  cases td <;> cases down <;> simp [Tile.containsCell, containsScaled] <;> omega

private def planeMask (t : Tile) (p : ℕ × ℕ) : Finset (Fin 6) :=
  univ.filter (inSector t p)

private def layoutParts : List (Finset (Fin 6)) :=
  [univ, {0}, {1}, {2}, {3}, {4}, {5},
    {0, 1, 2}, {1, 2, 3}, {2, 3, 4}, {3, 4, 5}, {4, 5, 0}, {5, 0, 1}]

private def masks : Finset (Finset (Fin 6)) := insert ∅ layoutParts.toFinset

private theorem layoutParts_toFinset : layoutParts.toFinset = masks.erase ∅ := by
  decide +kernel

set_option maxHeartbeats 1500000 in
private theorem planeMask_classify (t : Tile) (p : ℕ × ℕ) (hs : 0 < t.s) :
    planeMask t p ∈ masks ∧
      (t.isCorner p ↔ (planeMask t p).card = 1) := by
  rcases t with ⟨down, i, j, s⟩
  rcases p with ⟨u, v⟩
  change 0 < s at hs
  cases down
  · by_cases hin : (i ≤ u) ∧ (j ≤ v) ∧ (u+v ≤ i+j+s)
    · rcases hin with ⟨hx, hy, hz⟩
      by_cases ex : u = i <;> by_cases ey : v = j <;> by_cases ez : u+v = i+j+s
      · omega
      · have hm : planeMask ⟨false, i, j, s⟩ (u, v) = {0} := by
          ext k
          fin_cases k <;> simp [planeMask, inSector, offset, containsScaled] <;> omega
        rw [hm]
        refine ⟨by decide, ?_⟩
        have hc : ({0} : Finset (Fin 6)).card = 1 := by decide
        rw [hc]
        norm_num [Tile.isCorner] <;> omega
      · have hm : planeMask ⟨false, i, j, s⟩ (u, v) = {4} := by
          ext k
          fin_cases k <;> simp [planeMask, inSector, offset, containsScaled] <;> omega
        rw [hm]
        refine ⟨by decide, ?_⟩
        have hc : ({4} : Finset (Fin 6)).card = 1 := by decide
        rw [hc]
        norm_num [Tile.isCorner] <;> omega
      · have hm : planeMask ⟨false, i, j, s⟩ (u, v) = {0, 4, 5} := by
          ext k
          fin_cases k <;> simp [planeMask, inSector, offset, containsScaled] <;> omega
        rw [hm]
        refine ⟨by decide, ?_⟩
        have hc : ({0, 4, 5} : Finset (Fin 6)).card = 3 := by decide
        rw [hc]
        norm_num [Tile.isCorner] <;> omega
      · have hm : planeMask ⟨false, i, j, s⟩ (u, v) = {2} := by
          ext k
          fin_cases k <;> simp [planeMask, inSector, offset, containsScaled] <;> omega
        rw [hm]
        refine ⟨by decide, ?_⟩
        have hc : ({2} : Finset (Fin 6)).card = 1 := by decide
        rw [hc]
        norm_num [Tile.isCorner] <;> omega
      · have hm : planeMask ⟨false, i, j, s⟩ (u, v) = {0, 1, 2} := by
          ext k
          fin_cases k <;> simp [planeMask, inSector, offset, containsScaled] <;> omega
        rw [hm]
        refine ⟨by decide, ?_⟩
        have hc : ({0, 1, 2} : Finset (Fin 6)).card = 3 := by decide
        rw [hc]
        norm_num [Tile.isCorner] <;> omega
      · have hm : planeMask ⟨false, i, j, s⟩ (u, v) = {2, 3, 4} := by
          ext k
          fin_cases k <;> simp [planeMask, inSector, offset, containsScaled] <;> omega
        rw [hm]
        refine ⟨by decide, ?_⟩
        have hc : ({2, 3, 4} : Finset (Fin 6)).card = 3 := by decide
        rw [hc]
        norm_num [Tile.isCorner] <;> omega
      · have hm : planeMask ⟨false, i, j, s⟩ (u, v) = univ := by
          ext k
          fin_cases k <;> simp [planeMask, inSector, offset, containsScaled] <;> omega
        rw [hm]
        refine ⟨by decide, ?_⟩
        have hc : (univ : Finset (Fin 6)).card = 6 := by decide
        rw [hc]
        norm_num [Tile.isCorner] <;> omega
    · have hm : planeMask ⟨false, i, j, s⟩ (u, v) = ∅ := by
        ext k
        fin_cases k <;> simp [planeMask, inSector, offset, containsScaled] <;> omega
      rw [hm]
      refine ⟨by decide, ?_⟩
      have hc : (∅ : Finset (Fin 6)).card = 0 := by decide
      rw [hc]
      norm_num [Tile.isCorner] <;> omega
  · by_cases hin : (u ≤ i+s) ∧ (v ≤ j+s) ∧ (i+j+s ≤ u+v)
    · rcases hin with ⟨hx, hy, hz⟩
      by_cases ex : u = i+s <;> by_cases ey : v = j+s <;> by_cases ez : u+v = i+j+s
      · omega
      · have hm : planeMask ⟨true, i, j, s⟩ (u, v) = {3} := by
          ext k
          fin_cases k <;> simp [planeMask, inSector, offset, containsScaled] <;> omega
        rw [hm]
        refine ⟨by decide, ?_⟩
        have hc : ({3} : Finset (Fin 6)).card = 1 := by decide
        rw [hc]
        norm_num [Tile.isCorner] <;> omega
      · have hm : planeMask ⟨true, i, j, s⟩ (u, v) = {1} := by
          ext k
          fin_cases k <;> simp [planeMask, inSector, offset, containsScaled] <;> omega
        rw [hm]
        refine ⟨by decide, ?_⟩
        have hc : ({1} : Finset (Fin 6)).card = 1 := by decide
        rw [hc]
        norm_num [Tile.isCorner] <;> omega
      · have hm : planeMask ⟨true, i, j, s⟩ (u, v) = {1, 2, 3} := by
          ext k
          fin_cases k <;> simp [planeMask, inSector, offset, containsScaled] <;> omega
        rw [hm]
        refine ⟨by decide, ?_⟩
        have hc : ({1, 2, 3} : Finset (Fin 6)).card = 3 := by decide
        rw [hc]
        norm_num [Tile.isCorner] <;> omega
      · have hm : planeMask ⟨true, i, j, s⟩ (u, v) = {5} := by
          ext k
          fin_cases k <;> simp [planeMask, inSector, offset, containsScaled] <;> omega
        rw [hm]
        refine ⟨by decide, ?_⟩
        have hc : ({5} : Finset (Fin 6)).card = 1 := by decide
        rw [hc]
        norm_num [Tile.isCorner] <;> omega
      · have hm : planeMask ⟨true, i, j, s⟩ (u, v) = {3, 4, 5} := by
          ext k
          fin_cases k <;> simp [planeMask, inSector, offset, containsScaled] <;> omega
        rw [hm]
        refine ⟨by decide, ?_⟩
        have hc : ({3, 4, 5} : Finset (Fin 6)).card = 3 := by decide
        rw [hc]
        norm_num [Tile.isCorner] <;> omega
      · have hm : planeMask ⟨true, i, j, s⟩ (u, v) = {0, 1, 5} := by
          ext k
          fin_cases k <;> simp [planeMask, inSector, offset, containsScaled] <;> omega
        rw [hm]
        refine ⟨by decide, ?_⟩
        have hc : ({0, 1, 5} : Finset (Fin 6)).card = 3 := by decide
        rw [hc]
        norm_num [Tile.isCorner] <;> omega
      · have hm : planeMask ⟨true, i, j, s⟩ (u, v) = univ := by
          ext k
          fin_cases k <;> simp [planeMask, inSector, offset, containsScaled] <;> omega
        rw [hm]
        refine ⟨by decide, ?_⟩
        have hc : (univ : Finset (Fin 6)).card = 6 := by decide
        rw [hc]
        norm_num [Tile.isCorner] <;> omega
    · have hm : planeMask ⟨true, i, j, s⟩ (u, v) = ∅ := by
        ext k
        fin_cases k <;> simp [planeMask, inSector, offset, containsScaled] <;> omega
      rw [hm]
      refine ⟨by decide, ?_⟩
      have hc : (∅ : Finset (Fin 6)).card = 0 := by decide
      rw [hc]
      norm_num [Tile.isCorner] <;> omega

private def boundaryRay (part : Finset (Fin 6)) (k : Fin 6) : Prop :=
  (k - 1 ∈ part ∧ k ∉ part) ∨ (k ∈ part ∧ k - 1 ∉ part)

private instance (part : Finset (Fin 6)) (k : Fin 6) : Decidable (boundaryRay part k) := by
  unfold boundaryRay
  infer_instance

private def layoutRay (layout : Finset (Finset (Fin 6))) (k : Fin 6) : Prop :=
  ∃ part ∈ layout, boundaryRay part k

private instance (layout : Finset (Finset (Fin 6))) (k : Fin 6) :
    Decidable (layoutRay layout k) := by
  unfold layoutRay
  infer_instance

private def corners (layout : Finset (Finset (Fin 6))) : ℕ :=
  (layout.filter fun part => part.card = 1).card

private def endpointAxes (layout : Finset (Finset (Fin 6))) :=
  (univ : Finset (Fin 3)).filter fun axis =>
    let k : Fin 6 := ⟨axis.val, by omega⟩
    (layoutRay layout k ∧ ¬ layoutRay layout (k + 3)) ∨
    (layoutRay layout (k + 3) ∧ ¬ layoutRay layout k)

private def coversLayout (outer : Finset (Fin 6)) (layout : Finset (Finset (Fin 6))) : Prop :=
  ∀ k : Fin 6, (layout.filter fun part => k ∈ part).card = if k ∈ outer then 1 else 0

private instance (outer : Finset (Fin 6)) (layout : Finset (Finset (Fin 6))) :
    Decidable (coversLayout outer layout) := by
  unfold coversLayout
  infer_instance

private def enumerateLayouts : List (Finset (Fin 6)) → Finset (Fin 6) →
    Finset (Finset (Finset (Fin 6)))
  | [], todo => if todo = ∅ then {∅} else ∅
  | part :: parts, todo =>
    enumerateLayouts parts todo ∪
      (if part ⊆ todo then
        (enumerateLayouts parts (todo \ part)).image (insert part)
      else ∅)

private theorem enum_layout_complete (parts : List (Finset (Fin 6))) :
    ∀ (todo : Finset (Fin 6)) (layout : Finset (Finset (Fin 6))),
      layout ⊆ parts.toFinset → coversLayout todo layout →
      layout ∈ enumerateLayouts parts todo := by
  induction parts with
  | nil =>
    intro todo layout hsub hcover
    have hl : layout = ∅ := subset_empty.mp (by simpa using hsub)
    subst layout
    have ht : todo = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro k hk
      have he := hcover k
      simp [hk] at he
    simp [enumerateLayouts, ht]
  | cons part parts ih =>
    intro todo layout hsub hcover
    by_cases hp : part ∈ layout
    · have ht : part ⊆ todo := by
        intro k hk
        by_contra hn
        have hpos : 0 < (layout.filter fun p => k ∈ p).card :=
          card_pos.mpr ⟨part, mem_filter.mpr ⟨hp, hk⟩⟩
        simpa [hcover k, hn] using hpos
      have hsub' : layout.erase part ⊆ parts.toFinset := by
        intro x hx
        obtain ⟨hne, hx⟩ := mem_erase.mp hx
        simpa [hne] using hsub hx
      have hcover' : coversLayout (todo \ part) (layout.erase part) := by
        intro k
        have he : layout.erase part = (insert part (layout.erase part)).erase part := by
          rw [insert_erase hp]
        by_cases hk : k ∈ part
        · have hf : layout.filter (fun p => k ∈ p) = {part} := by
            have hcard : (layout.filter fun p => k ∈ p).card = 1 := by
              simpa [ht hk] using hcover k
            have hmem : part ∈ layout.filter fun p => k ∈ p := mem_filter.mpr ⟨hp, hk⟩
            exact (card_eq_one.mp hcard).elim fun q hq => by
              have hpq : part = q := by simpa [hq] using hmem
              simpa [hpq] using hq
          have hz : (layout.erase part).filter (fun p => k ∈ p) = ∅ := by
            apply eq_empty_iff_forall_notMem.mpr
            intro x hx
            obtain ⟨hh, hs⟩ := mem_filter.mp hx
            obtain ⟨hne, hmem⟩ := mem_erase.mp hh
            have hh' : x ∈ layout.filter fun p => k ∈ p := mem_filter.mpr ⟨hmem, hs⟩
            exact hne (by simpa [hf] using hh')
          simp [hz, hk]
        · have hh : (layout.erase part).filter (fun p => k ∈ p) =
              layout.filter (fun p => k ∈ p) := by
            ext x
            by_cases heq : x = part
            · subst x
              simp [hk]
            · simp [heq]
          simp [hh, hk, hcover k]
      have htail := ih _ _ hsub' hcover'
      rw [enumerateLayouts, if_pos ht, mem_union]
      exact Or.inr (mem_image.mpr ⟨layout.erase part, htail, insert_erase hp⟩)
    · have hsub' : layout ⊆ parts.toFinset := by
        intro x hx
        have hn : x ≠ part := fun h => hp (h ▸ hx)
        simpa [hn] using hsub hx
      rw [enumerateLayouts, mem_union]
      exact Or.inl (ih _ _ hsub' hcover)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked_layouts :
    ∀ outer ∈ masks, ∀ layout ∈ enumerateLayouts layoutParts outer,
      coversLayout outer layout → corners layout < 6 →
      corners layout ≤ 3 ∧ (0 < corners layout → 2 ≤ (endpointAxes layout).card) ∧
      (outer.card = 1 → corners layout = 1) := by
  -- Check only the enumerated masks and layouts. The generic finite-type instance
  -- can enumerate all finsets of these types before testing membership.
  refine @of_decide_eq_true _ ?_ ?_
  · refine @Finset.decidableDforallFinset _ masks _ ?_
    intro outer _
    refine @Finset.decidableDforallFinset _ (enumerateLayouts layoutParts outer) _ ?_
    intro layout _
    infer_instance
  · decide +kernel

private theorem local_bound (layout : Finset (Finset (Fin 6))) (hl : layout ∈ (masks.erase ∅).powerset)
    (outer : Finset (Fin 6)) (ho : outer ∈ masks) (hcover : coversLayout outer layout)
    (hcorner : corners layout < 6) :
    corners layout ≤ 3 ∧ (0 < corners layout → 2 ≤ (endpointAxes layout).card) ∧
      (outer.card = 1 → corners layout = 1) := by
  apply checked_layouts outer ho layout _ hcover hcorner
  exact enum_layout_complete _ _ _ (by simpa only [layoutParts_toFinset] using mem_powerset.mp hl) hcover

private def outerTile (m : ℕ) : Tile := ⟨false, 0, 0, m⟩

private theorem sector_inside_of_fits {t : Tile} {m : ℕ} {p : ℕ × ℕ} {k : Fin 6}
    (ht : t.fits m) (hs : inSector t p k) : inSector (outerTile m) p k := by
  obtain ⟨d, i, j, s⟩ := t
  cases d <;> simp [Tile.fits, inSector, containsScaled, outerTile] at ht hs ⊢ <;> omega

private theorem sector_location {m : ℕ} {p : ℕ × ℕ} {k : Fin 6}
    (hk : inSector (outerTile m) p k) :
    ∃ u v : ℕ, ∃ d : Bool, u + v + (if d then 2 else 1) ≤ m ∧
      ∀ t : Tile, inSector t p k ↔ t.containsCell u v d := by
  obtain ⟨i, j⟩ := p
  fin_cases k
  · refine ⟨i, j, false, ?_, ?_⟩
    · simp [inSector, outerTile, containsScaled, offset] at hk ⊢
      omega
    · intro t
      rw [contains_cell_iff]
      rfl
  · refine ⟨i - 1, j, true, ?_, ?_⟩
    · simp [inSector, outerTile, containsScaled, offset] at hk ⊢
      omega
    · intro t
      rw [contains_cell_iff]
      obtain ⟨d, u, v, s⟩ := t
      cases d <;> simp [inSector, outerTile, containsScaled, offset] at hk ⊢ <;> omega
  · refine ⟨i - 1, j, false, ?_, ?_⟩
    · simp [inSector, outerTile, containsScaled, offset] at hk ⊢
      omega
    · intro t
      rw [contains_cell_iff]
      obtain ⟨d, u, v, s⟩ := t
      cases d <;> simp [inSector, outerTile, containsScaled, offset] at hk ⊢ <;> omega
  · refine ⟨i - 1, j - 1, true, ?_, ?_⟩
    · simp [inSector, outerTile, containsScaled, offset] at hk ⊢
      omega
    · intro t
      rw [contains_cell_iff]
      obtain ⟨d, u, v, s⟩ := t
      cases d <;> simp [inSector, outerTile, containsScaled, offset] at hk ⊢ <;> omega
  · refine ⟨i, j - 1, false, ?_, ?_⟩
    · simp [inSector, outerTile, containsScaled, offset] at hk ⊢
      omega
    · intro t
      rw [contains_cell_iff]
      obtain ⟨d, u, v, s⟩ := t
      cases d <;> simp [inSector, outerTile, containsScaled, offset] at hk ⊢ <;> omega
  · refine ⟨i, j - 1, true, ?_, ?_⟩
    · simp [inSector, outerTile, containsScaled, offset] at hk ⊢
      omega
    · intro t
      rw [contains_cell_iff]
      obtain ⟨d, u, v, s⟩ := t
      cases d <;> simp [inSector, outerTile, containsScaled, offset] at hk ⊢ <;> omega

private def occupied (tiles : Finset Tile) (p : ℕ × ℕ) :=
  tiles.filter fun t => (planeMask t p).Nonempty

private def layoutAt (tiles : Finset Tile) (p : ℕ × ℕ) :=
  (occupied tiles p).image fun t => planeMask t p

private theorem mask_mem {t : Tile} {p : ℕ × ℕ} {k : Fin 6} :
    k ∈ planeMask t p ↔ inSector t p k := by
  simp [planeMask]

private theorem layout_ray_iff (tiles : Finset Tile) (p : ℕ × ℕ) (k : Fin 6) :
    layoutRay (layoutAt tiles p) k ↔ ∃ t ∈ tiles, coversRay t p k := by
  constructor
  · rintro ⟨part, hpart, hr⟩
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hpart
    exact ⟨t, (mem_filter.mp ht).1,
      (coversRay_iff t p k).mpr (by simpa only [boundaryRay, mask_mem] using hr)⟩
  · rintro ⟨t, ht, hr⟩
    have hb := (coversRay_iff t p k).mp hr
    have hn : (planeMask t p).Nonempty := by
      rcases hb with hb | hb
      · exact ⟨k - 1, mask_mem.mpr hb.1⟩
      · exact ⟨k, mask_mem.mpr hb.1⟩
    exact ⟨planeMask t p, mem_image.mpr ⟨t, mem_filter.mpr ⟨ht, hn⟩, rfl⟩,
      by simpa only [boundaryRay, mask_mem] using hb⟩

private structure ValidTiling (tiles : Finset Tile) (m : ℕ) : Prop where
  fits : ∀ t ∈ tiles, t.fits m
  cover : ∀ (u v : ℕ) (down : Bool), u + v + (if down then 2 else 1) ≤ m →
    ∃! t : Tile, t ∈ tiles ∧ t.containsCell u v down

private theorem sector_unique {tiles : Finset Tile} {m : ℕ} (h : ValidTiling tiles m)
    (p : ℕ × ℕ) (k : Fin 6) (hk : inSector (outerTile m) p k) :
    ∃! t : Tile, t ∈ tiles ∧ inSector t p k := by
  obtain ⟨u, v, d, hcell, hiff⟩ := sector_location hk
  exact (existsUnique_congr (fun t => and_congr_right' (hiff t).symm)).mp (h.cover u v d hcell)

private theorem occupied_injective {tiles : Finset Tile} {m : ℕ}
    (h : ValidTiling tiles m) (p : ℕ × ℕ) :
    Set.InjOn (fun t => planeMask t p) (occupied tiles p : Set Tile) := by
  intro a ha b hb hab
  obtain ⟨ha', k, hk⟩ := mem_filter.mp (show a ∈ occupied tiles p from ha)
  have haSector := mask_mem.mp hk
  have hout := sector_inside_of_fits (h.fits a ha') haSector
  obtain ⟨t, htp, htuniq⟩ := sector_unique h p k hout
  have hb' := (mem_filter.mp (show b ∈ occupied tiles p from hb)).1
  change planeMask a p = planeMask b p at hab
  have hbSector : inSector b p k := mask_mem.mp (hab ▸ hk)
  exact (htuniq a ⟨ha', haSector⟩).trans (htuniq b ⟨hb', hbSector⟩).symm

private theorem layout_covers {tiles : Finset Tile} {m : ℕ} (h : ValidTiling tiles m)
    (p : ℕ × ℕ) : coversLayout (planeMask (outerTile m) p) (layoutAt tiles p) := by
  intro k
  by_cases hk : inSector (outerTile m) p k
  · rw [if_pos (mask_mem.mpr hk)]
    obtain ⟨t, ⟨ht, htsec⟩, huniq⟩ := sector_unique h p k hk
    apply card_eq_one.mpr
    refine ⟨planeMask t p, ?_⟩
    ext part
    simp only [mem_filter, layoutAt, mem_image, mem_singleton]
    constructor
    · rintro ⟨⟨u, hu, rfl⟩, hku⟩
      rw [huniq u ⟨(mem_filter.mp hu).1, mask_mem.mp hku⟩]
    · rintro rfl
      exact ⟨⟨t, mem_filter.mpr ⟨ht, k, mask_mem.mpr htsec⟩, rfl⟩, mask_mem.mpr htsec⟩
  · rw [if_neg (fun h => hk (mask_mem.mp h)), card_eq_zero]
    apply eq_empty_iff_forall_notMem.mpr
    rintro part hpart
    obtain ⟨hp, hkp⟩ := mem_filter.mp hpart
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hp
    exact hk (sector_inside_of_fits (h.fits t (mem_filter.mp ht).1) (mask_mem.mp hkp))

private theorem layout_in_masks {tiles : Finset Tile} {m : ℕ} (h : ValidTiling tiles m)
    (p : ℕ × ℕ) : layoutAt tiles p ∈ (masks.erase ∅).powerset := by
  apply mem_powerset.mpr
  intro part hpart
  obtain ⟨t, ht, rfl⟩ := mem_image.mp hpart
  obtain ⟨ht, hn⟩ := mem_filter.mp ht
  exact mem_erase.mpr ⟨hn.ne_empty, (planeMask_classify t p (h.fits t ht).1).1⟩

private def cornerFiber (tiles : Finset Tile) (p : ℕ × ℕ) : Finset Tile :=
  tiles.filter fun t => t.isCorner p

private theorem cornerFiber_classical (tiles : Finset Tile) (p : ℕ × ℕ) :
    cornerFiber tiles p = @Finset.filter _ (fun t => t.isCorner p) (Classical.decPred _) tiles := by
  ext t
  simp [cornerFiber]

private theorem separated_corner_bound {tiles : Finset Tile} (h : IsSeparated tiles)
    (p : ℕ × ℕ) : (cornerFiber tiles p).card < 6 := by
  rw [cornerFiber_classical]
  exact h.1 p

private theorem layout_corners {tiles : Finset Tile} {m : ℕ} (h : ValidTiling tiles m)
    (p : ℕ × ℕ) :
    corners (layoutAt tiles p) = (cornerFiber tiles p).card := by
  classical
  have hsub : cornerFiber tiles p ⊆ occupied tiles p := by
    intro t ht
    obtain ⟨ht, hc⟩ := mem_filter.mp ht
    have hc := (planeMask_classify t p (h.fits t ht).1).2.mp hc
    exact mem_filter.mpr ⟨ht, card_pos.mp (by omega)⟩
  have inj := (occupied_injective h p).mono (show
      (↑(cornerFiber tiles p) : Set Tile) ⊆ occupied tiles p from hsub)
  unfold corners
  rw [← card_image_of_injOn inj]
  congr 1
  ext part
  constructor
  · intro hp
    obtain ⟨hp, hc⟩ := mem_filter.mp hp
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hp
    have ht := (mem_filter.mp ht).1
    exact mem_image.mpr ⟨t, mem_filter.mpr ⟨ht,
      (planeMask_classify t p (h.fits t ht).1).2.mpr hc⟩, rfl⟩
  · intro hp
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hp
    obtain ⟨ht', hc⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨mem_image.mpr ⟨t, hsub ht, rfl⟩,
      (planeMask_classify t p (h.fits t ht').1).2.mp hc⟩

private theorem vertex_bound {tiles : Finset Tile} {m : ℕ} (hm : 0 < m)
    (h : ValidTiling tiles m) (hsep : IsSeparated tiles) (p : ℕ × ℕ) :
    (cornerFiber tiles p).card ≤ 3 ∧
      (0 < (cornerFiber tiles p).card →
        2 ≤ (endpointAxes (layoutAt tiles p)).card) ∧
      ((outerTile m).isCorner p → (cornerFiber tiles p).card = 1) := by
  have ho := planeMask_classify (outerTile m) p hm
  have hc := layout_corners h p
  simpa only [hc, ← ho.2] using
    local_bound _ (layout_in_masks h p) _ ho.1 (layout_covers h p) (hc ▸ separated_corner_bound hsep p)

private def axisOf (a : Fin 3) : Axis := ![.fixedY, .fixedX, .fixedSum] a

private def lineOf (a : Fin 3) (p : ℕ × ℕ) : ℕ := ![p.2, p.1, p.1 + p.2] a

private def indexOn (a : Fin 3) (p : ℕ × ℕ) : ℕ := ![p.1, p.2, p.1] a

private def edgeAhead (tiles : Finset Tile) (p : ℕ × ℕ) (a : Fin 3) : Prop :=
  coveredEdge tiles (axisOf a) (lineOf a p) (indexOn a p)

private def edgeBehind (tiles : Finset Tile) (p : ℕ × ℕ) (a : Fin 3) : Prop :=
  0 < indexOn a p ∧ coveredEdge tiles (axisOf a) (lineOf a p) (indexOn a p - 1)

private theorem axis_endpoint_iff (tiles : Finset Tile) (p : ℕ × ℕ) (a : Fin 3) :
    a ∈ endpointAxes (layoutAt tiles p) ↔
      (edgeAhead tiles p a ∧ ¬ edgeBehind tiles p a) ∨
      (edgeBehind tiles p a ∧ ¬ edgeAhead tiles p a) := by
  simp only [endpointAxes, mem_filter, mem_univ, true_and, layout_ray_iff]
  have hdiag (x y : ℕ) :
      coveredEdge tiles .fixedSum (x + y) x → 0 < y := by
    rintro ⟨t, _, ht⟩
    simp [Tile.coversEdge] at ht
    omega
  obtain ⟨x, y⟩ := p
  fin_cases a
  · by_cases hx : 0 < x <;>
      simp [coversRay, edgeAhead, edgeBehind, coveredEdge, axisOf, lineOf, indexOn, hx]
  · by_cases hy : 0 < y <;>
      simp [coversRay, edgeAhead, edgeBehind, coveredEdge, axisOf, lineOf, indexOn, hy]
  · let F := coveredEdge tiles .fixedSum (x+y) x
    let G := 0 < x ∧ coveredEdge tiles .fixedSum (x+y) (x-1)
    have hf : (∃ t ∈ tiles, 0 < y ∧ t.coversEdge .fixedSum (x+y) x) ↔ F := by
      change _ ↔ coveredEdge tiles .fixedSum (x+y) x
      constructor
      · rintro ⟨t,ht,_,hc⟩
        exact ⟨t,ht,hc⟩
      · rintro ⟨t,ht,hc⟩
        exact ⟨t,ht,hdiag x y ⟨t,ht,hc⟩,hc⟩
    have hg : (∃ t ∈ tiles, 0 < x ∧ t.coversEdge .fixedSum (x+y) (x-1)) ↔ G := by
      change _ ↔ 0 < x ∧ coveredEdge tiles .fixedSum (x+y) (x-1)
      constructor
      · rintro ⟨t,ht,hx,hc⟩
        exact ⟨hx,t,ht,hc⟩
      · rintro ⟨hx,t,ht,hc⟩
        exact ⟨t,ht,hx,hc⟩
    have h1 : (∃ t ∈ tiles, coversRay t (x,y) (2 : Fin 6)) ↔ G := hg
    have h2 : (∃ t ∈ tiles, coversRay t (x,y) (5 : Fin 6)) ↔ F := hf
    change (((∃ t ∈ tiles, coversRay t (x,y) 2) ∧ ¬ (∃ t ∈ tiles, coversRay t (x,y) 5)) ∨
      ((∃ t ∈ tiles, coversRay t (x,y) 5) ∧ ¬ (∃ t ∈ tiles, coversRay t (x,y) 2))) ↔
      (F ∧ ¬ G) ∨ (G ∧ ¬ F)
    simp only [h1, h2, or_comm]

private def lineCode (a : Fin 3) (p : ℕ × ℕ) : ℕ :=
  if a = 2 then lineOf a p - 1 else lineOf a p

private theorem used_line_bound {tiles : Finset Tile} {m : ℕ} (h : ValidTiling tiles m)
    {a : Fin 3} {p : ℕ × ℕ} (hp : a ∈ endpointAxes (layoutAt tiles p)) :
    lineCode a p < m ∧ (a = 2 → 0 < lineOf a p) := by
  rcases (axis_endpoint_iff tiles p a).mp hp with ⟨⟨t, ht, he⟩, _⟩ | ⟨⟨_, t, ht, he⟩, _⟩
  all_goals
    have hf := h.fits t ht
    obtain ⟨x, y⟩ := p
    obtain ⟨d, i, j, s⟩ := t
    fin_cases a <;> cases d <;>
      simp [Tile.fits, Tile.coversEdge, axisOf, lineOf, lineCode] at hf he ⊢ <;> omega

private theorem endpoint_on_line_unique {tiles : Finset Tile} (h : IsSeparated tiles)
    {p q : ℕ × ℕ} {a : Fin 3}
    (hp : a ∈ endpointAxes (layoutAt tiles p)) (hq : a ∈ endpointAxes (layoutAt tiles q))
    (hline : lineOf a p = lineOf a q)
    (hdirection : edgeAhead tiles p a ↔ edgeAhead tiles q a) : p = q := by
  have hm : indexOn a p = indexOn a q := by
    wlog horder : indexOn a p ≤ indexOn a q generalizing p q
    · exact (this hq hp hline.symm hdirection.symm (by omega)).symm
    have hor := (axis_endpoint_iff tiles p a).mp hp
    have hor' := (axis_endpoint_iff tiles q a).mp hq
    by_contra! hne
    have hl : indexOn a p < indexOn a q := by omega
    rcases hor with ⟨hap, hbp⟩ | ⟨hbp, hap⟩
    · have haq := hdirection.mp hap
      have hbq : ¬ edgeBehind tiles q a := by tauto
      apply hbq
      refine ⟨by omega, ?_⟩
      unfold edgeAhead at hap haq
      rw [← hline] at haq ⊢
      exact h.2 _ _ _ _ _ (by omega) (by omega) hap haq
    · have haq : ¬ edgeAhead tiles q a := fun he => hap (hdirection.mpr he)
      have hbq : edgeBehind tiles q a := by tauto
      apply hap
      unfold edgeBehind at hbp hbq
      rw [← hline] at hbq
      exact h.2 _ _ _ _ _ (by omega : indexOn a p - 1 ≤ indexOn a p)
        (by omega : indexOn a p ≤ indexOn a q - 1) hbp.2 hbq.2
  obtain ⟨x, y⟩ := p
  obtain ⟨u, v⟩ := q
  fin_cases a <;> simp [lineOf, indexOn] at hline hm ⊢ <;> omega

private def tileCorners (t : Tile) : Finset (ℕ × ℕ) :=
  {(t.i + t.s, t.j), (t.i, t.j + t.s),
    if t.down then (t.i + t.s, t.j + t.s) else (t.i, t.j)}

private theorem tile_corner_mem {t : Tile} {p : ℕ × ℕ} :
    p ∈ tileCorners t ↔ t.isCorner p := by
  simp [tileCorners, Tile.isCorner]

private theorem tile_corner_card {t : Tile} (hs : 0 < t.s) : (tileCorners t).card = 3 := by
  obtain ⟨d, i, j, s⟩ := t
  have hs' : 0 < s := hs
  have hsne : s ≠ 0 := by omega
  have ha : i + s ≠ i := by omega
  have hb : j + s ≠ j := by omega
  cases d <;> simp only [tileCorners, Bool.false_eq_true, if_false, if_true] <;>
    apply card_triple_eq_three_iff.mpr <;>
    simp [Prod.mk.injEq, hsne]

private def cornerPoints (tiles : Finset Tile) : Finset (ℕ × ℕ) :=
  tiles.biUnion tileCorners

private theorem corner_points_card_le {tiles : Finset Tile} {m : ℕ} (hm : 0 < m)
    (h : ValidTiling tiles m) (hsep : IsSeparated tiles) :
    (cornerPoints tiles).card ≤ 3 * m := by
  classical
  let E := (cornerPoints tiles).sigma fun p => endpointAxes (layoutAt tiles p)
  have lower : 2 * (cornerPoints tiles).card ≤ E.card := by
    rw [card_sigma]
    have ht : 2 * (cornerPoints tiles).card = ∑ _ ∈ cornerPoints tiles, 2 := by
      simp [Nat.mul_comm]
    rw [ht]
    apply sum_le_sum
    intro p hp
    obtain ⟨t, ht, htp⟩ := mem_biUnion.mp hp
    apply (vertex_bound hm h hsep p).2.1
    exact card_pos.mpr ⟨t, mem_filter.mpr ⟨ht, tile_corner_mem.mp htp⟩⟩
  let encode : (Σ _ : ℕ × ℕ, Fin 3) → Fin 3 × Fin m × Bool :=
    fun w => (w.2, ⟨lineCode w.2 w.1 % m, Nat.mod_lt _ hm⟩,
      decide (edgeAhead tiles w.1 w.2))
  have upper : E.card ≤ 3 * m * 2 := by
    calc
      E.card ≤ (univ : Finset (Fin 3 × Fin m × Bool)).card := by
        apply card_le_card_of_injOn encode (fun _ _ => mem_univ _)
        rintro ⟨p, a⟩ hp ⟨q, b⟩ hq he
        have hab : a = b := congrArg Prod.fst he
        subst b
        have hp' : a ∈ endpointAxes (layoutAt tiles p) := (mem_sigma.mp hp).2
        have hq' : a ∈ endpointAxes (layoutAt tiles q) := (mem_sigma.mp hq).2
        have hf := used_line_bound h hp'
        have hg := used_line_bound h hq'
        have hcode : lineCode a p = lineCode a q := by
          have h' := congrArg (fun w : Fin 3 × Fin m × Bool => w.2.1.val) he
          simpa [encode, Nat.mod_eq_of_lt hf.1, Nat.mod_eq_of_lt hg.1] using h'
        have hline : lineOf a p = lineOf a q := by
          by_cases ha : a = 2
          · simp only [lineCode, if_pos ha] at hcode
            have hp'' := hf.2 ha
            have hq'' := hg.2 ha
            omega
          · simpa [lineCode, ha] using hcode
        have hdir : edgeAhead tiles p a ↔ edgeAhead tiles q a := by
          have h' := congrArg (fun w : Fin 3 × Fin m × Bool => w.2.2) he
          simpa [encode, decide_eq_decide] using h'
        have hpeq : p = q := endpoint_on_line_unique hsep hp' hq' hline hdir
        subst q
        rfl
      _ = _ := by simp [Nat.mul_assoc]
  omega

private theorem separated_tile_bound {tiles : Finset Tile} {m : ℕ} (hm : 0 < m)
    (h : ValidTiling tiles m) (hsep : IsSeparated tiles) : tiles.card + 2 ≤ 3 * m := by
  classical
  let P := cornerPoints tiles
  let B := tileCorners (outerTile m)
  let c := fun p : ℕ × ℕ => (cornerFiber tiles p).card
  have hBcard : B.card = 3 := tile_corner_card (show 0 < (outerTile m).s from hm)
  have hBc (p : ℕ × ℕ) (hp : p ∈ B) : c p = 1 :=
    (vertex_bound hm h hsep p).2.2 (tile_corner_mem.mp hp)
  have hBP : B ⊆ P := by
    intro p hp
    have hcp : 0 < c p := by rw [hBc p hp]; decide
    obtain ⟨t, ht⟩ := card_pos.mp hcp
    obtain ⟨ht, hc⟩ := mem_filter.mp ht
    exact mem_biUnion.mpr ⟨t, ht, tile_corner_mem.mpr hc⟩
  have hsum : ∑ p ∈ P, c p = 3 * tiles.card := by
    calc
      (∑ p ∈ P, c p) = ∑ p ∈ P, ∑ t ∈ tiles, if t.isCorner p then 1 else 0 := by
        apply sum_congr rfl
        intro p hp
        change (cornerFiber tiles p).card = _
        rw [card_eq_sum_ones]
        exact sum_filter _ _
      _ = ∑ t ∈ tiles, ∑ p ∈ P, if t.isCorner p then 1 else 0 := sum_comm
      _ = ∑ _ ∈ tiles, 3 := by
        apply sum_congr rfl
        intro t ht
        rw [← sum_filter, ← card_eq_sum_ones]
        have heq : P.filter (fun p => t.isCorner p) = tileCorners t := by
          ext p
          rw [mem_filter, tile_corner_mem]
          exact ⟨fun h => h.2, fun h => ⟨mem_biUnion.mpr ⟨t, ht, tile_corner_mem.mpr h⟩, h⟩⟩
        rw [heq, tile_corner_card (h.fits t ht).1]
      _ = _ := by simp [Nat.mul_comm]
  have hrest : ∑ p ∈ P \ B, c p ≤ 3 * (P \ B).card := by
    have ht : 3 * (P \ B).card = ∑ _ ∈ P \ B, 3 := by simp [Nat.mul_comm]
    rw [ht]
    apply sum_le_sum
    intro p _
    exact (vertex_bound hm h hsep p).1
  have hborder : ∑ p ∈ B, c p = B.card := by
    rw [card_eq_sum_ones]
    exact sum_congr rfl hBc
  have hsplit := sum_sdiff hBP (f := c)
  have hcount := card_sdiff_add_card_eq_card hBP
  have hP : P.card ≤ 3 * m := corner_points_card_le hm h hsep
  omega

private theorem unit_contains {i j u v : ℕ} {d e : Bool} :
    (cellTile i j d).containsCell u v e ↔ i = u ∧ j = v ∧ d = e := by
  cases d <;> cases e <;> simp [Tile.containsCell, cellTile] <;> omega

private def units (m inner : ℕ) : Finset Tile :=
  (((range m) ×ˢ (range m)) ×ˢ (univ : Finset Bool)).filter
    (fun c => inner < c.1.1 + c.1.2 + (if c.2 then 2 else 1) ∧
      c.1.1 + c.1.2 + (if c.2 then 2 else 1) ≤ m) |>.image
      (fun c => cellTile c.1.1 c.1.2 c.2)

private theorem unit_mem {m inner i j : ℕ} {d : Bool} :
    cellTile i j d ∈ units m inner ↔
      inner < i + j + (if d then 2 else 1) ∧ i + j + (if d then 2 else 1) ≤ m := by
  constructor
  · intro h
    obtain ⟨⟨⟨u, v⟩, e⟩, hmem, he⟩ := mem_image.mp h
    have hc := (mem_filter.mp hmem).2
    change cellTile u v e = cellTile i j d at he
    simp only [cellTile, Tile.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl, -⟩ := he
    exact hc
  · intro h
    have hp : 0 < (if d then 2 else 1 : ℕ) := by cases d <;> decide
    exact mem_image.mpr ⟨((i,j),d), mem_filter.mpr
      ⟨mem_product.mpr ⟨mem_product.mpr ⟨mem_range.mpr (show i < m by omega),
        mem_range.mpr (show j < m by omega)⟩, mem_univ d⟩, h⟩, rfl⟩

private theorem unit_form {m inner : ℕ} {t : Tile} (ht : t ∈ units m inner) :
    ∃ i j : ℕ, ∃ d : Bool, t = cellTile i j d := by
  obtain ⟨⟨⟨u, v⟩, d⟩, _, rfl⟩ := mem_image.mp ht
  exact ⟨u, v, d, rfl⟩

private theorem strip_valid {m inner : ℕ} (hi : 0 < inner) (hle : inner ≤ m) :
    ValidTiling (insert (outerTile inner) (units m inner)) m := by
  constructor
  · intro t ht
    rcases mem_insert.mp ht with rfl | ht
    · simpa [outerTile, Tile.fits] using And.intro hi hle
    obtain ⟨u, v, d, rfl⟩ := unit_form ht
    have hc := (unit_mem.mp ht).2
    cases d <;> simpa [Tile.fits, cellTile] using And.intro (by decide : 0 < 1) hc
  · intro u v d hcell
    have houter : (outerTile inner).containsCell u v d ↔
        u + v + (if d then 2 else 1) ≤ inner := by simp [outerTile, Tile.containsCell]
    by_cases hin : u + v + (if d then 2 else 1) ≤ inner
    · refine ⟨outerTile inner, ⟨mem_insert_self _ _, houter.mpr hin⟩, ?_⟩
      intro t ht
      rcases mem_insert.mp ht.1 with rfl | ht'
      · rfl
      obtain ⟨i, j, e, rfl⟩ := unit_form ht'
      obtain ⟨rfl,rfl,rfl⟩ := unit_contains.mp ht.2
      have hn := (unit_mem.mp ht').1
      omega
    · have hunit := unit_mem.mpr (And.intro (lt_of_not_ge hin) hcell)
      refine ⟨cellTile u v d, ⟨mem_insert_of_mem hunit,
        unit_contains.mpr ⟨rfl,rfl,rfl⟩⟩, ?_⟩
      intro t ht
      rcases mem_insert.mp ht.1 with rfl | ht'
      · exact (hin (houter.mp ht.2)).elim
      obtain ⟨i, j, e, rfl⟩ := unit_form ht'
      obtain ⟨rfl,rfl,rfl⟩ := unit_contains.mp ht.2
      rfl

private def unitRow (u : ℕ) (d : Bool) : Finset Tile :=
  (range (u + 1)).image fun i => cellTile i (u-i) d

private theorem unit_row_mem {q i j : ℕ} {d e : Bool} :
    cellTile i j d ∈ unitRow q e ↔ i+j = q ∧ d = e := by
  simp only [unitRow, mem_image, mem_range]
  constructor
  · rintro ⟨k,hk,he⟩
    cases he
    exact ⟨by omega, rfl⟩
  · rintro ⟨he, rfl⟩
    exact ⟨i, by omega, by congr 1 <;> omega⟩

private theorem unit_row_card (q : ℕ) (d : Bool) : (unitRow q d).card = q+1 := by
  unfold unitRow
  rw [card_image_of_injective _ (fun _ _ h => congrArg Tile.i h), card_range]

private theorem unit_row_disjoint {p q : ℕ} {d e : Bool} (h : p ≠ q ∨ d ≠ e) :
    Disjoint (unitRow p d) (unitRow q e) := by
  apply disjoint_left.mpr
  intro t ha hb
  obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
  have hpa := (unit_row_mem.mp ha).1
  have hqb := (unit_row_mem.mp hb).1
  exact h.elim (fun h => h (hpa.symm.trans hqb))
    (fun h => h (unit_row_mem.mp hb).2)

private theorem strip_card {m : ℕ} (hm : 4 ≤ m) :
    (insert (outerTile (m-2)) (units m (m-2))).card = 4*m-3 := by
  have hrows : units m (m-2) =
      unitRow (m-1) false ∪ unitRow (m-2) false ∪
        unitRow (m-2) true ∪ unitRow (m-3) true := by
    ext t
    constructor
    · intro ht
      obtain ⟨i,j,d,rfl⟩ := unit_form ht
      have hc := unit_mem.mp ht
      cases d <;> simp only [mem_union, unit_row_mem, Bool.false_eq_true, Bool.true_eq_false,
         and_false, or_false, false_or, true_and, and_true, if_false, if_true] at *
      all_goals omega
    · intro ht
      simp only [mem_union] at ht
      rcases ht with ((ht | ht) | ht) | ht
      all_goals
        obtain ⟨i, hi, rfl⟩ := mem_image.mp ht
        have hle := mem_range.mp hi
        apply unit_mem.mpr
        simp <;> omega
  have hn : outerTile (m-2) ∉ units m (m-2) := by
    intro ht
    obtain ⟨i,j,d,he⟩ := unit_form ht
    have hs : m-2 = 1 := congrArg Tile.s he
    omega
  rw [card_insert_of_notMem hn, hrows, card_union_of_disjoint, card_union_of_disjoint,
      card_union_of_disjoint, unit_row_card, unit_row_card, unit_row_card, unit_row_card]
  · omega
  · exact unit_row_disjoint (.inl (by omega))
  · rw [disjoint_union_left]
    exact ⟨unit_row_disjoint (.inr (by decide)), unit_row_disjoint (.inr (by decide))⟩
  · simp only [disjoint_union_left]
    exact ⟨⟨unit_row_disjoint (.inr (by decide)), unit_row_disjoint (.inr (by decide))⟩,
      unit_row_disjoint (.inl (by omega))⟩

private def smallPatch (i j : ℕ) : Finset Tile :=
  {cellTile i j false, cellTile (i+1) j false, cellTile i (j+1) false, cellTile i j true}

private def largePatch (i j : ℕ) : Tile := ⟨false, i, j, 2⟩

private theorem small_patch_card (i j : ℕ) : (smallPatch i j).card = 4 := by
  have hi : i+1 ≠ i := by omega
  have hj : j+1 ≠ j := by omega
  simp [smallPatch, cellTile, card_insert_of_notMem, hi, hj, eq_comm]

private theorem small_patch_cover {i j u v : ℕ} {d : Bool} :
    cellTile u v d ∈ smallPatch i j ↔ (largePatch i j).containsCell u v d := by
  cases d <;> simp [smallPatch, cellTile, largePatch, Tile.containsCell] <;> omega

private theorem fits_some_cell {t : Tile} {m : ℕ} (ht : t.fits m) :
    ∃ u v : ℕ, ∃ d : Bool, u + v + (if d then 2 else 1) ≤ m ∧ t.containsCell u v d := by
  rcases t with ⟨d, i, j, s⟩
  cases d
  · refine ⟨i,j,false,?_⟩
    simp [Tile.fits] at ht
    simp [Tile.containsCell]
    omega
  · refine ⟨i+s-1,j,true,?_⟩
    simp [Tile.fits] at ht
    simp [Tile.containsCell]
    omega

private theorem patch_same_cover (i j u v : ℕ) (d : Bool) :
    ((smallPatch i j).filter fun t => t.containsCell u v d).card =
      (({largePatch i j} : Finset Tile).filter fun t => t.containsCell u v d).card := by
  classical
  have heq : (smallPatch i j).filter (fun t => t.containsCell u v d) =
      if cellTile u v d ∈ smallPatch i j then {cellTile u v d} else ∅ := by
    by_cases hm : cellTile u v d ∈ smallPatch i j <;> simp only [if_pos, if_neg, hm]
    · ext t
      constructor
      · intro ht
        obtain ⟨ht', hcover⟩ := mem_filter.mp ht
        rcases (show t = cellTile u v d from by
          simp only [smallPatch, mem_insert, mem_singleton] at ht'
          rcases ht' with rfl | rfl | rfl | rfl <;>
            obtain ⟨rfl,rfl,rfl⟩ := unit_contains.mp hcover <;> rfl) with rfl
        simp
      · intro ht
        rcases mem_singleton.mp ht with rfl
        exact mem_filter.mpr ⟨hm, unit_contains.mpr ⟨rfl,rfl,rfl⟩⟩
    · apply eq_empty_iff_forall_notMem.mpr
      intro t ht
      obtain ⟨ht', hcover⟩ := mem_filter.mp ht
      simp only [smallPatch, mem_insert, mem_singleton] at ht'
      rcases ht' with rfl | rfl | rfl | rfl <;>
        obtain ⟨rfl,rfl,rfl⟩ := unit_contains.mp hcover <;> exact hm (mem_filter.mp ht).1
  rw [heq]
  by_cases hc : (largePatch i j).containsCell u v d
  · simp [filter_singleton, hc, small_patch_cover.mpr hc]
  · have hn : cellTile u v d ∉ smallPatch i j := fun hh => hc (small_patch_cover.mp hh)
    simp [filter_singleton, hc, hn]

private theorem cover_card_iff {tiles : Finset Tile} {u v : ℕ} {d : Bool}
    [DecidablePred fun t : Tile => t.containsCell u v d] :
    (tiles.filter fun t => t.containsCell u v d).card = 1 ↔
      ∃! t : Tile, t ∈ tiles ∧ t.containsCell u v d := by
  constructor
  · intro h
    obtain ⟨t, ht⟩ := card_eq_one.mp h
    refine ⟨t, ?_, fun x hx => ?_⟩
    · apply mem_filter.mp
      rw [ht]
      exact mem_singleton_self _
    · have hmem : x ∈ tiles.filter (fun t => t.containsCell u v d) :=
        mem_filter.mpr hx
      rw [ht] at hmem
      exact mem_singleton.mp hmem
  · rintro ⟨t, ht, huniq⟩
    apply card_eq_one.mpr
    refine ⟨t, ?_⟩
    ext y
    simp only [mem_filter, mem_singleton]
    exact ⟨fun h => huniq _ h, by rintro rfl; exact ht⟩

private theorem partition_replace {m : ℕ} {tiles old new : Finset Tile}
    (h : ValidTiling tiles m) (hsub : old ⊆ tiles) (hnew : ∀ t ∈ new, t.fits m)
    (heq : ∀ u v : ℕ, ∀ d : Bool,
      (old.filter fun t => t.containsCell u v d).card =
        (new.filter fun t => t.containsCell u v d).card) :
    ValidTiling ((tiles \ old) ∪ new) m ∧
      ((tiles \ old) ∪ new).card = tiles.card - old.card + new.card := by
  classical
  have hd : Disjoint (tiles \ old) new := by
    apply disjoint_left.mpr
    intro t ht ht'
    obtain ⟨ht, hnt⟩ := mem_sdiff.mp ht
    obtain ⟨u,v,d,hu,hc⟩ := fits_some_cell (hnew t ht')
    have hpos : 0 < (new.filter fun t => t.containsCell u v d).card :=
      card_pos.mpr ⟨t, mem_filter.mpr ⟨ht',hc⟩⟩
    rw [← heq] at hpos
    obtain ⟨t', ht'⟩ := card_pos.mp hpos
    obtain ⟨ht', hc'⟩ := mem_filter.mp ht'
    obtain ⟨q, hq, huniq⟩ := h.cover u v d hu
    have hsame := (huniq _ ⟨ht,hc⟩).trans (huniq _ ⟨hsub ht', hc'⟩).symm
    exact hnt (hsame.symm ▸ ht')
  refine ⟨⟨?_,?_⟩, ?_⟩
  · intro t ht
    exact (mem_union.mp ht).elim (fun ht => h.fits t (mem_sdiff.mp ht).1) (hnew t)
  · intro u v d hu
    apply cover_card_iff.mp
    have horig := cover_card_iff.mpr (h.cover u v d hu)
    rw [filter_union, card_union_of_disjoint (hd.mono (filter_subset _ _) (filter_subset _ _)),
      ← heq]
    have hdis : Disjoint (tiles \ old) old := disjoint_sdiff_self_left
    have hoff : (tiles \ old) ∪ old = tiles := sdiff_union_of_subset hsub
    calc
      _ = (((tiles \ old) ∪ old).filter fun t => t.containsCell u v d).card := by
        rw [filter_union, card_union_of_disjoint
          (hdis.mono (filter_subset _ _) (filter_subset _ _))]
      _ = 1 := by rwa [hoff]
  · rw [card_union_of_disjoint hd, card_sdiff_of_subset hsub]

private def stripWithPatches (m : ℕ) : ℕ → Finset Tile
  | 0 => insert (outerTile (m-2)) (units m (m-2))
  | k+1 =>
    let x := 2*k
    let y := m-2-x
    (stripWithPatches m k \ smallPatch x y) ∪ {largePatch x y}

private theorem strip_unit_remains {m : ℕ} {u v : ℕ} {d : Bool}
    (h : cellTile u v d ∈ units m (m-2)) :
    ∀ k : ℕ, 2*k ≤ u → cellTile u v d ∈ stripWithPatches m k := by
  intro k
  induction k with
  | zero =>
    intro
    exact mem_insert_of_mem h
  | succ k ih =>
    intro hk
    rw [stripWithPatches]
    apply mem_union_left
    apply mem_sdiff.mpr
    refine ⟨ih (by omega), ?_⟩
    intro hp
    have hcover := small_patch_cover.mp hp
    cases d <;> simp [largePatch, Tile.containsCell] at hcover <;> omega

private theorem strip_count_valid {m : ℕ} (hm : 6 ≤ m) (k : ℕ) (hk : k ≤ 3) :
    ValidTiling (stripWithPatches m k) m ∧
      (stripWithPatches m k).card = 4*m-3 - 3*k := by
  induction k with
  | zero =>
    exact ⟨strip_valid (by omega) (by omega : m-2 ≤ m), by
      simpa [stripWithPatches] using (strip_card (by omega : 4 ≤ m))⟩
  | succ k ih =>
    obtain ⟨hvalid,hcard⟩ := ih (by omega)
    let x := 2*k
    let y := m-2-x
    have hxy : x+y = m-2 := by dsimp [x,y]; omega
    have hsub : smallPatch x y ⊆ stripWithPatches m k := by
      intro t ht
      simp only [smallPatch, mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl <;>
        apply strip_unit_remains (unit_mem.mpr _) <;> simp [x] <;> omega
    have hfit : ∀ t ∈ ({largePatch x y} : Finset Tile), t.fits m := by
      rintro _ ht
      rcases mem_singleton.mp ht with rfl
      simp [largePatch, Tile.fits]
      omega
    obtain ⟨hvalid',hcard'⟩ := partition_replace hvalid hsub hfit (patch_same_cover x y)
    refine ⟨hvalid', ?_⟩
    rw [stripWithPatches, hcard', small_patch_card, card_singleton, hcard]
    omega

private theorem admits_strip {n : ℕ} (hn : 34 ≤ n) :
    ∃ m, Admits false n m ∧ 3*m < n+2 := by
  let start := (n+6)/4
  let m := start + ((n%3+3-start%3)%3)
  let k := (4*m-3-n)/3
  have hm : 6 ≤ m := by dsimp [m,start]; omega
  have hmod : m % 3 = n % 3 := by dsimp [m]; omega
  have hk : k ≤ 3 := by dsimp [k,m,start]; omega
  have hval : 4*m-3-3*k = n := by dsimp [k,m,start] at *; omega
  have hlt : 3*m < n+2 := by
    dsimp [m,start] at *
    omega
  obtain ⟨hvalid,hcard⟩ := strip_count_valid hm k hk
  exact ⟨m, ⟨by omega, stripWithPatches m k, hcard.trans hval, hvalid.fits,
    hvalid.cover, by simp⟩, hlt⟩

private def scale (t : Tile) : Tile := ⟨t.down, 2*t.i, 2*t.j, 2*t.s⟩

private theorem scale_injective : Function.Injective scale := by
  rintro ⟨d,i,j,s⟩ ⟨e,u,v,t⟩ h
  simp [scale] at h
  obtain ⟨rfl, hi, hj, hs⟩ := h
  congr <;> omega

private def coarseDown (u v : ℕ) (d : Bool) : Bool :=
  decide (6 < 3*(u%2+v%2) + (if d then 4 else 2))

private theorem scale_cell_iff (t : Tile) (u v : ℕ) (d : Bool) :
    (scale t).containsCell u v d ↔ t.containsCell (u/2) (v/2) (coarseDown u v d) := by
  obtain ⟨td,i,j,s⟩ := t
  have hu : u%2 = 0 ∨ u%2 = 1 := by omega
  have hv : v%2 = 0 ∨ v%2 = 1 := by omega
  have hu' : u = 2*(u/2)+u%2 := by omega
  have hv' : v = 2*(v/2)+v%2 := by omega
  rcases hu with hu | hu <;> rcases hv with hv | hv <;> cases d <;> cases td <;>
    simp [coarseDown, scale, Tile.containsCell, hu, hv] at * <;> omega

private theorem scale_outer (m u v : ℕ) (d : Bool) (h : u+v+(if d then 2 else 1) ≤ 2*m) :
    u/2+v/2+(if coarseDown u v d then 2 else 1) ≤ m := by
  have hcell : (scale (outerTile m)).containsCell u v d := by
    simpa [scale, outerTile, Tile.containsCell] using h
  simpa [outerTile, Tile.containsCell] using (scale_cell_iff _ _ _ _).mp hcell

private theorem scale_valid {m : ℕ} {tiles : Finset Tile} (h : ValidTiling tiles m) :
    ValidTiling (tiles.image scale) (2*m) := by
  constructor
  · rintro _ ht
    obtain ⟨t, ht', rfl⟩ := mem_image.mp ht
    have hf := h.fits t ht'
    obtain ⟨d,i,j,s⟩ := t
    cases d <;> simp [Tile.fits, scale] at hf ⊢ <;> omega
  · intro u v d hu
    obtain ⟨t, ⟨ht, hc⟩, huniq⟩ := h.cover (u/2) (v/2) (coarseDown u v d) (scale_outer m u v d hu)
    refine ⟨scale t, ⟨mem_image.mpr ⟨t,ht,rfl⟩, (scale_cell_iff _ _ _ _).mpr hc⟩, ?_⟩
    rintro _ ⟨ht',hc'⟩
    obtain ⟨t',ht'',rfl⟩ := mem_image.mp ht'
    rw [huniq _ ⟨ht'',(scale_cell_iff _ _ _ _).mp hc'⟩]

private def doublePoint (p : ℕ × ℕ) : ℕ × ℕ := (2*p.1, 2*p.2)

private theorem scale_corners {t : Tile} {p : ℕ × ℕ} :
    (scale t).isCorner (doublePoint p) ↔ t.isCorner p := by
  obtain ⟨d,i,j,s⟩ := t
  obtain ⟨x,y⟩ := p
  cases d <;> simp [scale, doublePoint, Tile.isCorner, Prod.mk.injEq] <;> omega

private theorem scale_corner_even {t : Tile} {p : ℕ × ℕ} :
    (scale t).isCorner p → p.1 % 2 = 0 ∧ p.2 % 2 = 0 := by
  obtain ⟨d,i,j,s⟩ := t
  cases d <;> simp [scale, Tile.isCorner] <;>
    rintro (rfl | rfl | rfl) <;> simp <;> omega

private theorem scale_edges (t : Tile) (a : Axis) (line k : ℕ) :
    (scale t).coversEdge a line k ↔ line % 2 = 0 ∧ t.coversEdge a (line/2) (k/2) := by
  obtain ⟨d,i,j,s⟩ := t
  cases a <;> cases d <;> simp [scale, Tile.coversEdge] <;> omega

private theorem scale_cover_edges (tiles : Finset Tile) (a : Axis) (line k : ℕ) :
    coveredEdge (tiles.image scale) a line k ↔
      line % 2 = 0 ∧ coveredEdge tiles a (line/2) (k/2) := by
  constructor
  · rintro ⟨t,ht,he⟩
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ht
    obtain ⟨he,hc⟩ := (scale_edges _ _ _ _).mp he
    exact ⟨he,u,hu,hc⟩
  · rintro ⟨he,t,ht,hc⟩
    exact ⟨scale t,mem_image.mpr ⟨t,ht,rfl⟩,(scale_edges _ _ _ _).mpr ⟨he,hc⟩⟩

private theorem cover_union {A B : Finset Tile} {a : Axis} {l k : ℕ} :
    coveredEdge (A ∪ B) a l k ↔ coveredEdge A a l k ∨ coveredEdge B a l k := by
  simp only [coveredEdge, mem_union]
  aesop

private theorem patch_perimeter (a : Axis) (l k : ℕ) (he : l % 2 = 0) :
    coveredEdge (smallPatch 0 0) a l k ↔ coveredEdge {largePatch 0 0} a l k := by
  cases a <;> simp [coveredEdge, smallPatch, largePatch, cellTile, Tile.coversEdge] <;> omega

private theorem patch_inner (a : Axis) (l k : ℕ) (he : l % 2 ≠ 0)
    (hc : coveredEdge (smallPatch 0 0) a l k) : k = 0 := by
  cases a <;> simp [coveredEdge, smallPatch, cellTile, Tile.coversEdge] at hc <;> omega

private theorem patch_even_corners (p : ℕ × ℕ) :
    (cornerFiber (smallPatch 0 0) (doublePoint p)).card ≤
      (cornerFiber {largePatch 0 0} (doublePoint p)).card := by
  classical
  rcases p with ⟨x,y⟩
  by_cases hx : x ≤ 1
  · by_cases hy : y ≤ 1
    · have hx' : x = 0 ∨ x = 1 := by omega
      have hy' : y = 0 ∨ y = 1 := by omega
      rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl
      all_goals
        clear hx hy
        decide +kernel
    · have hz : cornerFiber (smallPatch 0 0) (doublePoint (x,y)) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro t ht
        have ⟨hp, hc⟩ := mem_filter.mp ht
        simp only [smallPatch, mem_insert, mem_singleton] at hp
        rcases hp with rfl|rfl|rfl|rfl <;>
          simp [cellTile, doublePoint, Tile.isCorner, Prod.mk.injEq] at hc <;> omega
      simp [hz]
  · have hz : cornerFiber (smallPatch 0 0) (doublePoint (x,y)) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro t ht
      have ⟨hp, hc⟩ := mem_filter.mp ht
      simp only [smallPatch, mem_insert, mem_singleton] at hp
      rcases hp with rfl|rfl|rfl|rfl <;>
        simp [cellTile, doublePoint, Tile.isCorner, Prod.mk.injEq] at hc <;> omega
    simp [hz]

private def refineCorner (tiles : Finset Tile) : Finset Tile :=
  (tiles.image scale \ {largePatch 0 0}) ∪ smallPatch 0 0

private theorem refine_separated {m : ℕ} {tiles : Finset Tile}
    (hm : 0 < m) (h : ValidTiling tiles m) (hsep : IsSeparated tiles)
    (hunit : cellTile 0 0 false ∈ tiles) :
    ValidTiling (refineCorner tiles) (2*m) ∧ IsSeparated (refineCorner tiles) ∧
      (refineCorner tiles).card = tiles.card + 3 ∧ cellTile 0 0 false ∈ refineCorner tiles := by
  classical
  have hbig : ({largePatch 0 0} : Finset Tile) ⊆ tiles.image scale := by
    intro t ht
    rcases mem_singleton.mp ht with rfl
    exact mem_image.mpr ⟨cellTile 0 0 false,hunit,rfl⟩
  have hfit : ∀ t ∈ smallPatch 0 0, t.fits (2*m) := by
    intro t ht
    simp only [smallPatch, mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> simp [cellTile, Tile.fits] <;> omega
  obtain ⟨hv,hcard⟩ := partition_replace (scale_valid h) hbig hfit
    (fun u v d => (patch_same_cover 0 0 u v d).symm)
  refine ⟨hv, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro p
    rw [← cornerFiber_classical]
    let outside := tiles.image scale \ {largePatch 0 0}
    have hsplit : outside ∪ {largePatch 0 0} = tiles.image scale := sdiff_union_of_subset hbig
    have hdis : Disjoint outside {largePatch 0 0} := disjoint_sdiff_self_left
    have hsum : (cornerFiber (refineCorner tiles) p).card ≤
        (cornerFiber outside p).card + (cornerFiber (smallPatch 0 0) p).card := by
      change (cornerFiber (outside ∪ smallPatch 0 0) p).card ≤ _
      unfold cornerFiber
      rw [filter_union]
      exact card_union_le _ _
    by_cases he : p.1 % 2 = 0 ∧ p.2 % 2 = 0
    · obtain ⟨x,y⟩ := p
      let q : ℕ × ℕ := (x/2,y/2)
      have hp : (x,y) = doublePoint q := by
        ext <;> simp [doublePoint,q] <;> omega
      rw [hp] at hsum ⊢
      have hlayout : cornerFiber (tiles.image scale) (doublePoint q) =
          (cornerFiber tiles q).image scale := by
        unfold cornerFiber
        rw [filter_image]
        congr 1
        ext t
        simp only [mem_filter, scale_corners]
      have hsum' : (cornerFiber outside (doublePoint q)).card +
          (cornerFiber {largePatch 0 0} (doublePoint q)).card =
          (cornerFiber tiles q).card := by
        have heq : cornerFiber (tiles.image scale) (doublePoint q) =
            cornerFiber outside (doublePoint q) ∪ cornerFiber {largePatch 0 0} (doublePoint q) := by
          rw [← hsplit]
          exact filter_union _ _ _
        have hd : Disjoint (cornerFiber outside (doublePoint q))
            (cornerFiber {largePatch 0 0} (doublePoint q)) :=
          hdis.mono (filter_subset _ _) (filter_subset _ _)
        rw [← card_union_of_disjoint hd, ← heq, hlayout, card_image_of_injective _ scale_injective]
      have hk := patch_even_corners q
      have hb := separated_corner_bound hsep q
      omega
    · have hz : cornerFiber outside p = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro t ht
        obtain ⟨ht,hc⟩ := mem_filter.mp ht
        obtain ⟨t,ht,rfl⟩ := mem_image.mp (mem_sdiff.mp ht).1
        exact he (scale_corner_even hc)
      have hs : (cornerFiber (smallPatch 0 0) p).card ≤ 4 :=
        (card_le_card (filter_subset _ _)).trans (le_of_eq (small_patch_card 0 0))
      rw [hz,card_empty] at hsum
      omega
  · intro a l x y k hx hy h₁ h₂
    by_cases he : l % 2 = 0
    · have same (z : ℕ) : coveredEdge (refineCorner tiles) a l z ↔
          coveredEdge (tiles.image scale) a l z := by
        have hsplit : ((tiles.image scale) \ {largePatch 0 0}) ∪ {largePatch 0 0} =
            tiles.image scale := sdiff_union_of_subset hbig
        rw [refineCorner, cover_union, patch_perimeter _ _ _ he, ← cover_union, hsplit]
      rw [same, scale_cover_edges] at h₁ h₂ ⊢
      exact ⟨he, hsep.2 _ _ _ _ _ (by omega : x/2 ≤ k/2) (by omega : k/2 ≤ y/2) h₁.2 h₂.2⟩
    · have odd (z : ℕ) : coveredEdge (refineCorner tiles) a l z →
          coveredEdge (smallPatch 0 0) a l z := by
        rw [refineCorner, cover_union]
        rintro (hz | hz)
        · obtain ⟨t,ht,hx⟩ := hz
          exact (he ((scale_cover_edges tiles a l z).mp ⟨t,(mem_sdiff.mp ht).1,hx⟩).1).elim
        · exact hz
      have hzero := patch_inner a l y he (odd y h₂)
      have hkeq : k = y := by omega
      exact hkeq ▸ h₂
  · unfold refineCorner
    rw [hcard, card_image_of_injective _ scale_injective, card_singleton, small_patch_card]
    have hpos : 0 < tiles.card := card_pos.mpr ⟨_,hunit⟩
    omega
  · apply mem_union_right
    simp [smallPatch]

private theorem covered_edge_le {tiles : Finset Tile} {m : ℕ} (h : ValidTiling tiles m)
    {a : Axis} {l k : ℕ} (hc : coveredEdge tiles a l k) : l ≤ m ∧ k < m := by
  obtain ⟨t,ht,he⟩ := hc
  have hf := h.fits t ht
  obtain ⟨d,i,j,s⟩ := t
  cases a <;> cases d <;> simp [Tile.fits, Tile.coversEdge] at hf he <;> omega

private theorem vertex_le {t : Tile} {m : ℕ} {p : ℕ × ℕ} (ht : t.fits m)
    (hp : t.isCorner p) : p.1 ≤ m ∧ p.2 ≤ m := by
  obtain ⟨d,i,j,s⟩ := t
  cases d <;> simp [Tile.fits, Tile.isCorner] at ht hp <;>
    rcases hp with rfl | rfl | rfl <;> simp <;> omega

private instance (tiles : Finset Tile) (a : Axis) (l k : ℕ) :
    Decidable (coveredEdge tiles a l k) := by
  unfold coveredEdge
  infer_instance

private def checkSeparated (m : ℕ) (tiles : Finset Tile) : Prop :=
  (∀ x y : Fin (m+1), (tiles.filter (fun t => t.isCorner (x.val,y.val))).card < 6) ∧
  ∀ (a : Fin 3) (l : Fin (m+1)) (i j k : Fin m), i ≤ k → k ≤ j →
    coveredEdge tiles (axisOf a) l.val i.val → coveredEdge tiles (axisOf a) l.val j.val →
    coveredEdge tiles (axisOf a) l.val k.val

private instance (m : ℕ) (tiles : Finset Tile) : Decidable (checkSeparated m tiles) := by
  unfold checkSeparated
  infer_instance

private theorem checkSeparated_correct {m : ℕ} {tiles : Finset Tile}
    (h : ValidTiling tiles m) : checkSeparated m tiles ↔ IsSeparated tiles := by
  classical
  constructor
  · intro hcheck
    constructor
    · rintro ⟨x,y⟩
      by_cases hb : x ≤ m ∧ y ≤ m
      · rw [← cornerFiber_classical]
        exact hcheck.1 ⟨x,by omega⟩ ⟨y,by omega⟩
      · have hz : cornerFiber tiles (x,y) = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro t ht
          obtain ⟨ht,hc⟩ := mem_filter.mp ht
          exact hb (vertex_le (h.fits t ht) hc)
        rw [← cornerFiber_classical, hz]
        decide
    · intro a l i j k hik hkj hi hj
      have hbi := covered_edge_le h hi
      have hbj := covered_edge_le h hj
      have hk : k < m := by omega
      have ha : ∃ a' : Fin 3, axisOf a' = a := by
        cases a
        · exact ⟨1,rfl⟩
        · exact ⟨0,rfl⟩
        · exact ⟨2,rfl⟩
      obtain ⟨a',rfl⟩ := ha
      exact hcheck.2 a' ⟨l,by omega⟩ ⟨i,hbi.2⟩ ⟨j,hbj.2⟩ ⟨k,hk⟩ hik hkj hi hj
  · intro hs
    refine ⟨?_, ?_⟩
    · intro x y
      exact separated_corner_bound hs (x.val,y.val)
    · intro a l i j k hi hj he hf
      exact hs.2 _ _ _ _ _ hi hj he hf

private def checkTiling (m n : ℕ) (sep : Bool) (tiles : Finset Tile) : Prop :=
  0 < m ∧ tiles.card = n ∧ (∀ t ∈ tiles, t.fits m) ∧
    (∀ u v : Fin m, ∀ d : Bool, u.val+v.val+(if d then 2 else 1) ≤ m →
      (tiles.filter (fun t => t.containsCell u.val v.val d)).card = 1) ∧
    (sep = true → checkSeparated m tiles)

private instance (m n : ℕ) (sep : Bool) (tiles : Finset Tile) :
    Decidable (checkTiling m n sep tiles) := by
  unfold checkTiling
  infer_instance

private theorem checked_tiling {m n : ℕ} {sep : Bool} {tiles : Finset Tile}
    (hc : checkTiling m n sep tiles) :
    0 < m ∧ tiles.card = n ∧ ValidTiling tiles m ∧ (sep = true → IsSeparated tiles) := by
  obtain ⟨hm,hn,hf,hc,hs⟩ := hc
  have hv : ValidTiling tiles m := by
    refine ⟨hf, ?_⟩
    intro u v d hd
    have hp : 0 < (if d then 2 else 1 : ℕ) := by cases d <;> decide
    exact cover_card_iff.mp (hc ⟨u,by omega⟩ ⟨v,by omega⟩ d hd)
  exact ⟨hm,hn,hv,fun ht => (checkSeparated_correct hv).mp (hs ht)⟩

private theorem checked_admits {m n : ℕ} {sep : Bool} {tiles : Finset Tile}
    (hc : checkTiling m n sep tiles) : Admits sep n m := by
  obtain ⟨hm,hn,hv,hs⟩ := checked_tiling hc
  exact ⟨hm,tiles,hn,hv.fits,hv.cover,hs⟩

private def seed : ℕ → ℕ × Finset Tile
  | 1 => (1, {⟨false,0,0,1⟩})
  | 6 => (3, {⟨false,0,0,1⟩,⟨true,0,0,1⟩,⟨false,0,1,1⟩,
    ⟨true,0,1,1⟩,⟨false,0,2,1⟩,⟨false,1,0,2⟩})
  | 8 => (4, {⟨false,0,0,1⟩,⟨true,0,0,1⟩,⟨false,0,1,1⟩,
    ⟨true,0,1,1⟩,⟨false,0,2,1⟩,⟨true,0,2,1⟩,⟨false,0,3,1⟩,⟨false,1,0,3⟩})
  | _ => (0, ∅)

private def Refinable (n : ℕ) : Prop :=
  ∃ m : ℕ, ∃ tiles : Finset Tile, 0 < m ∧ tiles.card = n ∧ ValidTiling tiles m ∧
    IsSeparated tiles ∧ cellTile 0 0 false ∈ tiles

private theorem refinable_seed {n : ℕ} (hn : n = 1 ∨ n = 6 ∨ n = 8) : Refinable n := by
  have hcheck : checkTiling (seed n).1 n true (seed n).2 := by
    rcases hn with rfl | rfl | rfl <;> decide +kernel
  have hmem : cellTile 0 0 false ∈ (seed n).2 := by
    rcases hn with rfl | rfl | rfl <;> decide
  obtain ⟨hm,hn,hvalid,hsep⟩ := checked_tiling hcheck
  exact ⟨(seed n).1,(seed n).2,hm,hn,hvalid,hsep rfl,hmem⟩

private theorem refinable_next {n : ℕ} (hn : Refinable n) : Refinable (n+3) := by
  obtain ⟨m,tiles,hm,hc,ht,hs,hunit⟩ := hn
  obtain ⟨hv,hsep,hcard,hr⟩ := refine_separated hm ht hs hunit
  exact ⟨2*m,refineCorner tiles,by omega, by rw [hcard,hc],hv,hsep,hr⟩

private theorem refinable_add_three {base : ℕ} (h : Refinable base) (k : ℕ) :
    Refinable (base + 3*k) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    have he : base+3*(k+1) = (base+3*k)+3 := by omega
    rw [he]
    exact refinable_next ih

private theorem admits_separated {n : ℕ} (hn : 12 < n) : ∃ m, Admits true n m := by
  have hr : Refinable n := by
    by_cases h0 : n%3 = 0
    · have he : n = 6+3*((n-6)/3) := by omega
      rw [he]
      exact refinable_add_three (refinable_seed (by decide : 6=1 ∨ 6=6 ∨ 6=8)) _
    · by_cases h1 : n%3 = 1
      · have he : n = 1+3*((n-1)/3) := by omega
        rw [he]
        exact refinable_add_three (refinable_seed (by decide : 1=1 ∨ 1=6 ∨ 1=8)) _
      · have he : n = 8+3*((n-8)/3) := by omega
        rw [he]
        exact refinable_add_three (refinable_seed (by decide : 8=1 ∨ 8=6 ∨ 8=8)) _
  obtain ⟨m,tiles,hm,hc,hv,hs,_⟩ := hr
  exact ⟨m,hm,tiles,hc,hv.fits,hv.cover,fun _ => hs⟩

private abbrev CellIndex := (ℕ × ℕ) × Bool

private def cells (m : ℕ) : Finset CellIndex :=
  (((range m) ×ˢ (range m)) ×ˢ (univ : Finset Bool)).filter fun c =>
    c.1.1+c.1.2+(if c.2 then 2 else 1) ≤ m

private theorem mem_cells {m u v : ℕ} {d : Bool} :
    ((u,v),d) ∈ cells m ↔ u+v+(if d then 2 else 1) ≤ m := by
  have hp : 0 < (if d then 2 else 1 : ℕ) := by cases d <;> decide
  simp only [cells, mem_filter, mem_product, mem_range, mem_univ, and_true]
  omega

private def tileCells (m : ℕ) (t : Tile) : Finset CellIndex :=
  (cells m).filter fun c => t.containsCell c.1.1 c.1.2 c.2

private def cornerTests : List (ℕ × ℕ) :=
  [(2,2), (1,4), (4,1), (1,1), (1,3), (2,1), (2,3)]

private structure GapTest where
  axis : Fin 3
  line : ℕ
  first : ℕ
  middle : ℕ
  last : ℕ

private def gapTests : List GapTest :=
  [⟨1,1,2,3,4⟩, ⟨0,1,2,3,4⟩, ⟨2,5,0,1,2⟩, ⟨0,1,0,1,3⟩,
   ⟨2,4,0,1,2⟩, ⟨0,2,1,2,3⟩, ⟨2,5,1,3,4⟩, ⟨1,2,0,1,3⟩,
   ⟨0,1,0,3,4⟩, ⟨1,1,0,1,4⟩, ⟨2,5,0,2,4⟩, ⟨1,1,1,2,4⟩]

private def testSeparation (tiles : Finset Tile) : Bool :=
  cornerTests.all (fun p => decide ((cornerFiber tiles p).card < 6)) &&
    gapTests.all (fun g => decide (
      coveredEdge tiles (axisOf g.axis) g.line g.first →
      coveredEdge tiles (axisOf g.axis) g.line g.last →
      coveredEdge tiles (axisOf g.axis) g.line g.middle))

private theorem testSeparation_of_separated {tiles : Finset Tile} (hs : IsSeparated tiles) :
    testSeparation tiles = true := by
  simp only [testSeparation, Bool.and_eq_true, List.all_eq_true]
  refine ⟨fun p _ => decide_eq_true (separated_corner_bound hs p), ?_⟩
  intro g hg
  apply decide_eq_true
  have ho : g.first ≤ g.middle ∧ g.middle ≤ g.last := by
    simp only [gapTests, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  exact hs.2 _ _ _ _ _ ho.1 ho.2

/-! The finite search uses a binary mask to check whether a tile fits in
the remaining cells. The bit position of a cell is an injective encoding of
its two coordinates and orientation. -/

private def cellCode (c : CellIndex) : ℕ :=
  2 * Nat.pair c.1.1 c.1.2 + c.2.toNat

private theorem cellCode_inj : Function.Injective cellCode := by
  rintro ⟨⟨x,y⟩,d⟩ ⟨⟨u,v⟩,e⟩ h
  cases d <;> cases e <;> simp [cellCode] at h
  all_goals
    first
    | obtain ⟨rfl,rfl⟩ := h; rfl
    | obtain ⟨rfl,rfl⟩ := Nat.pair_eq_pair.mp (show Nat.pair x y = Nat.pair u v by omega)
      rfl
    | omega

private instance : Std.Commutative Nat.lor := ⟨Nat.or_comm⟩
private instance : Std.Associative Nat.lor := ⟨Nat.or_assoc⟩

private def cellMask (s : Finset CellIndex) : ℕ := s.fold Nat.lor 0 (fun c => 2 ^ cellCode c)

private theorem mask_bit (s : Finset CellIndex) (i : ℕ) :
    (cellMask s).testBit i = true ↔ ∃ c ∈ s, cellCode c = i := by
  induction s using Finset.induction_on with
  | empty => simp [cellMask]
  | insert c s hc ih =>
    rw [cellMask, fold_insert hc]
    change ((2 ^ cellCode c) ||| cellMask s).testBit i = true ↔ _
    rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq, ih]
    constructor
    · rintro (h | ⟨a,ha,h⟩)
      · exact ⟨c,mem_insert_self _ _,h⟩
      · exact ⟨a,mem_insert_of_mem ha,h⟩
    · rintro ⟨a,ha,h⟩
      rcases mem_insert.mp ha with rfl | ha
      · exact Or.inl h
      · exact Or.inr ⟨a,ha,h⟩

private theorem mask_subset {s t : Finset CellIndex} (h : s ⊆ t) :
    (cellMask s &&& cellMask t) = cellMask s := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  by_cases hb : (cellMask s).testBit i = true
  · obtain ⟨c,hc,he⟩ := (mask_bit _ _).mp hb
    have ht := (mask_bit t i).mpr ⟨c,h hc,he⟩
    simp [hb, ht]
  · have hf := Bool.eq_false_iff.mpr hb
    simp [hf]

private theorem mask_testBit (s : Finset CellIndex) (c : CellIndex) :
    (cellMask s).testBit (cellCode c) = decide (c ∈ s) := by
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, mask_bit]
  constructor
  · rintro ⟨x,hx,hxc⟩
    exact cellCode_inj hxc ▸ hx
  · intro h
    exact ⟨c,h,rfl⟩

private theorem mask_sdiff {s t : Finset CellIndex} (h : t ⊆ s) :
    cellMask (s \ t) = cellMask s ^^^ cellMask t := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor]
  by_cases hi : ∃ c, cellCode c = i
  · obtain ⟨c,rfl⟩ := hi
    rw [mask_testBit,mask_testBit,mask_testBit]
    by_cases ht : c ∈ t
    · simp [ht,h ht]
    · by_cases hs : c ∈ s <;> simp [ht,hs]
  · have noBit (u : Finset CellIndex) : (cellMask u).testBit i = false :=
      Bool.eq_false_iff.mpr fun hb => by
        obtain ⟨c,_,hc⟩ := (mask_bit u i).mp hb
        exact hi ⟨c,hc⟩
    simp [noBit]

private abbrev Row := CellIndex × List (Tile × ℕ)

private def searchRows : List Row → ℕ → List Tile → ℕ → Bool
  | [], _, chosen, count => (count == 0) && testSeparation chosen.toFinset
  | (cell, choices) :: rows, available, chosen, count =>
    if available.testBit (cellCode cell) then
      match count with
      | 0 => false
      | count+1 =>
        choices.any fun (tile, mask) =>
          if mask &&& available == mask then
            searchRows rows (available ^^^ mask) (tile :: chosen) count
          else false
    else searchRows rows available chosen count

private theorem searchRows_cons (cell : CellIndex) (choices : List (Tile × ℕ))
    (rows : List Row) (available : ℕ) (chosen : List Tile) (count : ℕ) :
    searchRows ((cell,choices) :: rows) available chosen count =
      (if available.testBit (cellCode cell) then
        match count with
        | 0 => false
        | count+1 =>
          choices.any fun (tile, mask) =>
            if mask &&& available == mask then
              searchRows rows (available ^^^ mask) (tile :: chosen) count
            else false
      else searchRows rows available chosen count) := by
  cases count <;> rfl

private def GoodRow (m : ℕ) (row : Row) : Prop :=
  ∀ t, t.fits m → row.1 ∈ tileCells m t → (t,cellMask (tileCells m t)) ∈ row.2

private theorem searchRows_complete (m : ℕ) :
    ∀ (rows : List Row) (available : Finset CellIndex) (chosen : List Tile)
      (remaining : Finset Tile) (count : ℕ),
      (∀ row ∈ rows, GoodRow m row) →
      (∀ c ∈ available, c ∈ rows.map Prod.fst) →
      (∀ t ∈ remaining, t.fits m) →
      (∀ t ∈ remaining, tileCells m t ⊆ available) →
      (∀ cell ∈ available, ∃! t : Tile, t ∈ remaining ∧ cell ∈ tileCells m t) →
      remaining.card = count → testSeparation (chosen.toFinset ∪ remaining) = true →
      searchRows rows (cellMask available) chosen count = true := by
  intro rows
  induction rows with
  | nil =>
    intro available chosen remaining count _ hrows hfit hinside _ hcount hsep
    have hempty : remaining = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro t ht
      obtain ⟨u,v,d,hm,hh⟩ := fits_some_cell (hfit t ht)
      have hc : ((u,v),d) ∈ tileCells m t := mem_filter.mpr ⟨mem_cells.mpr hm,hh⟩
      have hab := hrows _ (hinside t ht hc)
      simpa using hab
    subst remaining
    have hz : count = 0 := by simpa using hcount.symm
    simpa [searchRows,hz] using hsep
  | cons row rows ih =>
    obtain ⟨cell,choices⟩ := row
    intro available chosen remaining count hgood hrows hfit hinside hcover hcount hsep
    have hgood' : ∀ row ∈ rows, GoodRow m row :=
      fun row hr => hgood row (List.mem_cons_of_mem _ hr)
    rw [searchRows_cons, mask_testBit]
    by_cases hc : cell ∈ available
    · obtain ⟨t,⟨ht,htc⟩,huniq⟩ := hcover cell hc
      have hp : 0 < count := hcount ▸ card_pos.mpr ⟨t,ht⟩
      obtain ⟨count,rfl⟩ : ∃ k, count = k+1 := ⟨count-1,by omega⟩
      simp only [hc, decide_true, if_true, List.any_eq_true]
      have hsub := hinside t ht
      have hmember := hgood (cell,choices) List.mem_cons_self t (hfit t ht) htc
      refine ⟨(t,cellMask (tileCells m t)),hmember,?_⟩
      simp only [mask_subset hsub, beq_self_eq_true, Bool.true_eq, if_true]
      rw [← mask_sdiff hsub]
      have hsame : (t :: chosen).toFinset ∪ remaining.erase t = chosen.toFinset ∪ remaining := by
        rw [List.toFinset_cons, insert_union, ← union_insert, insert_erase ht]
      apply ih (available \ tileCells m t) (t :: chosen) (remaining.erase t) count hgood'
      · intro c h
        obtain ⟨hc',hn⟩ := mem_sdiff.mp h
        rcases List.mem_cons.mp (hrows c hc') with rfl | hr
        · exact (hn htc).elim
        · exact hr
      · intro u hu
        exact hfit u (mem_erase.mp hu).2
      · intro u hu c hh
        obtain ⟨hne,hu⟩ := mem_erase.mp hu
        have hca := hinside u hu hh
        refine mem_sdiff.mpr ⟨hca,?_⟩
        intro hct
        obtain ⟨v,hv,hvuniq⟩ := hcover c hca
        exact hne ((hvuniq _ ⟨hu,hh⟩).trans (hvuniq _ ⟨ht,hct⟩).symm)
      · intro c h
        obtain ⟨hc',hn⟩ := mem_sdiff.mp h
        obtain ⟨u,⟨hu,huc⟩,huuniq⟩ := hcover c hc'
        exact ⟨u,⟨mem_erase.mpr ⟨fun he => hn (he ▸ huc),hu⟩,huc⟩,
          fun v hv => huuniq v ⟨(mem_erase.mp hv.1).2,hv.2⟩⟩
      · simp [card_erase_of_mem ht,hcount]
      · rwa [hsame]
    · simp only [hc, decide_false, Bool.false_eq_true, if_false]
      apply ih available chosen remaining count hgood' _ hfit hinside hcover hcount hsep
      intro c hh
      rcases List.mem_cons.mp (hrows c hh) with rfl | hr
      · exact (hc hh).elim
      · exact hr

private def cellsList (m : ℕ) : List CellIndex :=
  ((List.range m).flatMap fun u => (List.range m).flatMap fun v =>
    [( (u,v), false), ((u,v),true)]).filter fun c =>
      c.1.1+c.1.2+(if c.2 then 2 else 1) ≤ m

private theorem cellsList_mem {m : ℕ} {c : CellIndex} :
    c ∈ cellsList m ↔ c ∈ cells m := by
  obtain ⟨⟨u,v⟩,d⟩ := c
  have hp : 0 < (if d then 2 else 1 : ℕ) := by cases d <;> decide
  have he : u+v+(if d then 2 else 1) ≤ m → u<m ∧ v<m := by omega
  rw [mem_cells]
  cases d <;> simp [cellsList] <;> omega

private def catalogList (m : ℕ) : List Tile :=
  ((List.range m).flatMap fun i => (List.range m).flatMap fun j =>
    (List.range (m+1)).flatMap fun s => [⟨false,i,j,s⟩, ⟨true,i,j,s⟩]).filter
    (fun t => t.fits m)

private theorem catalogList_mem {m : ℕ} {t : Tile} :
    t ∈ catalogList m ↔ t.fits m := by
  obtain ⟨d,i,j,s⟩ := t
  cases d <;> simp [catalogList, Tile.fits] <;> omega

/-! The precomputed rows store each possible tile and its cell mask.
The equality below checks the table against the geometric definitions. -/

private def rows6 : List Row :=
  [(((0,0),false), [(⟨false,0,0,1⟩,1), (⟨false,0,0,2⟩,23), (⟨false,0,0,3⟩,4479), (⟨false,0,0,4⟩,17070079),
     (⟨false,0,0,5⟩,1103926001663), (⟨false,0,0,6⟩,1154055131688337407)]),
   (((0,0),true), [(⟨true,0,0,1⟩,2), (⟨false,0,0,2⟩,23), (⟨false,0,0,3⟩,4479), (⟨false,0,0,4⟩,17070079),
     (⟨false,0,0,5⟩,1103926001663), (⟨false,0,0,6⟩,1154055131688337407)]),
   (((0,1),false), [(⟨false,0,0,2⟩,23), (⟨false,0,0,3⟩,4479), (⟨false,0,0,4⟩,17070079), (⟨false,0,0,5⟩,1103926001663),
     (⟨false,0,0,6⟩,1154055131688337407), (⟨false,0,1,1⟩,4), (⟨false,0,1,2⟩,332), (⟨false,0,1,3⟩,280524),
     (⟨false,0,1,4⟩,4364029900), (⟨false,0,1,5⟩,1130328496263116)]),
   (((0,1),true), [(⟨true,0,0,2⟩,232), (⟨false,0,0,3⟩,4479), (⟨false,0,0,4⟩,17070079), (⟨false,0,0,5⟩,1103926001663),
     (⟨false,0,0,6⟩,1154055131688337407), (⟨true,0,1,1⟩,8), (⟨false,0,1,2⟩,332), (⟨false,0,1,3⟩,280524),
     (⟨false,0,1,4⟩,4364029900), (⟨false,0,1,5⟩,1130328496263116)]),
   (((0,2),false), [(⟨false,0,0,3⟩,4479), (⟨false,0,0,4⟩,17070079), (⟨false,0,0,5⟩,1103926001663), (⟨false,0,0,6⟩,1154055131688337407),
     (⟨false,0,1,2⟩,332), (⟨false,0,1,3⟩,280524), (⟨false,0,1,4⟩,4364029900), (⟨false,0,1,5⟩,1130328496263116),
     (⟨false,0,2,1⟩,256), (⟨false,0,2,2⟩,263936), (⟨false,0,2,3⟩,4296871680), (⟨false,0,2,4⟩,1125930248376064)]),
   (((0,2),true), [(⟨true,0,0,3⟩,257664), (⟨false,0,0,4⟩,17070079), (⟨false,0,0,5⟩,1103926001663), (⟨false,0,0,6⟩,1154055131688337407),
     (⟨true,0,1,2⟩,3712), (⟨false,0,1,3⟩,280524), (⟨false,0,1,4⟩,4364029900), (⟨false,0,1,5⟩,1130328496263116),
     (⟨true,0,2,1⟩,512), (⟨false,0,2,2⟩,263936), (⟨false,0,2,3⟩,4296871680), (⟨false,0,2,4⟩,1125930248376064)]),
   (((0,3),false), [(⟨false,0,0,4⟩,17070079), (⟨false,0,0,5⟩,1103926001663), (⟨false,0,0,6⟩,1154055131688337407), (⟨false,0,1,3⟩,280524),
     (⟨false,0,1,4⟩,4364029900), (⟨false,0,1,5⟩,1130328496263116), (⟨false,0,2,2⟩,263936), (⟨false,0,2,3⟩,4296871680),
     (⟨false,0,2,4⟩,1125930248376064), (⟨false,0,3,1⟩,262144), (⟨false,0,3,2⟩,4296802304), (⟨false,0,3,3⟩,1125929979740160)]),
   (((0,3),true), [(⟨false,0,0,5⟩,1103926001663), (⟨false,0,0,6⟩,1154055131688337407), (⟨false,0,1,4⟩,4364029900), (⟨false,0,1,5⟩,1130328496263116),
     (⟨true,0,2,2⟩,3672064), (⟨false,0,2,3⟩,4296871680), (⟨false,0,2,4⟩,1125930248376064), (⟨true,0,3,1⟩,524288),
     (⟨false,0,3,2⟩,4296802304), (⟨false,0,3,3⟩,1125929979740160)]),
   (((0,4),false), [(⟨false,0,0,5⟩,1103926001663), (⟨false,0,0,6⟩,1154055131688337407), (⟨false,0,1,4⟩,4364029900), (⟨false,0,1,5⟩,1130328496263116),
     (⟨false,0,2,3⟩,4296871680), (⟨false,0,2,4⟩,1125930248376064), (⟨false,0,3,2⟩,4296802304), (⟨false,0,3,3⟩,1125929979740160),
     (⟨false,0,4,1⟩,4294967296), (⟨false,0,4,2⟩,1125929971613696)]),
   (((0,4),true), [(⟨false,0,0,6⟩,1154055131688337407), (⟨false,0,1,5⟩,1130328496263116), (⟨false,0,2,4⟩,1125930248376064), (⟨false,0,3,3⟩,1125929979740160),
     (⟨true,0,4,1⟩,8589934592), (⟨false,0,4,2⟩,1125929971613696)]),
   (((0,5),false), [(⟨false,0,0,6⟩,1154055131688337407), (⟨false,0,1,5⟩,1130328496263116), (⟨false,0,2,4⟩,1125930248376064), (⟨false,0,3,3⟩,1125929979740160),
     (⟨false,0,4,2⟩,1125929971613696), (⟨false,0,5,1⟩,1125899906842624)]),
   (((1,0),false), [(⟨false,0,0,2⟩,23), (⟨false,0,0,3⟩,4479), (⟨false,0,0,4⟩,17070079), (⟨false,0,0,5⟩,1103926001663),
     (⟨false,0,0,6⟩,1154055131688337407), (⟨false,1,0,1⟩,16), (⟨false,1,0,2⟩,4208), (⟨false,1,0,3⟩,16807152),
     (⟨false,1,0,4⟩,1099630247152), (⟨false,1,0,5⟩,1152929218895805680)]),
   (((1,0),true), [(⟨true,0,0,2⟩,232), (⟨false,0,0,3⟩,4479), (⟨false,0,0,4⟩,17070079), (⟨false,0,0,5⟩,1103926001663),
     (⟨false,0,0,6⟩,1154055131688337407), (⟨true,1,0,1⟩,32), (⟨false,1,0,2⟩,4208), (⟨false,1,0,3⟩,16807152),
     (⟨false,1,0,4⟩,1099630247152), (⟨false,1,0,5⟩,1152929218895805680)]),
   (((1,1),false), [(⟨true,0,0,2⟩,232), (⟨false,0,0,3⟩,4479), (⟨false,0,0,4⟩,17070079), (⟨false,0,0,5⟩,1103926001663),
     (⟨false,0,0,6⟩,1154055131688337407), (⟨false,0,1,2⟩,332), (⟨false,0,1,3⟩,280524), (⟨false,0,1,4⟩,4364029900),
     (⟨false,0,1,5⟩,1130328496263116), (⟨false,1,0,2⟩,4208), (⟨false,1,0,3⟩,16807152), (⟨false,1,0,4⟩,1099630247152),
     (⟨false,1,0,5⟩,1152929218895805680), (⟨false,1,1,1⟩,64), (⟨false,1,1,2⟩,17600), (⟨false,1,1,3⟩,68275392),
     (⟨false,1,1,4⟩,4415703731392)]),
   (((1,1),true), [(⟨true,0,0,2⟩,232), (⟨true,0,0,3⟩,257664), (⟨false,0,0,4⟩,17070079), (⟨false,0,0,5⟩,1103926001663),
     (⟨false,0,0,6⟩,1154055131688337407), (⟨true,0,1,2⟩,3712), (⟨false,0,1,3⟩,280524), (⟨false,0,1,4⟩,4364029900),
     (⟨false,0,1,5⟩,1130328496263116), (⟨true,1,0,2⟩,57472), (⟨false,1,0,3⟩,16807152), (⟨false,1,0,4⟩,1099630247152),
     (⟨false,1,0,5⟩,1152929218895805680), (⟨true,1,1,1⟩,128), (⟨false,1,1,2⟩,17600), (⟨false,1,1,3⟩,68275392),
     (⟨false,1,1,4⟩,4415703731392)]),
   (((1,2),false), [(⟨true,0,0,3⟩,257664), (⟨false,0,0,4⟩,17070079), (⟨false,0,0,5⟩,1103926001663), (⟨false,0,0,6⟩,1154055131688337407),
     (⟨true,0,1,2⟩,3712), (⟨false,0,1,3⟩,280524), (⟨false,0,1,4⟩,4364029900), (⟨false,0,1,5⟩,1130328496263116),
     (⟨false,0,2,2⟩,263936), (⟨false,0,2,3⟩,4296871680), (⟨false,0,2,4⟩,1125930248376064), (⟨false,1,0,3⟩,16807152),
     (⟨false,1,0,4⟩,1099630247152), (⟨false,1,0,5⟩,1152929218895805680), (⟨false,1,1,2⟩,17600), (⟨false,1,1,3⟩,68275392),
     (⟨false,1,1,4⟩,4415703731392), (⟨false,1,2,1⟩,1024), (⟨false,1,2,2⟩,1117184), (⟨false,1,2,3⟩,17455844352)]),
   (((1,2),true), [(⟨true,0,0,3⟩,257664), (⟨false,0,0,5⟩,1103926001663), (⟨false,0,0,6⟩,1154055131688337407), (⟨true,0,1,2⟩,3712),
     (⟨false,0,1,4⟩,4364029900), (⟨false,0,1,5⟩,1130328496263116), (⟨true,0,2,2⟩,3672064), (⟨false,0,2,3⟩,4296871680),
     (⟨false,0,2,4⟩,1125930248376064), (⟨false,1,0,4⟩,1099630247152), (⟨false,1,0,5⟩,1152929218895805680), (⟨true,1,1,2⟩,231424),
     (⟨false,1,1,3⟩,68275392), (⟨false,1,1,4⟩,4415703731392), (⟨true,1,2,1⟩,2048), (⟨false,1,2,2⟩,1117184),
     (⟨false,1,2,3⟩,17455844352)]),
   (((1,3),false), [(⟨false,0,0,5⟩,1103926001663), (⟨false,0,0,6⟩,1154055131688337407), (⟨false,0,1,4⟩,4364029900), (⟨false,0,1,5⟩,1130328496263116),
     (⟨true,0,2,2⟩,3672064), (⟨false,0,2,3⟩,4296871680), (⟨false,0,2,4⟩,1125930248376064), (⟨false,0,3,2⟩,4296802304),
     (⟨false,0,3,3⟩,1125929979740160), (⟨false,1,0,4⟩,1099630247152), (⟨false,1,0,5⟩,1152929218895805680), (⟨false,1,1,3⟩,68275392),
     (⟨false,1,1,4⟩,4415703731392), (⟨false,1,2,2⟩,1117184), (⟨false,1,2,3⟩,17455844352), (⟨false,1,3,1⟩,1048576),
     (⟨false,1,3,2⟩,17187209216)]),
   (((1,3),true), [(⟨false,0,0,6⟩,1154055131688337407), (⟨false,0,1,5⟩,1130328496263116), (⟨true,0,2,2⟩,3672064), (⟨false,0,2,4⟩,1125930248376064),
     (⟨false,0,3,3⟩,1125929979740160), (⟨false,1,0,5⟩,1152929218895805680), (⟨false,1,1,4⟩,4415703731392), (⟨false,1,2,3⟩,17455844352),
     (⟨true,1,3,1⟩,2097152), (⟨false,1,3,2⟩,17187209216)]),
   (((1,4),false), [(⟨false,0,0,6⟩,1154055131688337407), (⟨false,0,1,5⟩,1130328496263116), (⟨false,0,2,4⟩,1125930248376064), (⟨false,0,3,3⟩,1125929979740160),
     (⟨false,0,4,2⟩,1125929971613696), (⟨false,1,0,5⟩,1152929218895805680), (⟨false,1,1,4⟩,4415703731392), (⟨false,1,2,3⟩,17455844352),
     (⟨false,1,3,2⟩,17187209216), (⟨false,1,4,1⟩,17179869184)]),
   (((2,0),false), [(⟨false,0,0,3⟩,4479), (⟨false,0,0,4⟩,17070079), (⟨false,0,0,5⟩,1103926001663), (⟨false,0,0,6⟩,1154055131688337407),
     (⟨false,1,0,2⟩,4208), (⟨false,1,0,3⟩,16807152), (⟨false,1,0,4⟩,1099630247152), (⟨false,1,0,5⟩,1152929218895805680),
     (⟨false,2,0,1⟩,4096), (⟨false,2,0,2⟩,16805888), (⟨false,2,0,3⟩,1099629195264), (⟨false,2,0,4⟩,1152929201712787456)]),
   (((2,0),true), [(⟨true,0,0,3⟩,257664), (⟨false,0,0,4⟩,17070079), (⟨false,0,0,5⟩,1103926001663), (⟨false,0,0,6⟩,1154055131688337407),
     (⟨true,1,0,2⟩,57472), (⟨false,1,0,3⟩,16807152), (⟨false,1,0,4⟩,1099630247152), (⟨false,1,0,5⟩,1152929218895805680),
     (⟨true,2,0,1⟩,8192), (⟨false,2,0,2⟩,16805888), (⟨false,2,0,3⟩,1099629195264), (⟨false,2,0,4⟩,1152929201712787456)]),
   (((2,1),false), [(⟨true,0,0,3⟩,257664), (⟨false,0,0,4⟩,17070079), (⟨false,0,0,5⟩,1103926001663), (⟨false,0,0,6⟩,1154055131688337407),
     (⟨false,0,1,3⟩,280524), (⟨false,0,1,4⟩,4364029900), (⟨false,0,1,5⟩,1130328496263116), (⟨true,1,0,2⟩,57472),
     (⟨false,1,0,3⟩,16807152), (⟨false,1,0,4⟩,1099630247152), (⟨false,1,0,5⟩,1152929218895805680), (⟨false,1,1,2⟩,17600),
     (⟨false,1,1,3⟩,68275392), (⟨false,1,1,4⟩,4415703731392), (⟨false,2,0,2⟩,16805888), (⟨false,2,0,3⟩,1099629195264),
     (⟨false,2,0,4⟩,1152929201712787456), (⟨false,2,1,1⟩,16384), (⟨false,2,1,2⟩,67223552), (⟨false,2,1,3⟩,4398520713216)]),
   (((2,1),true), [(⟨true,0,0,3⟩,257664), (⟨false,0,0,5⟩,1103926001663), (⟨false,0,0,6⟩,1154055131688337407), (⟨false,0,1,4⟩,4364029900),
     (⟨false,0,1,5⟩,1130328496263116), (⟨true,1,0,2⟩,57472), (⟨false,1,0,4⟩,1099630247152), (⟨false,1,0,5⟩,1152929218895805680),
     (⟨true,1,1,2⟩,231424), (⟨false,1,1,3⟩,68275392), (⟨false,1,1,4⟩,4415703731392), (⟨true,2,0,2⟩,234913792),
     (⟨false,2,0,3⟩,1099629195264), (⟨false,2,0,4⟩,1152929201712787456), (⟨true,2,1,1⟩,32768), (⟨false,2,1,2⟩,67223552),
     (⟨false,2,1,3⟩,4398520713216)]),
   (((2,2),false), [(⟨true,0,0,3⟩,257664), (⟨false,0,0,5⟩,1103926001663), (⟨false,0,0,6⟩,1154055131688337407), (⟨false,0,1,4⟩,4364029900),
     (⟨false,0,1,5⟩,1130328496263116), (⟨false,0,2,3⟩,4296871680), (⟨false,0,2,4⟩,1125930248376064), (⟨false,1,0,4⟩,1099630247152),
     (⟨false,1,0,5⟩,1152929218895805680), (⟨true,1,1,2⟩,231424), (⟨false,1,1,3⟩,68275392), (⟨false,1,1,4⟩,4415703731392),
     (⟨false,1,2,2⟩,1117184), (⟨false,1,2,3⟩,17455844352), (⟨false,2,0,3⟩,1099629195264), (⟨false,2,0,4⟩,1152929201712787456),
     (⟨false,2,1,2⟩,67223552), (⟨false,2,1,3⟩,4398520713216), (⟨false,2,2,1⟩,65536), (⟨false,2,2,2⟩,272826368)]),
   (((2,2),true), [(⟨true,0,0,3⟩,257664), (⟨false,0,0,6⟩,1154055131688337407), (⟨false,0,1,5⟩,1130328496263116), (⟨false,0,2,4⟩,1125930248376064),
     (⟨false,1,0,5⟩,1152929218895805680), (⟨true,1,1,2⟩,231424), (⟨false,1,1,4⟩,4415703731392), (⟨false,1,2,3⟩,17455844352),
     (⟨false,2,0,4⟩,1152929201712787456), (⟨false,2,1,3⟩,4398520713216), (⟨true,2,2,1⟩,131072), (⟨false,2,2,2⟩,272826368)]),
   (((2,3),false), [(⟨false,0,0,6⟩,1154055131688337407), (⟨false,0,1,5⟩,1130328496263116), (⟨false,0,2,4⟩,1125930248376064), (⟨false,0,3,3⟩,1125929979740160),
     (⟨false,1,0,5⟩,1152929218895805680), (⟨false,1,1,4⟩,4415703731392), (⟨false,1,2,3⟩,17455844352), (⟨false,1,3,2⟩,17187209216),
     (⟨false,2,0,4⟩,1152929201712787456), (⟨false,2,1,3⟩,4398520713216), (⟨false,2,2,2⟩,272826368), (⟨false,2,3,1⟩,4194304)]),
   (((3,0),false), [(⟨false,0,0,4⟩,17070079), (⟨false,0,0,5⟩,1103926001663), (⟨false,0,0,6⟩,1154055131688337407), (⟨false,1,0,3⟩,16807152),
     (⟨false,1,0,4⟩,1099630247152), (⟨false,1,0,5⟩,1152929218895805680), (⟨false,2,0,2⟩,16805888), (⟨false,2,0,3⟩,1099629195264),
     (⟨false,2,0,4⟩,1152929201712787456), (⟨false,3,0,1⟩,16777216), (⟨false,3,0,2⟩,1099629068288), (⟨false,3,0,3⟩,1152929201708335104)]),
   (((3,0),true), [(⟨false,0,0,5⟩,1103926001663), (⟨false,0,0,6⟩,1154055131688337407), (⟨false,1,0,4⟩,1099630247152), (⟨false,1,0,5⟩,1152929218895805680),
     (⟨true,2,0,2⟩,234913792), (⟨false,2,0,3⟩,1099629195264), (⟨false,2,0,4⟩,1152929201712787456), (⟨true,3,0,1⟩,33554432),
     (⟨false,3,0,2⟩,1099629068288), (⟨false,3,0,3⟩,1152929201708335104)]),
   (((3,1),false), [(⟨false,0,0,5⟩,1103926001663), (⟨false,0,0,6⟩,1154055131688337407), (⟨false,0,1,4⟩,4364029900), (⟨false,0,1,5⟩,1130328496263116),
     (⟨false,1,0,4⟩,1099630247152), (⟨false,1,0,5⟩,1152929218895805680), (⟨false,1,1,3⟩,68275392), (⟨false,1,1,4⟩,4415703731392),
     (⟨true,2,0,2⟩,234913792), (⟨false,2,0,3⟩,1099629195264), (⟨false,2,0,4⟩,1152929201712787456), (⟨false,2,1,2⟩,67223552),
     (⟨false,2,1,3⟩,4398520713216), (⟨false,3,0,2⟩,1099629068288), (⟨false,3,0,3⟩,1152929201708335104), (⟨false,3,1,1⟩,67108864),
     (⟨false,3,1,2⟩,4398516273152)]),
   (((3,1),true), [(⟨false,0,0,6⟩,1154055131688337407), (⟨false,0,1,5⟩,1130328496263116), (⟨false,1,0,5⟩,1152929218895805680), (⟨false,1,1,4⟩,4415703731392),
     (⟨true,2,0,2⟩,234913792), (⟨false,2,0,4⟩,1152929201712787456), (⟨false,2,1,3⟩,4398520713216), (⟨false,3,0,3⟩,1152929201708335104),
     (⟨true,3,1,1⟩,134217728), (⟨false,3,1,2⟩,4398516273152)]),
   (((3,2),false), [(⟨false,0,0,6⟩,1154055131688337407), (⟨false,0,1,5⟩,1130328496263116), (⟨false,0,2,4⟩,1125930248376064), (⟨false,1,0,5⟩,1152929218895805680),
     (⟨false,1,1,4⟩,4415703731392), (⟨false,1,2,3⟩,17455844352), (⟨false,2,0,4⟩,1152929201712787456), (⟨false,2,1,3⟩,4398520713216),
     (⟨false,2,2,2⟩,272826368), (⟨false,3,0,3⟩,1152929201708335104), (⟨false,3,1,2⟩,4398516273152), (⟨false,3,2,1⟩,268435456)]),
   (((4,0),false), [(⟨false,0,0,5⟩,1103926001663), (⟨false,0,0,6⟩,1154055131688337407), (⟨false,1,0,4⟩,1099630247152), (⟨false,1,0,5⟩,1152929218895805680),
     (⟨false,2,0,3⟩,1099629195264), (⟨false,2,0,4⟩,1152929201712787456), (⟨false,3,0,2⟩,1099629068288), (⟨false,3,0,3⟩,1152929201708335104),
     (⟨false,4,0,1⟩,1099511627776), (⟨false,4,0,2⟩,1152929201188241408)]),
   (((4,0),true), [(⟨false,0,0,6⟩,1154055131688337407), (⟨false,1,0,5⟩,1152929218895805680), (⟨false,2,0,4⟩,1152929201712787456), (⟨false,3,0,3⟩,1152929201708335104),
     (⟨true,4,0,1⟩,2199023255552), (⟨false,4,0,2⟩,1152929201188241408)]),
   (((4,1),false), [(⟨false,0,0,6⟩,1154055131688337407), (⟨false,0,1,5⟩,1130328496263116), (⟨false,1,0,5⟩,1152929218895805680), (⟨false,1,1,4⟩,4415703731392),
     (⟨false,2,0,4⟩,1152929201712787456), (⟨false,2,1,3⟩,4398520713216), (⟨false,3,0,3⟩,1152929201708335104), (⟨false,3,1,2⟩,4398516273152),
     (⟨false,4,0,2⟩,1152929201188241408), (⟨false,4,1,1⟩,4398046511104)]),
   (((5,0),false), [(⟨false,0,0,6⟩,1154055131688337407), (⟨false,1,0,5⟩,1152929218895805680), (⟨false,2,0,4⟩,1152929201712787456), (⟨false,3,0,3⟩,1152929201708335104),
     (⟨false,4,0,2⟩,1152929201188241408), (⟨false,5,0,1⟩,1152921504606846976)])]

private def generatedRows6 : List Row :=
  (cellsList 6).map fun c =>
    (c, ((catalogList 6).filter fun t => c ∈ tileCells 6 t).map
      fun t => (t,cellMask (tileCells 6 t)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem rows6_eq : rows6 = generatedRows6 := by
  decide +kernel

private theorem available6_eq : cellMask (cells 6) = 1154055131688337407 := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
private theorem computation_six : searchRows rows6 1154055131688337407 [] 15 = false := by
  decide +kernel

private theorem no_separated_fifteen : ¬ Admits true 15 6 := by
  rintro ⟨_,tiles,hcard,hfit,hcover,hsep⟩
  have hn : searchRows rows6 (cellMask (cells 6)) [] 15 = true := by
    refine searchRows_complete 6 rows6 (cells 6) [] tiles 15 ?_ ?_ hfit ?_ ?_ hcard ?_
    · intro row hr t ht hc
      rw [rows6_eq, generatedRows6, List.mem_map] at hr
      obtain ⟨c,_,rfl⟩ := hr
      exact List.mem_map.mpr ⟨t,List.mem_filter.mpr ⟨catalogList_mem.mpr ht,by simpa using hc⟩,rfl⟩
    · intro c hc
      rw [rows6_eq, generatedRows6, List.map_map]
      simpa [Function.comp_def] using cellsList_mem.mpr hc
    · exact fun t _ _ h => (mem_filter.mp h).1
    · rintro ⟨⟨u,v⟩,d⟩ hc
      have hm := mem_cells.mp hc
      apply (existsUnique_congr _).mp (hcover u v d hm)
      intro t
      simp [tileCells, hm, mem_cells]
    · simpa using testSeparation_of_separated (hsep rfl)
  rw [available6_eq, computation_six] at hn
  contradiction

private def finiteSample : ℕ → ℕ × Finset Tile
  | 13 => (4, {⟨false,0,0,1⟩, ⟨true,0,0,1⟩, ⟨false,0,1,1⟩, ⟨true,0,0,2⟩, ⟨false,0,2,1⟩, ⟨true,0,2,1⟩,
    ⟨false,0,3,1⟩, ⟨false,1,0,1⟩, ⟨false,1,2,1⟩, ⟨false,2,0,1⟩, ⟨true,2,0,1⟩, ⟨false,2,1,1⟩,
    ⟨false,3,0,1⟩})
  | 14 => (5, {⟨false,0,0,1⟩, ⟨true,0,0,1⟩, ⟨false,0,1,1⟩, ⟨true,0,0,2⟩, ⟨false,0,2,1⟩, ⟨true,0,2,1⟩,
    ⟨false,0,3,1⟩, ⟨true,0,3,1⟩, ⟨false,0,4,1⟩, ⟨false,1,0,1⟩, ⟨false,1,2,1⟩, ⟨true,1,2,1⟩,
    ⟨false,1,3,1⟩, ⟨false,2,0,3⟩})
  | 15 => (6, {⟨false,0,0,1⟩, ⟨true,0,0,1⟩, ⟨false,0,1,1⟩, ⟨true,0,0,2⟩, ⟨false,0,2,1⟩, ⟨true,0,2,1⟩,
    ⟨false,0,3,1⟩, ⟨true,0,2,2⟩, ⟨false,0,4,1⟩, ⟨true,0,4,1⟩, ⟨false,0,5,1⟩, ⟨false,1,0,1⟩,
    ⟨false,1,2,1⟩, ⟨false,1,4,1⟩, ⟨false,2,0,4⟩})
  | 16 => (4, {⟨false,0,0,1⟩, ⟨true,0,0,1⟩, ⟨false,0,1,1⟩, ⟨true,0,1,1⟩, ⟨false,0,2,1⟩, ⟨true,0,2,1⟩,
    ⟨false,0,3,1⟩, ⟨false,1,0,1⟩, ⟨true,1,0,1⟩, ⟨false,1,1,1⟩, ⟨true,1,1,1⟩, ⟨false,1,2,1⟩,
    ⟨false,2,0,1⟩, ⟨true,2,0,1⟩, ⟨false,2,1,1⟩, ⟨false,3,0,1⟩})
  | 17 => (5, {⟨false,0,0,1⟩, ⟨true,0,0,1⟩, ⟨false,0,1,1⟩, ⟨true,0,1,1⟩, ⟨false,0,2,1⟩, ⟨true,0,2,1⟩,
    ⟨false,0,3,1⟩, ⟨true,0,3,1⟩, ⟨false,0,4,1⟩, ⟨false,1,0,1⟩, ⟨true,1,0,1⟩, ⟨false,1,1,1⟩,
    ⟨true,1,1,1⟩, ⟨false,1,2,1⟩, ⟨true,1,2,1⟩, ⟨false,1,3,1⟩, ⟨false,2,0,3⟩})
  | 18 => (6, {⟨false,0,0,1⟩, ⟨true,0,0,1⟩, ⟨false,0,1,1⟩, ⟨true,0,0,2⟩, ⟨false,0,2,1⟩, ⟨true,0,2,1⟩,
    ⟨false,0,3,1⟩, ⟨true,0,2,2⟩, ⟨false,0,4,1⟩, ⟨true,0,4,1⟩, ⟨false,0,5,1⟩, ⟨false,1,0,1⟩,
    ⟨false,1,2,1⟩, ⟨false,1,4,1⟩, ⟨false,2,0,2⟩, ⟨true,2,0,2⟩, ⟨false,2,2,2⟩, ⟨false,4,0,2⟩})
  | 19 => (5, {⟨false,0,0,1⟩, ⟨true,0,0,1⟩, ⟨false,0,1,1⟩, ⟨true,0,0,2⟩, ⟨false,0,2,1⟩, ⟨true,0,2,1⟩,
    ⟨false,0,3,1⟩, ⟨true,0,3,1⟩, ⟨false,0,4,1⟩, ⟨false,1,0,1⟩, ⟨false,1,2,1⟩, ⟨true,1,2,1⟩,
    ⟨false,1,3,1⟩, ⟨false,2,0,1⟩, ⟨true,2,0,1⟩, ⟨false,2,1,1⟩, ⟨true,2,1,1⟩, ⟨false,2,2,1⟩,
    ⟨false,3,0,2⟩})
  | 20 => (6, {⟨false,0,0,1⟩, ⟨true,0,0,1⟩, ⟨false,0,1,1⟩, ⟨true,0,1,1⟩, ⟨false,0,2,1⟩, ⟨true,0,0,3⟩,
    ⟨false,0,3,1⟩, ⟨true,0,3,1⟩, ⟨false,0,4,1⟩, ⟨true,0,4,1⟩, ⟨false,0,5,1⟩, ⟨false,1,0,1⟩,
    ⟨true,1,0,1⟩, ⟨false,1,1,1⟩, ⟨false,1,3,1⟩, ⟨true,1,3,1⟩, ⟨false,1,4,1⟩, ⟨false,2,0,1⟩,
    ⟨false,2,3,1⟩, ⟨false,3,0,3⟩})
  | 21 => (6, {⟨false,0,0,1⟩, ⟨true,0,0,1⟩, ⟨false,0,1,1⟩, ⟨true,0,0,2⟩, ⟨false,0,2,1⟩, ⟨true,0,2,1⟩,
    ⟨false,0,3,1⟩, ⟨true,0,2,2⟩, ⟨false,0,4,1⟩, ⟨true,0,4,1⟩, ⟨false,0,5,1⟩, ⟨false,1,0,1⟩,
    ⟨false,1,2,1⟩, ⟨false,1,4,1⟩, ⟨false,2,0,1⟩, ⟨true,2,0,1⟩, ⟨false,2,1,1⟩, ⟨true,2,0,2⟩,
    ⟨false,2,2,2⟩, ⟨false,3,0,1⟩, ⟨false,4,0,2⟩})
  | 22 => (5, {⟨false,0,0,1⟩, ⟨true,0,0,1⟩, ⟨false,0,1,1⟩, ⟨true,0,0,2⟩, ⟨false,0,2,1⟩, ⟨true,0,2,1⟩,
    ⟨false,0,3,1⟩, ⟨true,0,3,1⟩, ⟨false,0,4,1⟩, ⟨false,1,0,1⟩, ⟨false,1,2,1⟩, ⟨true,1,2,1⟩,
    ⟨false,1,3,1⟩, ⟨false,2,0,1⟩, ⟨true,2,0,1⟩, ⟨false,2,1,1⟩, ⟨true,2,1,1⟩, ⟨false,2,2,1⟩,
    ⟨false,3,0,1⟩, ⟨true,3,0,1⟩, ⟨false,3,1,1⟩, ⟨false,4,0,1⟩})
  | 23 => (7, {⟨false,0,0,1⟩, ⟨true,0,0,1⟩, ⟨false,0,1,1⟩, ⟨true,0,0,2⟩, ⟨false,0,2,1⟩, ⟨true,0,2,1⟩,
    ⟨false,0,3,1⟩, ⟨true,0,1,3⟩, ⟨false,0,4,1⟩, ⟨true,0,4,1⟩, ⟨false,0,5,1⟩, ⟨true,0,5,1⟩,
    ⟨false,0,6,1⟩, ⟨false,1,0,1⟩, ⟨false,1,2,1⟩, ⟨false,1,4,1⟩, ⟨true,1,4,1⟩, ⟨false,1,5,1⟩,
    ⟨false,2,0,1⟩, ⟨true,2,0,1⟩, ⟨false,2,1,1⟩, ⟨false,2,4,1⟩, ⟨false,3,0,4⟩})
  | 24 => (6, {⟨false,0,0,1⟩, ⟨true,0,0,1⟩, ⟨false,0,1,1⟩, ⟨true,0,0,2⟩, ⟨false,0,2,1⟩, ⟨true,0,2,1⟩,
    ⟨false,0,3,1⟩, ⟨true,0,2,2⟩, ⟨false,0,4,1⟩, ⟨true,0,4,1⟩, ⟨false,0,5,1⟩, ⟨false,1,0,1⟩,
    ⟨false,1,2,1⟩, ⟨false,1,4,1⟩, ⟨false,2,0,1⟩, ⟨true,2,0,1⟩, ⟨false,2,1,1⟩, ⟨true,2,0,2⟩,
    ⟨false,2,2,1⟩, ⟨true,2,2,1⟩, ⟨false,2,3,1⟩, ⟨false,3,0,1⟩, ⟨false,3,2,1⟩, ⟨false,4,0,2⟩})
  | 25 => (5, {⟨false,0,0,1⟩, ⟨true,0,0,1⟩, ⟨false,0,1,1⟩, ⟨true,0,1,1⟩, ⟨false,0,2,1⟩, ⟨true,0,2,1⟩,
    ⟨false,0,3,1⟩, ⟨true,0,3,1⟩, ⟨false,0,4,1⟩, ⟨false,1,0,1⟩, ⟨true,1,0,1⟩, ⟨false,1,1,1⟩,
    ⟨true,1,1,1⟩, ⟨false,1,2,1⟩, ⟨true,1,2,1⟩, ⟨false,1,3,1⟩, ⟨false,2,0,1⟩, ⟨true,2,0,1⟩,
    ⟨false,2,1,1⟩, ⟨true,2,1,1⟩, ⟨false,2,2,1⟩, ⟨false,3,0,1⟩, ⟨true,3,0,1⟩, ⟨false,3,1,1⟩,
    ⟨false,4,0,1⟩})
  | 26 => (7, {⟨false,0,0,1⟩, ⟨true,0,0,1⟩, ⟨false,0,1,1⟩, ⟨true,0,0,2⟩, ⟨false,0,2,1⟩, ⟨true,0,2,1⟩,
    ⟨false,0,3,1⟩, ⟨true,0,1,3⟩, ⟨false,0,4,1⟩, ⟨true,0,4,1⟩, ⟨false,0,5,1⟩, ⟨true,0,5,1⟩,
    ⟨false,0,6,1⟩, ⟨false,1,0,1⟩, ⟨false,1,2,1⟩, ⟨false,1,4,1⟩, ⟨true,1,4,1⟩, ⟨false,1,5,1⟩,
    ⟨false,2,0,1⟩, ⟨true,2,0,1⟩, ⟨false,2,1,1⟩, ⟨false,2,4,1⟩, ⟨false,3,0,2⟩, ⟨true,3,0,2⟩,
    ⟨false,3,2,2⟩, ⟨false,5,0,2⟩})
  | 27 => (6, {⟨false,0,0,1⟩, ⟨true,0,0,1⟩, ⟨false,0,1,1⟩, ⟨true,0,0,2⟩, ⟨false,0,2,1⟩, ⟨true,0,2,1⟩,
    ⟨false,0,3,1⟩, ⟨true,0,2,2⟩, ⟨false,0,4,1⟩, ⟨true,0,4,1⟩, ⟨false,0,5,1⟩, ⟨false,1,0,1⟩,
    ⟨false,1,2,1⟩, ⟨false,1,4,1⟩, ⟨false,2,0,1⟩, ⟨true,2,0,1⟩, ⟨false,2,1,1⟩, ⟨true,2,0,2⟩,
    ⟨false,2,2,1⟩, ⟨true,2,2,1⟩, ⟨false,2,3,1⟩, ⟨false,3,0,1⟩, ⟨false,3,2,1⟩, ⟨false,4,0,1⟩,
    ⟨true,4,0,1⟩, ⟨false,4,1,1⟩, ⟨false,5,0,1⟩})
  | 28 => (6, {⟨false,0,0,1⟩, ⟨true,0,0,1⟩, ⟨false,0,1,1⟩, ⟨true,0,1,1⟩, ⟨false,0,2,1⟩, ⟨true,0,0,3⟩,
    ⟨false,0,3,1⟩, ⟨true,0,3,1⟩, ⟨false,0,4,1⟩, ⟨true,0,4,1⟩, ⟨false,0,5,1⟩, ⟨false,1,0,1⟩,
    ⟨true,1,0,1⟩, ⟨false,1,1,1⟩, ⟨false,1,3,1⟩, ⟨true,1,3,1⟩, ⟨false,1,4,1⟩, ⟨false,2,0,1⟩,
    ⟨false,2,3,1⟩, ⟨false,3,0,1⟩, ⟨true,3,0,1⟩, ⟨false,3,1,1⟩, ⟨true,3,1,1⟩, ⟨false,3,2,1⟩,
    ⟨false,4,0,1⟩, ⟨true,4,0,1⟩, ⟨false,4,1,1⟩, ⟨false,5,0,1⟩})
  | 29 => (7, {⟨false,0,0,1⟩, ⟨true,0,0,1⟩, ⟨false,0,1,1⟩, ⟨true,0,0,2⟩, ⟨false,0,2,1⟩, ⟨true,0,2,1⟩,
    ⟨false,0,3,1⟩, ⟨true,0,1,3⟩, ⟨false,0,4,1⟩, ⟨true,0,4,1⟩, ⟨false,0,5,1⟩, ⟨true,0,5,1⟩,
    ⟨false,0,6,1⟩, ⟨false,1,0,1⟩, ⟨false,1,2,1⟩, ⟨false,1,4,1⟩, ⟨true,1,4,1⟩, ⟨false,1,5,1⟩,
    ⟨false,2,0,1⟩, ⟨true,2,0,1⟩, ⟨false,2,1,1⟩, ⟨false,2,4,1⟩, ⟨false,3,0,1⟩, ⟨true,3,0,1⟩,
    ⟨false,3,1,1⟩, ⟨true,3,0,2⟩, ⟨false,3,2,2⟩, ⟨false,4,0,1⟩, ⟨false,5,0,2⟩})
  | 30 => (6, {⟨false,0,0,1⟩, ⟨true,0,0,1⟩, ⟨false,0,1,1⟩, ⟨true,0,0,2⟩, ⟨false,0,2,1⟩, ⟨true,0,2,1⟩,
    ⟨false,0,3,1⟩, ⟨true,0,2,2⟩, ⟨false,0,4,1⟩, ⟨true,0,4,1⟩, ⟨false,0,5,1⟩, ⟨false,1,0,1⟩,
    ⟨false,1,2,1⟩, ⟨false,1,4,1⟩, ⟨false,2,0,1⟩, ⟨true,2,0,1⟩, ⟨false,2,1,1⟩, ⟨true,2,1,1⟩,
    ⟨false,2,2,1⟩, ⟨true,2,2,1⟩, ⟨false,2,3,1⟩, ⟨false,3,0,1⟩, ⟨true,3,0,1⟩, ⟨false,3,1,1⟩,
    ⟨true,3,1,1⟩, ⟨false,3,2,1⟩, ⟨false,4,0,1⟩, ⟨true,4,0,1⟩, ⟨false,4,1,1⟩, ⟨false,5,0,1⟩})
  | 31 => (7, {⟨false,0,0,1⟩, ⟨true,0,0,1⟩, ⟨false,0,1,1⟩, ⟨true,0,0,2⟩, ⟨false,0,2,1⟩, ⟨true,0,2,1⟩,
    ⟨false,0,3,1⟩, ⟨true,0,2,2⟩, ⟨false,0,4,1⟩, ⟨true,0,4,1⟩, ⟨false,0,5,1⟩, ⟨true,0,5,1⟩,
    ⟨false,0,6,1⟩, ⟨false,1,0,1⟩, ⟨false,1,2,1⟩, ⟨false,1,4,1⟩, ⟨true,1,4,1⟩, ⟨false,1,5,1⟩,
    ⟨false,2,0,1⟩, ⟨true,2,0,1⟩, ⟨false,2,1,1⟩, ⟨true,2,1,1⟩, ⟨false,2,2,1⟩, ⟨true,2,1,2⟩,
    ⟨false,2,3,2⟩, ⟨false,3,0,2⟩, ⟨true,4,0,1⟩, ⟨false,4,1,1⟩, ⟨true,4,1,1⟩, ⟨false,4,2,1⟩,
    ⟨false,5,0,2⟩})
  | 32 => (7, {⟨false,0,0,1⟩, ⟨true,0,0,1⟩, ⟨false,0,1,1⟩, ⟨true,0,0,2⟩, ⟨false,0,2,1⟩, ⟨true,0,2,1⟩,
    ⟨false,0,3,1⟩, ⟨true,0,1,3⟩, ⟨false,0,4,1⟩, ⟨true,0,4,1⟩, ⟨false,0,5,1⟩, ⟨true,0,5,1⟩,
    ⟨false,0,6,1⟩, ⟨false,1,0,1⟩, ⟨false,1,2,1⟩, ⟨false,1,4,1⟩, ⟨true,1,4,1⟩, ⟨false,1,5,1⟩,
    ⟨false,2,0,1⟩, ⟨true,2,0,1⟩, ⟨false,2,1,1⟩, ⟨false,2,4,1⟩, ⟨false,3,0,1⟩, ⟨true,3,0,1⟩,
    ⟨false,3,1,1⟩, ⟨true,3,0,2⟩, ⟨false,3,2,1⟩, ⟨true,3,2,1⟩, ⟨false,3,3,1⟩, ⟨false,4,0,1⟩,
    ⟨false,4,2,1⟩, ⟨false,5,0,2⟩})
  | 33 => (6, {⟨false,0,0,1⟩, ⟨true,0,0,1⟩, ⟨false,0,1,1⟩, ⟨true,0,0,2⟩, ⟨false,0,2,1⟩, ⟨true,0,2,1⟩,
    ⟨false,0,3,1⟩, ⟨true,0,3,1⟩, ⟨false,0,4,1⟩, ⟨true,0,4,1⟩, ⟨false,0,5,1⟩, ⟨false,1,0,1⟩,
    ⟨false,1,2,1⟩, ⟨true,1,2,1⟩, ⟨false,1,3,1⟩, ⟨true,1,3,1⟩, ⟨false,1,4,1⟩, ⟨false,2,0,1⟩,
    ⟨true,2,0,1⟩, ⟨false,2,1,1⟩, ⟨true,2,1,1⟩, ⟨false,2,2,1⟩, ⟨true,2,2,1⟩, ⟨false,2,3,1⟩,
    ⟨false,3,0,1⟩, ⟨true,3,0,1⟩, ⟨false,3,1,1⟩, ⟨true,3,1,1⟩, ⟨false,3,2,1⟩, ⟨false,4,0,1⟩,
    ⟨true,4,0,1⟩, ⟨false,4,1,1⟩, ⟨false,5,0,1⟩})
  | _ => (0, ∅)

set_option maxHeartbeats 3000000 in
private theorem finite_samples (n : ℕ) (hn : 13 ≤ n) (hn' : n < 34) :
    Admits false n (finiteSample n).1 ∧
      (3*(finiteSample n).1 < n+2 ∨ (n = 15 ∧ (finiteSample n).1 = 6)) := by
  have hc : checkTiling (finiteSample n).1 n false (finiteSample n).2 := by
    interval_cases n <;> decide +kernel
  refine ⟨checked_admits hc, ?_⟩
  clear hc
  interval_cases n <;> decide

private theorem admits_smaller {n m : ℕ} (hn : 12 < n) (hs : Admits true n m) :
    ∃ k < m, Admits false n k := by
  obtain ⟨hm,tiles,hcard,hfit,hcover,hsep⟩ := hs
  have hbound : n+2 ≤ 3*m := by
    simpa only [hcard] using separated_tile_bound hm ⟨hfit,hcover⟩ (hsep rfl)
  by_cases hh : 34 ≤ n
  · obtain ⟨l,hl,hb⟩ := admits_strip hh
    exact ⟨l,by omega,hl⟩
  · obtain ⟨hf,hb⟩ := finite_samples n (by omega) (by omega)
    refine ⟨(finiteSample n).1, ?_, hf⟩
    rcases hb with hb | ⟨rfl,he⟩
    · omega
    · have hne : m ≠ 6 := by
        rintro rfl
        exact no_separated_fifteen ⟨hm,tiles,hcard,hfit,hcover,hsep⟩
      omega

private theorem comparison : ∀ n : ℕ, 12 < n →
    minSide false n < minSide true n := by
  intro n hn
  classical
  have hs := admits_separated hn
  obtain ⟨k,hlt,hk⟩ := admits_smaller hn (Nat.find_spec hs)
  simp only [minSide, dif_pos hs, dif_pos (show ∃ m, Admits false n m from ⟨k,hk⟩)]
  exact lt_of_le_of_lt (Nat.find_min' _ hk) hlt

end OMA.A300001Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a300001.main :=
  OMA.A300001Proof.comparison
