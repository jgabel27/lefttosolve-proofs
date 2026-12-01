import OMAStatements.S_mo_289501
import Mathlib

/-!
The witness is the fifth power of the cycle on seventeen vertices.
A ten-branch minor would need many singleton and two-vertex branches. After rotating
the singleton vertices into six consecutive positions, a small vertex cover limits
how many two-vertex branches can meet them. For the opposite inequality the proof
gives an explicit ten-branch minor after each possible identification.
-/

namespace OMA.MO289501Proof

open OMA.S_mo_289501
open Finset
open scoped BigOperators

private abbrev V := Fin 17

private def cycleAdj (x y : V) : Prop :=
  x ≠ y ∧ ((x - y).val ≤ 5 ∨ 12 ≤ (x - y).val)

private instance : DecidableRel cycleAdj := fun x y => by
  unfold cycleAdj
  infer_instance

private theorem cycleAdj_symm : ∀ x y : V, cycleAdj x y → cycleAdj y x := by decide

private def graph : SimpleGraph V where
  Adj := cycleAdj
  symm := ⟨cycleAdj_symm⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private instance : DecidableRel graph.Adj := inferInstanceAs (DecidableRel cycleAdj)

private theorem rot_left_inv : ∀ a x : V, x - a + a = x := by decide
private theorem rot_right_inv : ∀ a x : V, x + a - a = x := by decide
private theorem rot_zero : ∀ a : V, a - a = 0 := by decide

private def rotation (a : V) : V ≃ V where
  toFun x := x - a
  invFun x := x + a
  left_inv := rot_left_inv a
  right_inv := rot_right_inv a

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem rotation_adj : ∀ a x y : V, graph.Adj (x - a) (y - a) ↔ graph.Adj x y := by
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem positioned :
    ∀ a s x : V, (a - s).val ≤ 5 →
      ((a - x).val ≤ 5 → (a - x).val ≤ (a - s).val) →
      (x = a ∨ graph.Adj a x) → (x = s ∨ graph.Adj s x) → (x - s).val < 6 := by
  decide

private theorem start_of_clique (S : Finset V) (hne : S.Nonempty)
    (hclique : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → graph.Adj x y) :
    ∃ s ∈ S, ∀ x ∈ S, (x - s).val < 6 := by
  obtain ⟨a, ha⟩ := hne
  let T := S.filter fun x => (a - x).val ≤ 5
  have hT : T.Nonempty := ⟨a, mem_filter.mpr ⟨ha, by simp⟩⟩
  obtain ⟨s, hs, hmax⟩ := T.exists_max_image (fun x => (a - x).val) hT
  have hs' := mem_filter.mp hs
  refine ⟨s, hs'.1, fun x hx => positioned a s x hs'.2
    (fun h => hmax x (mem_filter.mpr ⟨hx, h⟩)) ?_ ?_⟩
  · exact or_iff_not_imp_left.mpr fun h => hclique a ha x hx (Ne.symm h)
  · exact or_iff_not_imp_left.mpr fun h => hclique s hs'.1 x hx (Ne.symm h)

private def firstSix : Fin 6 ↪ V :=
  ⟨Fin.castLE (by decide), Fin.castLE_injective (by decide)⟩

private def extend (S : Finset (Fin 6)) : Finset V := S.map firstSix

private def cover (S : Finset (Fin 6)) : Finset V :=
  let holes := univ \ S
  extend holes ∪ holes.image fun t =>
    if ∃ u ∈ S, t < u then (firstSix t + 6) else (firstSix t + 11)

private theorem cover_card (S : Finset (Fin 6)) : (cover S).card ≤ 2 * (6 - S.card) := by
  unfold cover
  dsimp
  calc
    _ ≤ (extend (univ \ S)).card + ((univ \ S).image _).card := card_union_le _ _
    _ ≤ (univ \ S).card + (univ \ S).card :=
      Nat.add_le_add (card_map _).le card_image_le
    _ = _ := by simp [card_sdiff_of_subset (subset_univ S), two_mul]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem cover_edges :
    ∀ S : Finset (Fin 6), 0 ∈ S → 3 ≤ S.card →
      ∀ x y : V, x ∉ extend S → y ∉ extend S → graph.Adj x y →
        (∀ z ∈ S, graph.Adj (firstSix z) x ∨ graph.Adj (firstSix z) y) →
        x ∈ cover S ∨ y ∈ cover S := by
  decide

private theorem cover_for_clique (S : Finset V) (hcard : 3 ≤ S.card)
    (hclique : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → graph.Adj x y) :
    S.card ≤ 6 ∧
      ∃ C : Finset V, C.card ≤ 2 * (6 - S.card) ∧
        ∀ x y : V, x ∉ S → y ∉ S → graph.Adj x y →
          (∀ z ∈ S, graph.Adj z x ∨ graph.Adj z y) → x ∈ C ∨ y ∈ C := by
  obtain ⟨s, hs, hstart⟩ := start_of_clique S (card_pos.mp (by omega)) hclique
  let e := rotation s
  let T := (univ : Finset (Fin 6)).filter fun x => e.symm (firstSix x) ∈ S
  have T_mem (x : Fin 6) : x ∈ T ↔ e.symm (firstSix x) ∈ S := by simp [T]
  have hT : extend T = S.map e.toEmbedding := by
    ext x
    simp only [extend, mem_map, Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨_, (T_mem a).1 ha, e.apply_symm_apply _⟩
    · rintro ⟨a, ha, rfl⟩
      let b : Fin 6 := ⟨(e a).val, hstart a ha⟩
      have hb : firstSix b = e a := Fin.ext rfl
      exact ⟨b, (T_mem b).2 (by rwa [hb, e.symm_apply_apply]), hb⟩
  have hTcard : T.card = S.card := by
    simpa only [extend, card_map] using congrArg Finset.card hT
  have hTzero : 0 ∈ T := (T_mem 0).2 (by
    have h : firstSix 0 = e s := (rot_zero s).symm
    rwa [h, e.symm_apply_apply])
  refine ⟨hTcard ▸ (card_le_univ T), (cover T).map e.symm.toEmbedding,
    by simpa only [card_map, hTcard] using cover_card T, ?_⟩
  intro x y hx hy hxy ht
  have hmem (v : V) : e v ∈ extend T ↔ v ∈ S := by simp [hT]
  have hadj (v w : V) : graph.Adj (e v) (e w) ↔ graph.Adj v w := rotation_adj s v w
  have htouch (a : Fin 6) (ha : a ∈ T) :
      graph.Adj (firstSix a) (e x) ∨ graph.Adj (firstSix a) (e y) := by
    simpa only [← hadj (e.symm (firstSix a)) _, e.apply_symm_apply] using
      ht (e.symm (firstSix a)) ((T_mem a).1 ha)
  have hit := cover_edges T hTzero (hTcard.symm ▸ hcard) (e x) (e y)
    (hx ∘ (hmem x).1) (hy ∘ (hmem y).1) ((hadj x y).2 hxy) htouch
  simpa using hit

private theorem upper_packing (B : Fin 10 → Finset V)
    (hpos : ∀ i, 0 < (B i).card)
    (hdis : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (htouch : ∀ i j, i ≠ j → ∃ x ∈ B i, ∃ y ∈ B j, graph.Adj x y)
    (hedge : ∀ i x y, B i = {x, y} → x ≠ y → graph.Adj x y) : False := by
  let I := univ.filter fun i => (B i).card = 1
  let J := univ.filter fun i => (B i).card = 2
  have hi (i : Fin 10) : i ∈ I ↔ (B i).card = 1 := by simp [I]
  have hj (i : Fin 10) : i ∈ J ↔ (B i).card = 2 := by simp [J]
  let S := I.biUnion B
  have union_card (A : Finset (Fin 10)) :
      (A.biUnion B).card = ∑ i ∈ A, (B i).card :=
    card_biUnion (fun i _ j _ h => hdis i j h)
  have hsize : ∑ i, (B i).card ≤ 17 := by
    rw [← union_card]
    exact card_le_univ _
  have hone : S.card = I.card := by
    calc
      S.card = ∑ i ∈ I, (B i).card := union_card I
      _ = ∑ _i ∈ I, 1 := sum_congr rfl fun i hm => (hi i).1 hm
      _ = I.card := by simp
  have hcount :
      30 ≤ (∑ i, (B i).card) + 2 * I.card + J.card := by
    have hparts : (∑ i : Fin 10, if i ∈ I then 2 else 0 : ℕ) = 2 * I.card := by
      rw [← sum_filter]
      simp [Nat.mul_comm]
    have hpairs : (∑ i : Fin 10, if i ∈ J then 1 else 0 : ℕ) = J.card := by
      rw [← sum_filter]
      simp
    rw [← hparts, ← hpairs, ← sum_add_distrib, ← sum_add_distrib]
    calc
      30 = ∑ _i : Fin 10, (3 : ℕ) := by simp
      _ ≤ _ := sum_le_sum fun i _ => by
        have h := hpos i
        simp only [hi, hj]
        split_ifs <;> omega
  have hIJ : Disjoint I J := by
    rw [Finset.disjoint_left]
    intro i hI hJ
    have h1 := (hi i).1 hI
    have h2 := (hj i).1 hJ
    omega
  have hIJcard : I.card + J.card ≤ 10 := by
    rw [← card_union_of_disjoint hIJ]
    exact card_le_univ _
  have hclique : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → graph.Adj x y := by
    intro x hx y hy hxy
    obtain ⟨i, hI, hxi⟩ := mem_biUnion.mp hx
    obtain ⟨j, hJ, hyj⟩ := mem_biUnion.mp hy
    have hBi := Finset.card_le_one.mp ((hi i).1 hI).le
    have hBj := Finset.card_le_one.mp ((hi j).1 hJ).le
    have hij : i ≠ j := fun e => hxy (hBi x hxi y (e ▸ hyj))
    obtain ⟨a, ha, b, hb, hab⟩ := htouch i j hij
    rwa [hBi a ha x hxi, hBj b hb y hyj] at hab
  obtain ⟨hsix, C, hC, hcovers⟩ :=
    cover_for_clique S (by omega) hclique
  have meet (i : Fin 10) (hJ : i ∈ J) : ∃ c, c ∈ B i ∧ c ∈ C := by
    obtain ⟨x, y, hxy, heq⟩ := card_eq_two.mp ((hj i).1 hJ)
    have outside (a : V) (ha : a ∈ B i) : a ∉ S := by
      intro hS
      obtain ⟨j, hI, hjmem⟩ := mem_biUnion.mp hS
      have hne : i ≠ j := fun e => Finset.disjoint_left.mp hIJ hI (e ▸ hJ)
      exact Finset.disjoint_left.mp (hdis i j hne) ha hjmem
    have hx : x ∈ B i := by simp [heq]
    have hy : y ∈ B i := by simp [heq]
    have hmeet (z : V) (hz : z ∈ S) : graph.Adj z x ∨ graph.Adj z y := by
      obtain ⟨j, hI, hzj⟩ := mem_biUnion.mp hz
      have hne : j ≠ i := fun e => Finset.disjoint_left.mp hIJ (e ▸ hI) hJ
      obtain ⟨a, ha, b, hb, hab⟩ := htouch j i hne
      rw [Finset.card_le_one.mp ((hi j).1 hI).le a ha z hzj] at hab
      simp only [heq, mem_insert, mem_singleton] at hb
      exact hb.elim (fun e => Or.inl (e ▸ hab)) (fun e => Or.inr (e ▸ hab))
    exact (hcovers x y (outside x hx) (outside y hy) (hedge i x y heq hxy) hmeet).elim
      (fun h => ⟨x, hx, h⟩) (fun h => ⟨y, hy, h⟩)
  have hJcard : J.card ≤ C.card := by
    let pick (i : {i // i ∈ J}) := Classical.choose (meet i i.property)
    have hpick (i : {i // i ∈ J}) := Classical.choose_spec (meet i i.property)
    have hinj : Function.Injective (fun i : {i // i ∈ J} => (⟨pick i, (hpick i).2⟩ : C)) := by
      intro i j e
      apply Subtype.ext
      by_contra hne
      exact (Finset.disjoint_left.mp (hdis i j hne)) (hpick i).1
        (by
          change pick i ∈ B j
          have ep : pick i = pick j := congrArg Subtype.val e
          rw [ep]
          exact (hpick j).1)
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective _ hinj
  omega

private theorem connected_pair_adj {W : Type*} {G : SimpleGraph W} {x y : W}
    (hne : x ≠ y) (hc : (G.induce ({x, y} : Set W)).Connected) : G.Adj x y := by
  let a : ({x, y} : Set W) := ⟨x, by simp⟩
  let b : ({x, y} : Set W) := ⟨y, by simp⟩
  have hne' : a ≠ b := fun h => hne (congrArg Subtype.val h)
  obtain ⟨c, hac⟩ := (G.induce ({x, y} : Set W)).mem_support.mp
    (SimpleGraph.mem_support_of_reachable hne' (hc a b))
  have hm : c.val = x ∨ c.val = y := c.property
  have hd : G.Adj x c.val := hac
  rcases hm with hm | hm
  · rw [hm] at hd
    exact (G.irrefl hd).elim
  · rwa [hm] at hd

private theorem no_ten_minor : ¬ HasCompleteMinor graph 10 := by
  rintro ⟨branch, hcon, hdis, htouch⟩
  classical
  let B (i : Fin 10) : Finset V := (branch i).toFinset
  have hB (i : Fin 10) (x : V) : x ∈ B i ↔ x ∈ branch i := Set.mem_toFinset
  refine upper_packing B (fun i => card_pos.mpr ?_) (fun i j hne => ?_)
    (fun i j hne => ?_) (fun i x y heq hxy => ?_)
  · obtain ⟨a⟩ := (hcon i).nonempty
    exact ⟨a.val, (hB i a.val).2 a.property⟩
  · exact Finset.disjoint_left.mpr fun a ha hb =>
      Set.disjoint_left.mp (hdis i j hne) ((hB i a).1 ha) ((hB j a).1 hb)
  · obtain ⟨x, hx, y, hy, hxy⟩ := htouch i j hne
    exact ⟨x, (hB i x).2 hx, y, (hB j y).2 hy, hxy⟩
  · have hEq : branch i = {x, y} := by
      ext z
      rw [← hB, heq]
      simp
    exact connected_pair_adj hxy (hEq ▸ hcon i)

private theorem minor_card_le {W : Type*} [Fintype W] {G : SimpleGraph W} {k : ℕ}
    (h : HasCompleteMinor G k) : k ≤ Fintype.card W := by
  obtain ⟨branch, hcon, hdis, _⟩ := h
  classical
  let choose (i : Fin k) : W := (Classical.choice (hcon i).nonempty).val
  have choose_mem (i : Fin k) : choose i ∈ branch i :=
    (Classical.choice (hcon i).nonempty).property
  have hinj : Function.Injective choose := by
    intro i j e
    by_contra hne
    exact (Set.disjoint_left.mp (hdis i j hne)) (choose_mem i)
      (e.symm ▸ choose_mem j)
  simpa using Fintype.card_le_of_injective _ hinj

private theorem hadwiger_upper : hadwigerNumber graph ≤ 9 := by
  apply csSup_le'
  intro k hk
  by_contra h
  have hle : 10 ≤ k := by omega
  let f : Fin 10 → Fin k := Fin.castLE hle
  have hf : Function.Injective f := Fin.castLE_injective hle
  obtain ⟨branch, hcon, hdis, htouch⟩ := hk
  exact no_ten_minor ⟨branch ∘ f, fun i => hcon (f i), fun i j hij => hdis _ _ (hf.ne hij),
    fun i j hij => htouch _ _ (hf.ne hij)⟩

private def deletionColor (x : V) : Fin 8 :=
  ⟨((x * 15).val - 1) / 2, by have h := (x * 15).isLt; omega⟩

private theorem deletionColor_valid :
    ∀ x y : V, x ≠ 0 → y ≠ 0 → graph.Adj x y →
      deletionColor x ≠ deletionColor y := by
  decide

private theorem rotation_zero_iff : ∀ a x : V, x - a = 0 ↔ x = a := by decide

private theorem deletion_colorable (v : V) : (graph.induce {x | x ≠ v}).Colorable 8 := by
  refine ⟨SimpleGraph.Coloring.mk (fun x => deletionColor (x.val - v)) ?_⟩
  intro x y h
  exact deletionColor_valid _ _ (fun hx => x.property ((rotation_zero_iff v _).mp hx))
    (fun hy => y.property ((rotation_zero_iff v _).mp hy))
    ((rotation_adj v x.val y.val).mpr h)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem no_independent_triple :
    ∀ x y z : V, x ≠ y → x ≠ z → y ≠ z →
      graph.Adj x y ∨ graph.Adj x z ∨ graph.Adj y z := by
  decide

private theorem not_eight_colorable : ¬ graph.Colorable 8 := by
  rintro ⟨col⟩
  let fiber (j : Fin 8) := univ.filter fun x : V => col x = j
  have hcap (j : Fin 8) : (fiber j).card ≤ 2 := by
    by_contra! h
    obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := two_lt_card.mp h
    have hx' := (mem_filter.mp hx).2
    have hy' := (mem_filter.mp hy).2
    have hz' := (mem_filter.mp hz).2
    rcases no_independent_triple x y z hxy hxz hyz with e | e | e
    · exact col.valid e (hx'.trans hy'.symm)
    · exact col.valid e (hx'.trans hz'.symm)
    · exact col.valid e (hy'.trans hz'.symm)
  have hsize : 17 = ∑ j, (fiber j).card := by
    simpa only [card_univ, Fintype.card_fin] using
      card_eq_sum_card_fiberwise (f := fun x => col x)
        (s := univ) (t := univ) (fun _ _ => mem_univ _)
  have hsum : (∑ j, (fiber j).card) ≤ ∑ _j : Fin 8, (2 : ℕ) :=
    sum_le_sum fun j _ => hcap j
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  omega

private theorem vertex_critical (v : V) :
    (graph.induce {x | x ≠ v}).chromaticNumber < graph.chromaticNumber :=
  lt_of_le_of_lt (deletion_colorable v).chromaticNumber_le
    (lt_of_not_ge fun h => not_eight_colorable (SimpleGraph.chromaticNumber_le_iff_colorable.mp h))

private def endpoints (d : V) : Fin 10 → V × V :=
  match d.val with
  | 6 => ![(0, 0), (8, 8), (11, 11), (12, 12), (1, 13), (2, 7), (3, 15), (4, 16), (5, 9), (10, 14)]
  | 7 => ![(0, 0), (9, 9), (11, 11), (13, 13), (1, 6), (2, 14), (3, 8), (4, 16), (5, 10), (12, 15)]
  | 8 => ![(0, 0), (2, 2), (4, 4), (6, 6), (1, 13), (3, 15), (5, 10), (7, 12), (9, 14), (11, 16)]
  | 9 => ![(0, 0), (3, 3), (4, 4), (6, 6), (1, 14), (2, 15), (5, 10), (7, 12), (8, 13), (11, 16)]
  | 10 => ![(0, 0), (2, 2), (4, 4), (6, 6), (1, 13), (3, 15), (5, 8), (7, 12), (9, 14), (11, 16)]
  | 11 => ![(0, 0), (2, 2), (5, 5), (6, 6), (1, 13), (3, 8), (4, 16), (7, 12), (9, 14), (10, 15)]
  | _ => fun _ => (0, 0)

private def missing (d : V) : Prop := 6 ≤ d.val ∧ d.val ≤ 11

private instance (d : V) : Decidable (missing d) := by unfold missing; infer_instance

private def quotientAdj (d x y : V) : Prop :=
  x ≠ y ∧ ((graph.Adj x y ∨ (x = 0 ∧ graph.Adj d y)) ∨
    (graph.Adj y x ∨ (y = 0 ∧ graph.Adj d x)))

private instance (d x y : V) : Decidable (quotientAdj d x y) := by
  unfold quotientAdj
  infer_instance

private theorem missing_of_nonedge :
    ∀ u v : V, u ≠ v → ¬ graph.Adj u v → missing (v - u) := by decide

private theorem quotient_adj_iff (u v : V) (x y : {p : V // p ≠ v}) :
    (identify graph u v).Adj x y ↔ quotientAdj (v - u) (x.val - u) (y.val - u) := by
  have hne : x.val - u ≠ y.val - u ↔ x ≠ y := by
    exact not_congr ⟨fun h => Subtype.ext ((rotation u).injective h),
      fun h => congrArg (fun z : {p : V // p ≠ v} => z.val - u) h⟩
  simp only [identify, SimpleGraph.fromRel_adj, quotientAdj, rotation_adj,
    rotation_zero_iff, hne]

private theorem endpoints_avoid :
    ∀ d : V, missing d → ∀ i : Fin 10, (endpoints d i).1 ≠ d ∧ (endpoints d i).2 ≠ d := by
  decide

private theorem endpoints_connected :
    ∀ d : V, missing d → ∀ i : Fin 10,
      (endpoints d i).1 = (endpoints d i).2 ∨ quotientAdj d (endpoints d i).1 (endpoints d i).2 := by
  decide

private theorem endpoints_disjoint :
    ∀ d : V, missing d → ∀ i j : Fin 10, i ≠ j →
      (endpoints d i).1 ≠ (endpoints d j).1 ∧ (endpoints d i).1 ≠ (endpoints d j).2 ∧
      (endpoints d i).2 ≠ (endpoints d j).1 ∧ (endpoints d i).2 ≠ (endpoints d j).2 := by
  decide

private theorem endpoints_touch :
    ∀ d : V, missing d → ∀ i j : Fin 10, i ≠ j →
      quotientAdj d (endpoints d i).1 (endpoints d j).1 ∨
      quotientAdj d (endpoints d i).1 (endpoints d j).2 ∨
      quotientAdj d (endpoints d i).2 (endpoints d j).1 ∨
      quotientAdj d (endpoints d i).2 (endpoints d j).2 := by
  decide

private theorem minor_from_pairs {W : Type*} {H : SimpleGraph W} {k : ℕ}
    (a b : Fin k → W) (hconn : ∀ i, a i = b i ∨ H.Adj (a i) (b i))
    (hdisj : ∀ i j, i ≠ j → a i ≠ a j ∧ a i ≠ b j ∧ b i ≠ a j ∧ b i ≠ b j)
    (htouch : ∀ i j, i ≠ j → H.Adj (a i) (a j) ∨ H.Adj (a i) (b j) ∨
      H.Adj (b i) (a j) ∨ H.Adj (b i) (b j)) : HasCompleteMinor H k := by
  let branch (i : Fin k) : Set W := {a i, b i}
  refine ⟨branch, ?_, ?_, ?_⟩
  · intro i
    let v : branch i := ⟨a i, by simp [branch]⟩
    apply SimpleGraph.Connected.of_isUniversal (v := v)
    intro w hne
    have hm : w.val = a i ∨ w.val = b i := w.property
    have hna : w.val ≠ a i := fun h => hne (Subtype.ext h.symm)
    have hb : w.val = b i := hm.resolve_left hna
    change H.Adj (a i) w.val
    rw [hb]
    exact (hconn i).resolve_left (fun h => hna (hb.trans h.symm))
  · intro i j hij
    obtain ⟨haa, hab, hba, hbb⟩ := hdisj i j hij
    apply Set.disjoint_left.mpr
    intro v hv hw
    simp only [branch, Set.mem_insert_iff, Set.mem_singleton_iff] at hv hw
    rcases hv with hv | hv <;> rcases hw with hw | hw
    · exact haa (hv.symm.trans hw)
    · exact hab (hv.symm.trans hw)
    · exact hba (hv.symm.trans hw)
    · exact hbb (hv.symm.trans hw)
  · intro i j hij
    rcases htouch i j hij with hab | hab | hab | hab
    · exact ⟨a i, by simp [branch], a j, by simp [branch], hab⟩
    · exact ⟨a i, by simp [branch], b j, by simp [branch], hab⟩
    · exact ⟨b i, by simp [branch], a j, by simp [branch], hab⟩
    · exact ⟨b i, by simp [branch], b j, by simp [branch], hab⟩

private theorem quotient_minor (u v : V) (hne : u ≠ v) (hnadj : ¬ graph.Adj u v) :
    HasCompleteMinor (identify graph u v) 10 := by
  let e := rotation u
  let d := e v
  have hd : missing d := missing_of_nonedge u v hne hnadj
  let lift (x : V) (hx : x ≠ d) : {p : V // p ≠ v} :=
    ⟨e.symm x, fun h => hx (e.symm_apply_eq.mp h)⟩
  let a (i : Fin 10) := lift (endpoints d i).1 (endpoints_avoid d hd i).1
  let b (i : Fin 10) := lift (endpoints d i).2 (endpoints_avoid d hd i).2
  have left (i : Fin 10) : (a i).val - u = (endpoints d i).1 := e.apply_symm_apply _
  have right (i : Fin 10) : (b i).val - u = (endpoints d i).2 := e.apply_symm_apply _
  have eq_iff (x y : {p : V // p ≠ v}) : x = y ↔ x.val - u = y.val - u :=
    ⟨fun h => congrArg (fun z : {p : V // p ≠ v} => z.val - u) h,
      fun h => Subtype.ext (e.injective h)⟩
  have adj_iff (x y : {p : V // p ≠ v}) :
      (identify graph u v).Adj x y ↔ quotientAdj d (x.val - u) (y.val - u) :=
    quotient_adj_iff u v x y
  apply minor_from_pairs a b
  · intro i
    simpa only [eq_iff, adj_iff, left, right] using endpoints_connected d hd i
  · intro i j hij
    simpa only [ne_eq, eq_iff, left, right] using endpoints_disjoint d hd i j hij
  · intro i j hij
    simpa only [adj_iff, left, right] using endpoints_touch d hd i j hij

private theorem hadwiger_lower (u v : V) (hne : u ≠ v) (hnadj : ¬ graph.Adj u v) :
    10 ≤ hadwigerNumber (identify graph u v) := by
  apply le_csSup
  · classical
    exact ⟨Fintype.card {p : V // p ≠ v}, fun _ h => minor_card_le h⟩
  · exact quotient_minor u v hne hnadj

end OMA.MO289501Proof

open OMA.MO289501Proof in
theorem OMA.solution : type_of% @OMA.S_mo_289501.main := by
  refine ⟨17, graph, by decide, ⟨0, 6, by decide, by decide⟩, vertex_critical, ?_⟩
  intro u v hne hnadj
  exact lt_of_le_of_lt hadwiger_upper (lt_of_lt_of_le (by decide : 9 < 10)
    (hadwiger_lower u v hne hnadj))

