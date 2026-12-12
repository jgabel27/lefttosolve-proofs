import FormalConjectures.ErdosProblems.«592»
import Mathlib.Data.Sigma.Order
import Mathlib.SetTheory.Cardinal.Ordinal
import Mathlib.Data.Set.Countable

/-!
# A Boolean rank criterion for the countable exponents in Erdős 592

The answer is the set of levels preserved by one fixed family of tests on
a Cantor cube. See hit, merge, Layers and spectrum. The generators test
only finitely many bits each. The rule for combining children is symmetric
under all permutations. There are no colourings or order types in the test.

Read a predicate on levels as a column of bits. Begin with paired columns,
one reference column and one column for each point of the cube. A generator
lights the reference bit at zero and lights the same bit at the points of
a specified cylinder. Empty columns are allowed. Combine countably many
rows column by column. A bit lights if some child has it, or if its level
is positive and at every strictly lower level infinitely many children
have that bit. Take the least family closed under this rule.

Keep precisely those levels at which every lit reference bit has a lit
counterpart somewhere in the cube. This is a structural characterization.
It does not give a decision procedure for ordinal notations.

The proof goes via ordinal sums, which are used only to justify the
order-independent Boolean rule. First prove that the ordered closure is
exactly the attainable order types of the hits in countable words. The
finite masks encode any countable triangle-free graph by earlier neighbours.
Finally threshold the order types at powers of omega. The threshold lemma
explains why all the ordering information within a list of children can
be discarded.
-/

open Ordinal Cardinal Set SimpleGraph
universe u
namespace OProfile

abbrev Key := ℕ × Finset ℕ
abbrev Space := Set Key

def hit (p : Key) (x : Space) : Prop :=
  p ∈ x ∧ ∀ q ∈ x, q.2 ⊆ Finset.range q.1 → q.1 < p.1 → q.1 ∈ p.2 → ∃ t ∈ q.2, t ∈ p.2

noncomputable def atom (p : Key) (x : Space) : Ordinal.{u} := by
  classical
  exact if hit p x then 1 else 0

instance seqWF (a : ℕ → Ordinal.{u}) :
    WellFoundedLT (Σₗ n, (a n).ToType) := by
  constructor
  apply WellFounded.intro
  rintro ⟨i, x⟩
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have wf : WellFounded (@LT.lt (a i).ToType _) := wellFounded_lt
    induction x using wf.induction with
    | h x hx =>
      constructor
      rintro ⟨j,y⟩ h
      rcases h with ⟨_, _, hji⟩ | ⟨_, _, hyx⟩
      · exact ih _ hji _
      · exact hx _ hyx

noncomputable def series (a : ℕ → Ordinal.{u}) : Ordinal.{u} :=
  typeLT (Σₗ n, (a n).ToType)

inductive Hull : Ordinal.{u} → (Space → Ordinal.{u}) → Prop
  | zero : Hull 0 (fun _ => 0)
  | unit (p : Key) : Hull 1 (atom p)
  | seriesOf (a : ℕ → Ordinal.{u}) (g : ℕ → Space → Ordinal.{u})
      (h : ∀ n, Hull (a n) (g n)) :
      Hull (series a) (fun x => series (fun n => g n x))

variable {V W : Type u} [LinearOrder V] [WellFoundedLT V] [LinearOrder W] [WellFoundedLT W]

lemma sameType (f : V → W) (m : StrictMono f) (s : Function.Surjective f) :
    typeLT V = typeLT W :=
  type_eq.mpr ⟨RelIso.ofSurjective (RelEmbedding.ofMonotone f (fun _ _ h => m h)) s⟩

lemma isoOfType (h : typeLT V = typeLT W) : Nonempty (V ≃o W) :=
  (type_eq.mp h).map OrderIso.ofRelIsoLT

lemma seriesOfBlocks (t : V → ℕ) (ht : Monotone t) :
    typeLT V = series (fun n => typeLT {v // t v = n}) := by
  let a := fun n => typeLT {v // t v = n}
  have hi (n : ℕ) : Nonempty ((a n).ToType ≃o {v // t v = n}) :=
    isoOfType (type_toType (a n))
  let e := fun n => (hi n).some
  let f : (Σₗ n, (a n).ToType) → V := fun z => (e z.1 z.2).val
  symm
  apply sameType f
  · rintro ⟨i,x⟩ ⟨j,y⟩ h
    rcases h with ⟨_,_,hij⟩ | ⟨_,_,hxy⟩
    · apply lt_of_not_ge
      intro h
      have hh : t (e _ _).val ≤ t (e _ _).val := ht h
      rw [(e _ _).property, (e _ _).property] at hh
      exact hij.not_ge hh
    · exact (e _).strictMono hxy
  · intro x
    refine ⟨toLex ⟨t x, (e (t x)).symm ⟨x,rfl⟩⟩, ?_⟩
    exact congrArg Subtype.val ((e (t x)).apply_symm_apply ⟨x,rfl⟩)

noncomputable def profile (p : V → Key) (x : Space) : Ordinal.{u} :=
  typeLT {v // hit (p v) x}

lemma profileIso (p : V → Key) (e : W ≃o V) : profile (p ∘ e) = profile p := by
  funext x
  let f : {w // hit (p (e w)) x} → {v // hit (p v) x} := fun w => ⟨e w.val,w.property⟩
  apply sameType f (fun a b h => e.strictMono h)
  rintro ⟨v,hv⟩
  obtain ⟨w,rfl⟩ := e.surjective v
  exact ⟨⟨w,hv⟩,rfl⟩

lemma profileBlocks (p : V → Key) (t : V → ℕ) (ht : Monotone t) :
    profile p = fun x => series (fun n =>
      profile (fun v : {v // t v = n} => p v.val) x) := by
  funext x
  let T := fun v : {v // hit (p v) x} => t v.val
  refine (seriesOfBlocks T (fun a b h => ht h)).trans ?_
  apply congrArg series
  funext n
  let f : {v // T v = n} → {v : {v // t v = n} // hit (p v.val) x} :=
    fun z => ⟨⟨z.val.val,z.property⟩,z.val.property⟩
  apply sameType f (fun _ _ h => h)
  rintro ⟨⟨v,hv⟩,hx⟩
  exact ⟨⟨⟨v,hx⟩,hv⟩,rfl⟩

/-- Split a countable well-order of size greater than one into smaller
intervals. Tag a point by the least code in its closed tail and separate
off the point carrying that code. This also works at a last point. -/
lemma smallBlocks (e : V → ℕ) (he : Function.Injective e) (big : 1 < typeLT V) :
    ∃ t : V → ℕ, Monotone t ∧ ∀ n, typeLT {v // t v = n} < typeLT V := by
  classical
  have ex (x : V) : ∃ n, ∃ y : V, x ≤ y ∧ e y = n := ⟨_,x,le_rfl,rfl⟩
  let k := fun x => Nat.find (ex x)
  have km : Monotone k := by
    intro x y hxy
    obtain ⟨z,hz,ez⟩ := Nat.find_spec (ex y)
    exact Nat.find_min' (ex x) ⟨z,hxy.trans hz,ez⟩
  have top (x y : V) (h : k x = k y) (heq : e x = k x) : y ≤ x := by
    obtain ⟨z,hz,ez⟩ := Nat.find_spec (ex y)
    rwa [show z = x from he (ez.trans (h.symm.trans heq.symm))] at hz
  let t := fun x => 2 * k x + if e x = k x then 1 else 0
  refine ⟨t, ?_, ?_⟩
  · intro x y h
    have kk := km h
    by_cases a : e x = k x ∧ k x = k y
    · exact le_of_eq (congrArg t (le_antisymm h (top x y a.2 a.1)))
    unfold t
    split_ifs <;> omega
  intro n
  by_cases hh : ∃ x, t x = n
  · obtain ⟨x,rfl⟩ := hh
    have ke (v : {v // t v = t x}) : k v.val = k x ∧ (e v.val = k v.val ↔ e x = k x) := by
      suffices ∀ y, t y = t x → k y = k x ∧ (e y = k y ↔ e x = k x) from this _ v.property
      intro y h
      dsimp only [t] at h
      split_ifs at h <;> omega
    by_cases h : e x = k x
    · have : Nonempty {v // t v = t x} := ⟨⟨x,rfl⟩⟩
      have f (v : {v // t v = t x}) : e v.val = k x := ((ke v).2.mpr h).trans (ke v).1
      have : Subsingleton {v // t v = t x} :=
        ⟨fun a b => Subtype.ext (he ((f a).trans (f b).symm))⟩
      exact (type_eq_one_of_unique _).trans_lt big
    · obtain ⟨y,_,ey⟩ := Nat.find_spec (ex x)
      have hy (v : {v // t v = t x}) : v.val < y := by
        obtain ⟨z,hz,ez⟩ := Nat.find_spec (ex v.val)
        have zy : z = y := he (ez.trans ((ke v).1.trans ey.symm))
        subst z
        exact lt_of_le_of_ne hz (fun h' => h ((ke v).2.mp ((congrArg e h').trans ez)))
      let f : {v // t v = t x} → {v // v < y} := fun v => ⟨v.val,hy v⟩
      have le : typeLT {v // t v = t x} ≤ typeLT {v // v < y} :=
        (RelEmbedding.ofMonotone (r := LT.lt) (s := LT.lt) f (fun _ _ h => h)).ordinal_type_le
      apply le.trans_lt
      exact (type_subrel LT.lt y).trans_lt (typein_lt_type LT.lt y)
  · have : IsEmpty {v // t v = n} := ⟨fun v => hh ⟨_,v.property⟩⟩
    exact (type_eq_zero_iff_isEmpty.mpr inferInstance).trans_lt (zero_lt_one.trans big)

lemma atOne (p : V → Key) (v : V) [Subsingleton V] : profile p = atom (p v) := by
  classical
  funext x
  unfold profile atom
  split_ifs with h
  · have : Nonempty {z // hit (p z) x} := ⟨⟨v,h⟩⟩
    exact type_eq_one_of_unique _
  · exact type_eq_zero_iff_isEmpty.mpr ⟨fun z => h (Subsingleton.elim z.val v ▸ z.property)⟩

lemma atZero (p : V → Key) [IsEmpty V] : profile p = fun _ => 0 :=
  funext fun _ => type_eq_zero_iff_isEmpty.mpr inferInstance

theorem inHull (o : Ordinal.{u}) :
    ∀ (U : Type u) [LinearOrder U] [WellFoundedLT U] [Countable U],
      typeLT U = o → ∀ p : U → Key, Hull o (profile p) := by
  induction o using WellFoundedLT.induction with
  | ind o ih =>
    intro U _ _ _ ho p
    subst o
    rcases lt_trichotomy (typeLT U) 1 with h|h|h
    · have hz : typeLT U = 0 := by simpa using h
      have : IsEmpty U := type_eq_zero_iff_isEmpty.mp hz
      rw [hz, atZero]
      exact .zero
    · obtain ⟨g⟩ := type_eq_one_iff_unique.mp h
      let : Unique U := g
      rw [h,atOne p default]
      exact .unit _
    · obtain ⟨e,he⟩ := Countable.exists_injective_nat U
      obtain ⟨t,ht,hs⟩ := smallBlocks e he h
      rw [profileBlocks p t ht, seriesOfBlocks t ht]
      exact .seriesOf _ _ (fun n => ih _ (hs n) _ rfl _)

lemma flatten (a : ℕ → Ordinal.{u}) (p : ∀ n, (a n).ToType → Key) :
    profile (V := (Σₗ n, (a n).ToType)) (fun z => p z.1 z.2) =
      fun x => series (fun n => profile (p n) x) := by
  let t : (Σₗ n, (a n).ToType) → ℕ := fun z => z.1
  have ht : Monotone t := by
    rintro ⟨i,x⟩ ⟨j,y⟩ h
    rcases h with ⟨_,_,hij⟩ | ⟨_,_,_⟩
    · exact hij.le
    · exact le_rfl
  rw [profileBlocks _ t ht]
  funext x
  apply congrArg series
  funext n
  symm
  let f : {v // hit (p n v) x} → {v : {v // t v = n} // hit (p v.val.1 v.val.2) x} :=
    fun z => ⟨⟨toLex ⟨n,z.val⟩,rfl⟩,z.property⟩
  apply sameType f
  · exact fun _ _ h => Sigma.Lex.right _ _ h
  · rintro ⟨⟨⟨i,z⟩,hz⟩,hp⟩
    change i = n at hz
    subst i
    exact ⟨⟨z,hp⟩,rfl⟩

theorem realize {o : Ordinal.{u}} {g : Space → Ordinal.{u}} (h : Hull o g) :
    ∃ p : o.ToType → Key, profile p = g := by
  induction h with
  | zero =>
    have : IsEmpty (Ordinal.ToType (0 : Ordinal.{u})) :=
      type_eq_zero_iff_isEmpty.mp (type_toType 0)
    exact ⟨isEmptyElim, atZero _⟩
  | unit k =>
    obtain ⟨g⟩ := type_eq_one_iff_unique.mp (type_toType (1 : Ordinal.{u}))
    let := g
    exact ⟨fun _ => k, atOne _ default⟩
  | seriesOf a g _ ih =>
    choose p hp using ih
    obtain ⟨e⟩ : Nonempty ((series a).ToType ≃o (Σₗ n, (a n).ToType)) :=
      isoOfType (type_toType (series a))
    let b := fun z : (Σₗ n, (a n).ToType) => p z.1 z.2
    refine ⟨b ∘ e, (profileIso b e).trans ((flatten a p).trans ?_)⟩
    simp_rw [hp]

section Codes
variable {U : Type u}

def arrow (q p : Key) : Prop :=
  q.2 ⊆ Finset.range q.1 ∧ q.1 < p.1 ∧ q.1 ∈ p.2 ∧ ¬ ∃ t ∈ q.2, t ∈ p.2

def conflicts (p : U → Key) : SimpleGraph U where
  Adj v w := arrow (p v) (p w) ∨ arrow (p w) (p v)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => lt_irrefl _ (Or.elim h (fun e => e.2.1) (fun e => e.2.1))⟩

lemma noChain {a b c : Key} (ab : arrow a b) (bc : arrow b c) (ac : arrow a c) : False :=
  bc.2.2.2 ⟨a.1,ab.2.2.1,ac.2.2.1⟩

lemma noCycle {a b c : Key} (ab : arrow a b) (bc : arrow b c) (ca : arrow c a) : False :=
  (ab.2.1.trans bc.2.1).not_gt ca.2.1

lemma noTriangle (p : U → Key) {s : Set U} (hs : (conflicts p).IsClique s) (hc : #s = 3) :
    False := by
  classical
  rw [show (3 : Cardinal.{u}) = ↑(3 : ℕ) by simp] at hc
  obtain ⟨t,_,ht⟩ := mk_eq_nat_iff_finset.mp hc
  obtain ⟨a,b,c,ab,ac,bc,_⟩ := Finset.card_eq_three.mp ht
  have H (x y : s) (h : x ≠ y) : arrow (p x) (p y) ∨ arrow (p y) (p x) :=
    hs x.property y.property (fun e => h (Subtype.ext e))
  rcases H a b ab with ab'|ba <;> rcases H a c ac with ac'|ca <;> rcases H b c bc with bc'|cb
  · exact noChain ab' bc' ac'
  · exact noChain ac' cb ab'
  · exact noCycle ab' bc' ca
  · exact noChain ca ab' cb
  · exact noChain ba ac' bc'
  · exact noCycle ba ac' cb
  · exact noChain bc' ca ba
  · exact noChain cb ba ca

lemma joint (p : U → Key) {s : Set U} (hs : (conflicts p)ᶜ.IsClique s) :
    ∀ v ∈ s, hit (p v) (p '' s) := by
  intro v hv
  refine ⟨⟨v,hv,rfl⟩, ?_⟩
  rintro _ ⟨w,hw,rfl⟩ valid lt mem
  have ne : w ≠ v := by rintro rfl; exact lt_irrefl _ lt
  by_contra bad
  exact ((compl_adj _ _ _).mp (hs hw hv ne)).2 (.inl ⟨valid,lt,mem,bad⟩)

lemma incompatible {x : Space} {a b : Key} (ha : hit a x) (hb : hit b x) (h : arrow a b) :
    False :=
  h.2.2.2 (hb.2 _ ha.1 h.1 h.2.1 h.2.2.1)

/-- Two adjacent vertices cannot have a common earlier neighbour. -/
lemma encode [Countable U] (G : SimpleGraph U) (free : ¬ ∃ s, G.IsClique s ∧ #s = 3) :
    ∃ p : U → Key, ∀ v w, G.Adj v w → (conflicts p).Adj v w := by
  classical
  obtain ⟨e,he⟩ := Countable.exists_injective_nat U
  let L := fun v => (Finset.range (e v)).filter (fun i => ∃ z, e z = i ∧ G.Adj z v)
  let p := fun v => (e v,L v)
  have dir (v w : U) (h : G.Adj v w) (l : e v < e w) : arrow (p v) (p w) := by
    refine ⟨Finset.filter_subset _ _,l,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr l,v,rfl,h⟩,?_⟩
    rintro ⟨t,ht,h't⟩
    obtain ⟨z,hz,hzv⟩ := (Finset.mem_filter.mp ht).2
    obtain ⟨u,hu,huw⟩ := (Finset.mem_filter.mp h't).2
    obtain rfl := he (hu.trans hz.symm)
    have tri : G.IsNClique 3 {u,v,w} := is3Clique_iff.mpr ⟨u,v,w,hzv,huw,h,rfl⟩
    refine free ⟨_,tri.1,?_⟩
    change #↥({u,v,w} : Finset U) = 3
    rw [mk_coe_finset,tri.2]
    simp
  refine ⟨p, fun v w h => ?_⟩
  rcases lt_or_gt_of_ne (he.ne h.ne) with l|l
  · exact .inl (dir v w h l)
  · exact .inr (dir w v h.symm l)

end Codes

lemma noBigger (s : Set V) : typeLT s ≤ typeLT V :=
  (RelEmbedding.ofMonotone (r := LT.lt) (s := LT.lt) (fun z : s => z.val)
    (fun _ _ h => h)).ordinal_type_le

lemma profileAtLeast (p : V → Key) (x : Space) (s : Set V) (hs : ∀ v ∈ s, hit (p v) x) :
    typeLT s ≤ profile p x :=
  (RelEmbedding.ofMonotone (r := LT.lt) (s := LT.lt)
    (fun z : s => (⟨z.val,hs _ z.property⟩ : {v // hit (p v) x}))
    (fun _ _ h => h)).ordinal_type_le

def peaks (o : Ordinal.{u}) : Prop :=
  ∀ g, Hull o g → ∃ x, g x = o

theorem criterion (o : Ordinal.{u}) (ho : o.card ≤ ℵ₀) :
    OrdinalCardinalRamsey o o 3 ↔ peaks o := by
  constructor
  · intro h g hg
    obtain ⟨p,rfl⟩ := realize hg
    rcases h (conflicts p)ᶜ (conflicts p) isCompl_compl.symm with ⟨s,hs,ht⟩|⟨s,hs,hc⟩
    · refine ⟨p '' s, le_antisymm ((noBigger _).trans_eq (type_toType o)) ?_⟩
      exact ht.symm.trans_le (profileAtLeast p (p '' s) s (joint p hs))
    · exact (noTriangle p hs hc).elim
  · intro h R B hcomp
    have : Countable o.ToType := mk_le_aleph0_iff.mp ((mk_toType o).trans_le ho)
    by_cases b : ∃ s, B.IsClique s ∧ #s = 3
    · exact .inr b
    obtain ⟨p,hp⟩ := encode B b
    obtain ⟨x,hx⟩ := h _ (inHull o _ (type_toType o) p)
    refine .inl ⟨{v | hit (p v) x}, ?_,hx⟩
    rw [hcomp.eq_compl]
    intro v hv w hw ne
    refine (compl_adj _ _ _).mpr ⟨ne, fun hadj => ?_⟩
    rcases hp _ _ hadj with vw|wv
    · exact incompatible hv hw vw
    · exact incompatible hw hv wv


/- Each level records only a truth value. The aggregation below is
invariant under every permutation of the children. -/
def merge (f : ℕ → Ordinal.{u} → Prop) (b : Ordinal.{u}) : Prop :=
  (∃ i, f i b) ∨ (b ≠ 0 ∧ ∀ d < b, ∀ n : ℕ, ∃ i ≥ n, f i d)

inductive Layers : (Ordinal.{u} → Prop) → (Space → Ordinal.{u} → Prop) → Prop
  | empty : Layers (fun _ => False) (fun _ _ => False)
  | basic (p : Key) : Layers (fun b => b = 0) (fun x b => hit p x ∧ b = 0)
  | combine (f : ℕ → Ordinal.{u} → Prop) (g : ℕ → Space → Ordinal.{u} → Prop)
      (h : ∀ i, Layers (f i) (g i)) : Layers (merge f) (fun x => merge (fun i => g i x))

def spectrum (b : Ordinal.{u}) : Prop :=
  ∀ f g, Layers f g → f b → ∃ x, g x b

abbrev Blocks (a : ℕ → Ordinal.{u}) := Σₗ i, (a i).ToType
abbrev Cut (a : ℕ → Ordinal.{u}) (n : ℕ) := {z : Blocks a // z.1 < n}

noncomputable def pref (a : ℕ → Ordinal.{u}) (n : ℕ) := typeLT (Cut a n)

lemma pref_zero (a : ℕ → Ordinal.{u}) : pref a 0 = 0 :=
  type_eq_zero_iff_isEmpty.mpr ⟨fun z => Nat.not_lt_zero _ z.property⟩

lemma pref_next (a : ℕ → Ordinal.{u}) (n : ℕ) : pref a (n+1) = pref a n + a n := by
  let f : Cut a n ⊕ (a n).ToType → Cut a (n+1) :=
    Sum.elim (fun z => ⟨z.val,Nat.lt_succ_of_lt z.property⟩)
      (fun y => ⟨toLex ⟨n,y⟩,Nat.lt_succ_self n⟩)
  have lt : ∀ u v, Sum.Lex LT.lt LT.lt u v → f u < f v := by
    intro u v h
    cases h with
    | inl h => exact h
    | inr h => exact Sigma.Lex.right _ _ h
    | sep x y => exact Sigma.Lex.left _ _ x.property
  have sur : Function.Surjective f := by
    rintro ⟨⟨i,x⟩,hi⟩
    change i < n + 1 at hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hl|rfl
    · exact ⟨.inl ⟨toLex ⟨i,x⟩,hl⟩,rfl⟩
    · exact ⟨.inr x,rfl⟩
  have h := type_eq.mpr ⟨RelIso.ofSurjective (RelEmbedding.ofMonotone f lt) sur⟩
  rw [type_sum_lex, type_toType] at h
  exact h.symm

lemma pref_mono (a : ℕ → Ordinal.{u}) : Monotone (pref a) :=
  monotone_nat_of_le_succ (fun n => by rw [pref_next]; exact le_self_add)

lemma pref_le (a : ℕ → Ordinal.{u}) (n : ℕ) : pref a n ≤ series a :=
  noBigger {z : Blocks a | z.1 < n}

lemma series_le (a : ℕ → Ordinal.{u}) (o : Ordinal.{u}) (h : ∀ n, pref a n ≤ o) :
    series a ≤ o := by
  by_contra! ho
  obtain ⟨z,hz⟩ := typein_surj (α := Blocks a) LT.lt ho
  let f : {v // v < z} → Cut a (z.1 + 1) := fun v => ⟨v.val, by
    rcases Sigma.Lex.lt_def.mp v.property with l|⟨l,_⟩
    · exact Nat.lt_succ_of_lt l
    · exact Nat.lt_succ_of_le l.le⟩
  let top : Cut a (z.1+1) := ⟨z,Nat.lt_succ_self _⟩
  have e : typein LT.lt z ≤ typein LT.lt top := by
    rw [← type_subrel, ← type_subrel]
    let g : {v // v < z} → {u // u < top} := fun v => ⟨f v,v.property⟩
    exact (RelEmbedding.ofMonotone (r := LT.lt) (s := LT.lt) g (fun _ _ h => h)).ordinal_type_le
  exact (typein_lt_type LT.lt top).not_ge ((h _).trans (hz.symm.trans_le e))

/-- If the witnesses at a lower level eventually stop, the tail has
sum at most that smaller power of omega. Conversely infinitely many
witnesses supply every finite multiple of that power as a lower bound. -/
lemma threshold (a : ℕ → Ordinal.{u}) (b : Ordinal.{u}) :
    ω ^ b ≤ series a ↔ merge (fun i d => ω ^ d ≤ a i) b := by
  have bounded (u : Ordinal.{u}) (h : ∀ i, a i < ω ^ u) (n : ℕ) : pref a n < ω ^ u := by
    induction n with
    | zero => rw [pref_zero]; exact opow_pos _ omega0_pos
    | succ n ih => rw [pref_next]; exact isPrincipal_add_omega0_opow u ih (h n)
  constructor
  · intro h
    by_contra bad
    unfold merge at bad
    push Not at bad
    obtain ⟨small,fail⟩ := bad
    by_cases hb : b = 0
    · subst b
      simp only [opow_zero] at h small
      have z : series a ≤ 0 := series_le a 0 (fun n => by
        have p := bounded 0 (by simpa using small) n
        simpa using p)
      exact not_lt_of_ge (h.trans z) zero_lt_one
    obtain ⟨d,hd,n,tail⟩ := fail hb
    have bound : series a ≤ pref a n + ω ^ d := by
      apply series_le
      intro i
      rcases le_total i n with il|il
      · exact (pref_mono a il).trans le_self_add
      suffices ∃ t < ω ^ d, pref a i = pref a n + t by
        obtain ⟨t,ht,et⟩ := this
        rw [et]
        exact add_le_add le_rfl ht.le
      induction i, il using Nat.le_induction with
      | base => exact ⟨0,opow_pos _ omega0_pos,by simp⟩
      | succ i hi ih =>
        obtain ⟨t,ht,et⟩ := ih
        exact ⟨t + a i,isPrincipal_add_omega0_opow d ht (tail i hi),
          by rw [pref_next,et,add_assoc]⟩
    exact (isPrincipal_add_omega0_opow b (bounded b small n)
      ((opow_lt_opow_iff_right one_lt_omega0).mpr hd)).not_ge (h.trans bound)
  · rintro (⟨i,h⟩|⟨hb,large⟩)
    · apply le_trans _ (pref_le a (i+1))
      rw [pref_next]
      exact h.trans le_add_self
    by_contra! h
    obtain ⟨d,hd,n,hn⟩ := (lt_omega0_opow hb).mp h
    suffices ∀ j : ℕ, ∃ i, ω ^ d * j ≤ pref a i by
      obtain ⟨i,hi⟩ := this n
      exact hn.not_ge (hi.trans (pref_le a i))
    intro j
    induction j with
    | zero => exact ⟨0,by simp⟩
    | succ j ih =>
      obtain ⟨i,hi⟩ := ih
      obtain ⟨k,hk,ak⟩ := large d hd i
      refine ⟨k+1,?_⟩
      rw [pref_next,Nat.cast_succ, mul_add, mul_one]
      exact add_le_add (hi.trans (pref_mono a hk)) ak

def marks (a : Ordinal.{u}) (b : Ordinal.{u}) : Prop := ω ^ b ≤ a

lemma marks_zero : marks (0 : Ordinal.{u}) = (fun _ => False) := by
  funext b
  exact propext (iff_false_intro (opow_pos b omega0_pos).not_ge)

lemma marks_one : marks (1 : Ordinal.{u}) = (fun b => b = 0) := by
  funext b
  change (ω ^ b ≤ 1) = _
  rw [← opow_zero ω, opow_le_opow_iff_right one_lt_omega0]
  simp

lemma marks_atom (p : Key) :
    (fun x => marks (atom.{u} p x)) = (fun x b => hit p x ∧ b = 0) := by
  funext x
  by_cases hx : hit p x <;> simp [atom,hx,marks_one,marks_zero]

lemma marks_series (a : ℕ → Ordinal.{u}) :
    marks (series a) = merge (fun i => marks (a i)) :=
  funext fun b => propext (threshold a b)

lemma layers_of_hull {o : Ordinal.{u}} {g : Space → Ordinal.{u}} (h : Hull o g) :
    Layers (marks o) (fun x => marks (g x)) := by
  induction h with
  | zero => simp only [marks_zero]; exact .empty
  | unit p => rw [marks_one,marks_atom]; exact .basic p
  | seriesOf a g _ ih =>
    simp only [marks_series]
    exact .combine _ (fun i x => marks (g i x)) ih

lemma hull_of_layers {f : Ordinal.{u} → Prop} {g : Space → Ordinal.{u} → Prop} (h : Layers f g) :
    ∃ o p, Hull o p ∧ f = marks o ∧ g = fun x => marks (p x) := by
  induction h with
  | empty => exact ⟨_,_,.zero,marks_zero.symm,by simp only [marks_zero]⟩
  | basic k => exact ⟨_,_,.unit k,marks_one.symm,(marks_atom k).symm⟩
  | combine f g _ ih =>
    choose a p ha hf hg using ih
    refine ⟨_,_,.seriesOf a p ha,?_,?_⟩
    · rw [marks_series,funext hf]
    · rw [funext hg]
      simp only [marks_series]

theorem spectrum_iff (b : Ordinal.{u}) (hc : (ω ^ b).card ≤ ℵ₀) : spectrum b ↔ peaks (ω ^ b) := by
  constructor
  · intro h g hg
    obtain ⟨x,hx⟩ := h _ _ (layers_of_hull hg) le_rfl
    obtain ⟨p,rfl⟩ := realize hg
    exact ⟨x,le_antisymm ((noBigger _).trans_eq (type_toType _)) hx⟩
  · intro h f g hl
    obtain ⟨o,p,hp,rfl,rfl⟩ := hull_of_layers hl
    obtain ⟨q,rfl⟩ := realize hp
    intro (hbig : ω ^ b ≤ o)
    have ho : typeLT (ω ^ b).ToType ≤ typeLT o.ToType := by simpa only [type_toType] using hbig
    obtain ⟨e⟩ := type_le_iff'.mp ho
    have : Countable (ω ^ b).ToType := mk_le_aleph0_iff.mp ((mk_toType _).trans_le hc)
    obtain ⟨x,hx⟩ := h _ (inHull _ _ (type_toType _) (q ∘ e))
    refine ⟨x,hx.symm.trans_le ?_⟩
    let i : {u // hit (q (e u)) x} → {v // hit (q v) x} := fun u => ⟨e u.val,u.property⟩
    exact (RelEmbedding.ofMonotone (r := LT.lt) (s := LT.lt) i
      (fun u v l => e.map_rel_iff.mpr l)).ordinal_type_le


theorem classification (β : Ordinal.{u}) (hβ : β.card ≤ ℵ₀) :
    OrdinalCardinalRamsey (ω ^ β) (ω ^ β) 3 ↔ spectrum β := by
  have hc : (ω ^ β).card ≤ ℵ₀ := by
    by_cases hb : β = 0
    · simp [hb]
    · rw [card_omega0_opow hb]
      exact max_le le_rfl hβ
  exact (criterion _ hc).trans (spectrum_iff β hc).symm

end OProfile

def OMA.answer (β : Ordinal.{u}) : Prop := OProfile.spectrum β

theorem OMA.solution : Erdos592.erdos_592.answer.{u} = OMA.answer.{u} → type_of% @Erdos592.erdos_592.{u} := by
  intro h
  rw [h]
  exact OProfile.classification
