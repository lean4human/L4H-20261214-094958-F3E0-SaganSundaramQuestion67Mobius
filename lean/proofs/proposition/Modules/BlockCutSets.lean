import BlockWeightCount
import GenuineZeta

def cutGapsOn {n : ℕ} (s : Finset (Finset (Fin n))) :
    Finset (Finset (Fin n) × Finset (Fin n)) := by
  classical
  exact (s.product s).filter fun (a,b) => a ⊂ b ∧ ¬ ∃ c ∈ s, a ⊂ c ∧ c ⊂ b

theorem cutGapsOn_mem {n : ℕ} {s : Finset (Finset (Fin n))} {a b : Finset (Fin n)} :
    (a,b) ∈ cutGapsOn s ↔ a ∈ s ∧ b ∈ s ∧ a ⊂ b ∧
      ¬ ∃ c ∈ s, a ⊂ c ∧ c ⊂ b := by
  classical
  unfold cutGapsOn
  constructor
  · intro h
    obtain ⟨both,ordered,noInterior⟩ := Finset.mem_filter.mp h
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp both
    exact ⟨ha,hb,ordered,noInterior⟩
  · rintro ⟨ha,hb,ordered,noInterior⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha,hb⟩,ordered,noInterior⟩

theorem cutGapsOn_endpoints {n : ℕ} (s : Finset (Finset (Fin n))) :
    cutGapsOn (saganSundaram67Endpoints s) = saganSundaram67Gaps s := by
  classical
  rfl

def cutChain {n : ℕ} (s : Finset (Finset (Fin n))) : Prop :=
  ∀ a ∈ s, ∀ b ∈ s, a ⊆ b ∨ b ⊆ a

def cutGapResidues {n : ℕ} (d r : ℕ) (s : Finset (Finset (Fin n))) : Prop :=
  ∀ p ∈ cutGapsOn s, (p.2.card-p.1.card) % d = r

noncomputable def withinBlockCuts {n : ℕ} (d r : ℕ) (a b : Finset (Fin n)) :
    Finset (Finset (Finset (Fin n))) := by
  classical
  exact b.powerset.powerset.filter fun s =>
    (∀ u ∈ s, a ⊆ u) ∧ a ∈ s ∧ b ∈ s ∧ cutChain s ∧ cutGapResidues d r s

theorem withinBlockCuts_mem {d r n : ℕ} {a b : Finset (Fin n)} {s : Finset (Finset (Fin n))} :
    s ∈ withinBlockCuts d r a b ↔
      (∀ u ∈ s, a ⊆ u ∧ u ⊆ b) ∧ a ∈ s ∧ b ∈ s ∧ cutChain s ∧ cutGapResidues d r s := by
  classical
  unfold withinBlockCuts
  rw [Finset.mem_filter,Finset.mem_powerset]
  constructor
  · rintro ⟨ub,lb,rest⟩
    exact ⟨fun x hx => ⟨lb x hx,Finset.mem_powerset.mp (ub hx)⟩,rest⟩
  · rintro ⟨bounds,rest⟩
    exact ⟨fun x hx => Finset.mem_powerset.mpr (bounds x hx).2,
      fun x hx => (bounds x hx).1,rest⟩

def restrictedBlockCut {n : ℕ} (a b u : Finset (Fin n)) : Finset ↥(b \ a) :=
  Finset.univ.filter fun x => x.val ∈ u

def liftBlockCut {n : ℕ} (a b : Finset (Fin n)) (u : Finset ↥(b \ a)) : Finset (Fin n) :=
  a ∪ u.map (Function.Embedding.subtype _)

theorem restrict_lift_block_cut {n : ℕ} (a b : Finset (Fin n)) (u : Finset ↥(b \ a)) :
    restrictedBlockCut a b (liftBlockCut a b u) = u := by
  classical
  ext x
  have away : x.val ∉ a := (Finset.mem_sdiff.mp x.prop).2
  simp only [restrictedBlockCut,liftBlockCut,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_union]
  constructor
  · rintro (blocked | mapped)
    · exact (away blocked).elim
    · obtain ⟨y,hy,eq⟩ := Finset.mem_map.mp mapped
      have same : y = x := Subtype.ext eq
      exact same ▸ hy
  · intro present
    exact Or.inr (Finset.mem_map.mpr ⟨x,present,rfl⟩)

theorem lift_restrict_block_cut {n : ℕ} {a b u : Finset (Fin n)}
    (lo : a ⊆ u) (hi : u ⊆ b) :
    liftBlockCut a b (restrictedBlockCut a b u) = u := by
  classical
  ext x
  constructor
  · intro hx
    rcases Finset.mem_union.mp hx with base | added
    · exact lo base
    · obtain ⟨y,hy,eq⟩ := Finset.mem_map.mp added
      show x ∈ u
      exact eq ▸ (Finset.mem_filter.mp hy).2
  · intro hx
    by_cases base : x ∈ a
    · exact Finset.mem_union_left _ base
    · let y : ↥(b \ a) := ⟨x,Finset.mem_sdiff.mpr ⟨hi hx,base⟩⟩
      have inside : y ∈ restrictedBlockCut a b u :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩
      exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨y,inside,rfl⟩)

theorem restrictBlockCut_mono {n : ℕ} (a b : Finset (Fin n)) :
    Monotone (restrictedBlockCut a b) :=
  fun _ _ h _ hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _,h (Finset.mem_filter.mp hx).2⟩

theorem liftBlockCut_mono {n : ℕ} (a b : Finset (Fin n)) : Monotone (liftBlockCut a b) := by
  intro u v h x hx
  rcases Finset.mem_union.mp hx with base | mapped
  · exact Finset.mem_union_left _ base
  · exact Finset.mem_union_right _ (Finset.map_subset_map.mpr h mapped)

theorem liftBlockCut_domain {n : ℕ} {a b : Finset (Fin n)} (inclusion : a ⊆ b)
    (u : Finset ↥(b \ a)) : a ⊆ liftBlockCut a b u ∧ liftBlockCut a b u ⊆ b := by
  refine ⟨Finset.subset_union_left,Finset.union_subset inclusion ?_⟩
  intro x hx
  obtain ⟨y,_,eq⟩ := Finset.mem_map.mp hx
  exact eq ▸ (Finset.mem_sdiff.mp y.prop).1

theorem liftBlockCut_card {n : ℕ} (a b : Finset (Fin n)) (u : Finset ↥(b \ a)) :
    (liftBlockCut a b u).card = a.card + u.card := by
  have disjoint : Disjoint a (u.map (Function.Embedding.subtype _)) := by
    rw [Finset.disjoint_left]
    intro x left right
    obtain ⟨y,_,eq⟩ := Finset.mem_map.mp right
    change y.val = x at eq
    exact (Finset.mem_sdiff.mp y.prop).2 (eq.symm ▸ left)
  unfold liftBlockCut
  rw [Finset.card_union_of_disjoint disjoint,Finset.card_map]

theorem liftBlockCut_strictMono {n : ℕ} (a b : Finset (Fin n)) : StrictMono (liftBlockCut a b) := by
  intro x y h
  apply lt_of_le_of_ne (liftBlockCut_mono a b h.le)
  intro same
  exact h.ne ((restrict_lift_block_cut a b x).symm.trans
    ((congrArg (restrictedBlockCut a b) same).trans (restrict_lift_block_cut a b y)))

theorem liftBlockCut_empty {n : ℕ} (a b : Finset (Fin n)) :
    liftBlockCut a b ∅ = a := by simp [liftBlockCut]

theorem liftBlockCut_univ {n : ℕ} {a b : Finset (Fin n)} (inclusion : a ⊆ b) :
    liftBlockCut a b Finset.univ = b := by
  ext x
  constructor
  · intro hx
    exact (liftBlockCut_domain inclusion Finset.univ).2 hx
  · intro inside
    by_cases earlier : x ∈ a
    · exact Finset.mem_union_left _ earlier
    · exact Finset.mem_union_right _ (Finset.mem_map.mpr
        ⟨⟨x,Finset.mem_sdiff.mpr ⟨inside,earlier⟩⟩,Finset.mem_univ _,rfl⟩)

theorem liftBlockCut_card_diff {n : ℕ} {a b : Finset (Fin n)}
    {x y : Finset ↥(b \ a)} (sub : x ⊆ y) :
    (liftBlockCut a b y).card - (liftBlockCut a b x).card = (y \ x).card := by
  rw [liftBlockCut_card,liftBlockCut_card,Nat.add_sub_add_left,Finset.card_sdiff_of_subset sub]

theorem restrictBlockCut_endpoints {n : ℕ} {a b : Finset (Fin n)} (inclusion : a ⊆ b) :
    restrictedBlockCut a b a = ∅ ∧ restrictedBlockCut a b b = Finset.univ := by
  constructor
  · simpa only [liftBlockCut_empty] using restrict_lift_block_cut a b ∅
  · simpa only [liftBlockCut_univ inclusion] using
      restrict_lift_block_cut a b Finset.univ

theorem cutGapsOn_image_strict {n k : ℕ} {f : Fin (k+1) → Finset (Fin n)}
    (mono : StrictMono f) (i j : Fin (k+1)) :
    (f i,f j) ∈ cutGapsOn (Finset.univ.image f) ↔ j.val = i.val+1 := by
  have memEnds (p : Fin (k+1)) : f p ∈ Finset.univ.image f :=
    Finset.mem_image_of_mem _ (Finset.mem_univ _)
  constructor
  · intro hp
    have ⟨_,_,bound,noMiddle⟩ := cutGapsOn_mem.mp hp
    have ih : i.val < j.val := mono.lt_iff_lt.mp bound
    by_contra! eq
    let v : Fin (k+1) := ⟨i.val+1, by have := j.isLt; omega⟩
    have lo : i < v := by change i.val < i.val+1; omega
    have hi : v < j := by change i.val+1 < j.val; omega
    exact noMiddle ⟨f v,memEnds v,mono lo,mono hi⟩
  · intro eq
    have bound : i < j := by change i.val < j.val; omega
    apply cutGapsOn_mem.mpr
    refine ⟨memEnds i,memEnds j,mono bound,?_⟩
    rintro ⟨s,hs,lo,hi⟩
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hs
    have l : i.val < v.val := mono.lt_iff_lt.mp lo
    have r : v.val < j.val := mono.lt_iff_lt.mp hi
    omega
