import BlockCutSets

open scoped BigOperators

structure LocalBlockChain {n : ℕ} (d r : ℕ) (a b : Finset (Fin n)) (k : ℕ) where
  cuts : Fin (k+1) → Finset (Fin n)
  strict : StrictMono cuts
  first : cuts 0 = a
  last : cuts (Fin.last k) = b
  residue : ∀ i : Fin k, ((cuts i.succ).card - (cuts i.castSucc).card) % d = r

theorem LocalBlockChain.ext {d r n k : ℕ} {a b : Finset (Fin n)}
    {x y : LocalBlockChain d r a b k} (eq : x.cuts = y.cuts) : x = y := by
  cases x
  cases y
  cases eq
  rfl

def LocalBlockChain.cutSet {d r n k : ℕ} {a b : Finset (Fin n)}
    (chain : LocalBlockChain d r a b k) : Finset (Finset (Fin n)) :=
  Finset.univ.image chain.cuts

theorem LocalBlockChain.cutSet_card {d r n k : ℕ} {a b : Finset (Fin n)}
    (chain : LocalBlockChain d r a b k) : chain.cutSet.card = k+1 := by
  rw [LocalBlockChain.cutSet, Finset.card_image_of_injective _ chain.strict.injective,
    Finset.card_univ, Fintype.card_fin]

theorem LocalBlockChain.cutSet_mem {d r n k : ℕ} {a b : Finset (Fin n)}
    (chain : LocalBlockChain d r a b k) : chain.cutSet ∈ withinBlockCuts d r a b := by
  apply withinBlockCuts_mem.mpr
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro u hu
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
    constructor
    · simpa only [chain.first] using chain.strict.monotone (Fin.zero_le i)
    · simpa only [chain.last] using chain.strict.monotone (Fin.le_last i)
  · exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, chain.first⟩
  · exact Finset.mem_image.mpr ⟨Fin.last k, Finset.mem_univ _, chain.last⟩
  · intro u hu v hv
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
    exact (le_total i j).imp (fun h => chain.strict.monotone h) (fun h => chain.strict.monotone h)
  · rintro ⟨u, v⟩ gap
    have data := cutGapsOn_mem.mp gap
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp data.1
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp data.2.1
    have next := (cutGapsOn_image_strict chain.strict i j).mp gap
    let h : Fin k := ⟨i.val, by have := j.isLt; omega⟩
    have eqi : h.castSucc = i := Fin.ext rfl
    have eqj : h.succ = j := Fin.ext next.symm
    simpa only [eqi, eqj] using chain.residue h

theorem LocalBlockChain.cutSet_injective {d r n k : ℕ} {a b : Finset (Fin n)} :
    Function.Injective (LocalBlockChain.cutSet : LocalBlockChain d r a b k → _) := by
  intro x y eq
  let sizes := x.cutSet.image Finset.card
  have injective := orderedCut_card_injOn (withinBlockCuts_mem.mp x.cutSet_mem).2.2.2.1
  have card : sizes.card = k+1 :=
    (Finset.card_image_of_injOn injective).trans x.cutSet_card
  have identify (z : LocalBlockChain d r a b k) (same : z.cutSet = x.cutSet) :
      (sizes.orderEmbOfFin card : Fin (k+1) → ℕ) = fun i => (z.cuts i).card := by
    symm
    apply Finset.orderEmbOfFin_unique
    · intro i
      apply Finset.mem_image_of_mem
      rw [← same]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    · intro i j lt
      exact Finset.card_lt_card (z.strict lt)
  apply LocalBlockChain.ext
  funext i
  apply injective
  · exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  · rw [eq]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  · exact congrFun ((identify x rfl).symm.trans (identify y eq.symm)) i

noncomputable def localBlockChainOfCuts {d r n k : ℕ} {a b : Finset (Fin n)}
    {s : Finset (Finset (Fin n))} (valid : s ∈ withinBlockCuts d r a b)
    (card : s.card = k+1) : LocalBlockChain d r a b k := by
  have data := withinBlockCuts_mem.mp valid
  let enumeration := orderedCut_enumeration s data.2.2.2.1
  let f : Fin (k+1) → Finset (Fin n) := fun i =>
    (enumeration.lookup (Fin.cast card.symm i)).val
  have increasing : StrictMono f := by
    intro i j lt
    exact enumeration.strictlyIncreasing lt
  have member (i : Fin (k+1)) : f i ∈ s :=
    (enumeration.lookup (Fin.cast card.symm i)).property
  have onto (u : Finset (Fin n)) (hu : u ∈ s) : ∃ i, f i = u := by
    refine ⟨Fin.cast card (enumeration.lookup.symm ⟨u,hu⟩),?_⟩
    simp [f]
  refine ⟨f, increasing, ?_, ?_, ?_⟩
  · obtain ⟨i,eq⟩ := onto a data.2.1
    exact le_antisymm (eq ▸ increasing.monotone (Fin.zero_le i)) (data.1 _ (member 0)).1
  · obtain ⟨i,eq⟩ := onto b data.2.2.1
    exact le_antisymm (data.1 _ (member (Fin.last k))).2
      (eq ▸ increasing.monotone (Fin.le_last i))
  · intro i
    apply data.2.2.2.2 (f i.castSucc,f i.succ)
    exact cutGapsOn_mem.mpr ⟨member _,member _,(enumeration.gap_iff _ _).mpr rfl⟩

theorem localBlockChainOfCuts_cutSet {d r n k : ℕ} {a b : Finset (Fin n)}
    {s : Finset (Finset (Fin n))} (valid : s ∈ withinBlockCuts d r a b)
    (card : s.card = k+1) : (localBlockChainOfCuts valid card).cutSet = s := by
  let chain := localBlockChainOfCuts valid card
  apply Finset.eq_of_subset_of_card_le
  · intro u hu
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
    exact (OrderedCutEnumeration.lookup _ _).property
  · rw [chain.cutSet_card, card]
