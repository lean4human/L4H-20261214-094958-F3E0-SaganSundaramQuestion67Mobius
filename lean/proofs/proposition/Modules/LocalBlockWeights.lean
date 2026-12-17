import LocalBlockChains

open scoped BigOperators

private theorem blockCard {n : ℕ} {a b : Finset (Fin n)} (sub : a ⊆ b) :
    Fintype.card ↥(b \ a) = b.card-a.card := by
  rw [Fintype.card_coe, Finset.card_sdiff_of_subset sub]

private theorem localChainSizes {d r n k : ℕ} {a b : Finset (Fin n)}
    (c : LocalBlockChain d r a b k) (sub : a ⊆ b) :
    ∃ chain : OrderedFiberChain ↥(b \ a)
        (fun i => (c.cuts i.succ).card - (c.cuts i.castSucc).card),
      ∀ j, liftBlockCut a b (chain.cuts j) = c.cuts j := by
  have bounds (j : Fin (k+1)) :
      a ⊆ c.cuts j ∧ c.cuts j ⊆ b :=
    (withinBlockCuts_mem.mp c.cutSet_mem).1 _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  let f := fun j => restrictedBlockCut a b (c.cuts j)
  have restore (j) : liftBlockCut a b (f j) = c.cuts j :=
    lift_restrict_block_cut (bounds j).1 (bounds j).2
  have mono : Monotone f :=
    (restrictBlockCut_mono a b).comp c.strict.monotone
  have first : f 0 = ∅ := by
    dsimp [f]
    rw [c.first]
    exact (restrictBlockCut_endpoints sub).1
  have last : f (Fin.last k) = Finset.univ := by
    dsimp [f]
    rw [c.last]
    exact (restrictBlockCut_endpoints sub).2
  refine ⟨⟨f, mono, first, last, ?_⟩, restore⟩
  intro i
  rw [← liftBlockCut_card_diff (mono (Fin.castSucc_le_succ (i := i))), restore, restore]

private theorem card_colorFiber_sum {α : Type*} [Fintype α] {k : ℕ} (f : α → Fin k) :
    (∑ i, (colorFiber f i).card) = Fintype.card α := by
  classical
  rw [← Finset.card_univ]
  exact (Finset.card_eq_sum_card_fiberwise (f := f)
    (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)).symm

private noncomputable def localChainOfColors {d r n : ℕ} {a b : Finset (Fin n)} (sub : a ⊆ b)
    (colors : ColoredOrderedBlocks ↥(b \ a) d r) : LocalBlockChain d r a b colors.1.val := by
  let chain := fiberColoringsEquivChain _ colors.2.2
  have valid := (Finset.mem_filter.mp colors.2.1.prop).2.1
  let f := fun j => liftBlockCut a b (chain.cuts j)
  have strict : StrictMono chain.cuts := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    have lower := chain.monotoneCuts (Fin.castSucc_le_succ (i := i))
    have pos := (valid i).1
    apply lt_of_le_of_ne lower
    intro eq
    have zero := chain.gapSize i
    rw [eq, Finset.sdiff_self, Finset.card_empty] at zero
    omega
  refine ⟨f, (liftBlockCut_strictMono a b).comp strict, ?_, ?_, ?_⟩
  · simp [f, chain.first, liftBlockCut_empty]
  · simp only [f, chain.last, liftBlockCut_univ sub]
  · intro i
    change ((liftBlockCut a b (chain.cuts i.succ)).card -
      (liftBlockCut a b (chain.cuts i.castSucc)).card) % d = r
    rw [liftBlockCut_card_diff (chain.monotoneCuts (Fin.castSucc_le_succ (i := i))), chain.gapSize]
    exact (valid i).2

private theorem localChainOfColors_cuts {d r n : ℕ} {a b : Finset (Fin n)} (sub : a ⊆ b)
    (colors : ColoredOrderedBlocks ↥(b \ a) d r) :
    (localChainOfColors sub colors).cuts =
      fun j => liftBlockCut a b (colorCumulative colors.2.2.val j) := rfl

private theorem localChainOfColors_onto {d r n k : ℕ} {a b : Finset (Fin n)} (order : a ⊂ b)
    (c : LocalBlockChain d r a b k) :
    ∃ colors : ColoredOrderedBlocks ↥(b \ a) d r,
      colors.1.val = k ∧ (localChainOfColors order.le colors).cutSet = c.cutSet := by
  classical
  let size := fun i : Fin k => (c.cuts i.succ).card - (c.cuts i.castSucc).card
  obtain ⟨chain, restore⟩ := localChainSizes c order.le
  let colors := (fiberColoringsEquivChain size).symm chain
  have sizePos (i : Fin k) : 0 < size i :=
    Nat.sub_pos_of_lt (Finset.card_lt_card (c.strict Fin.castSucc_lt_succ))
  have sizeTotal : (∑ i, size i) = Fintype.card ↥(b \ a) := by
    simp_rw [← colors.prop]
    exact card_colorFiber_sum colors.val
  have kLe : k ≤ Fintype.card ↥(b \ a) := by
    calc
      k = ∑ _ : Fin k, 1 := by simp
      _ ≤ ∑ i, size i := Finset.sum_le_sum (fun i _ => sizePos i)
      _ = _ := sizeTotal
  have kPos : 1 ≤ k := by
    cases k with
    | zero =>
      have eq : (Fin.last 0 : Fin 1) = 0 := Fin.ext rfl
      exact (order.ne (c.first.symm.trans (eq ▸ c.last))).elim
    | succ k => omega
  let idx : ↥(Finset.Icc 1 (Fintype.card ↥(b \ a))) := ⟨k, Finset.mem_Icc.mpr ⟨kPos,kLe⟩⟩
  let profile : Fin k → Fin (Fintype.card ↥(b \ a)+1) := fun i =>
    ⟨size i, Nat.lt_succ_of_le (sizeTotal ▸ Finset.single_le_sum
      (f := size) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))⟩
  have admitted : profile ∈ admissibleBlockProfiles d r (Fintype.card ↥(b \ a)) idx.val :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨fun i => ⟨sizePos i, c.residue i⟩, sizeTotal⟩⟩
  let data : ColoredOrderedBlocks ↥(b \ a) d r := ⟨idx, ⟨profile, admitted⟩, colors⟩
  refine ⟨data, rfl, congrArg LocalBlockChain.cutSet (LocalBlockChain.ext ?_)⟩
  rw [localChainOfColors_cuts]
  funext j
  have eq := congrArg (fun c : OrderedFiberChain ↥(b \ a) size => c.cuts j)
    ((fiberColoringsEquivChain size).apply_symm_apply chain)
  change colorCumulative colors.val j = chain.cuts j at eq
  exact (congrArg (liftBlockCut a b) eq).trans (restore j)

noncomputable def localColorsToCuts {d r n : ℕ} {a b : Finset (Fin n)} (order : a ⊂ b)
    (colors : ColoredOrderedBlocks ↥(b \ a) d r) : ↥(withinBlockCuts d r a b) :=
  ⟨(localChainOfColors order.le colors).cutSet, (localChainOfColors order.le colors).cutSet_mem⟩

theorem localColorsToCuts_card {d r n : ℕ} {a b : Finset (Fin n)} (order : a ⊂ b)
    (colors : ColoredOrderedBlocks ↥(b \ a) d r) :
    (localColorsToCuts order colors).val.card = colors.1.val+1 :=
  (localChainOfColors order.le colors).cutSet_card

theorem localColorsToCuts_bijective {d r n : ℕ} {a b : Finset (Fin n)} (order : a ⊂ b) :
    Function.Bijective (localColorsToCuts (d := d) (r := r) order) := by
  constructor
  · rintro ⟨k, p, f⟩ ⟨j, q, g⟩ equal
    have cards := congrArg (fun s : ↥(withinBlockCuts d r a b) => s.val.card) equal
    rw [localColorsToCuts_card, localColorsToCuts_card] at cards
    have sameIndex : k = j := Subtype.ext (Nat.succ.inj cards)
    subst j
    have cutsEq := LocalBlockChain.cutSet_injective (congrArg Subtype.val equal)
    have cumulEq : colorCumulative f.val = colorCumulative g.val := by
      funext i
      have eq := congrFun (congrArg LocalBlockChain.cuts cutsEq) i
      rw [localChainOfColors_cuts, localChainOfColors_cuts] at eq
      exact (restrict_lift_block_cut a b _).symm.trans
        ((congrArg (restrictedBlockCut a b) eq).trans (restrict_lift_block_cut a b _))
    have fibersEq (i : Fin k.val) : colorFiber f.val i = colorFiber g.val i := by
      rw [← colorCumulative_fiber, ← colorCumulative_fiber, cumulEq]
    have fEq : f.val = g.val := by
      funext x
      have present : x ∈ colorFiber f.val (f.val x) := by simp [colorFiber]
      rw [fibersEq] at present
      exact ((Finset.mem_filter.mp present).2).symm
    have sameProfile : p = q := by
      apply Subtype.ext
      funext i
      apply Fin.ext
      exact (f.prop i).symm.trans ((congrArg Finset.card (fibersEq i)).trans (g.prop i))
    subst q
    have sameColor : f = g := Subtype.ext fEq
    subst g
    rfl
  · intro s
    have data := withinBlockCuts_mem.mp s.prop
    have card : 2 ≤ s.val.card := by
      have both : {a,b} ⊆ s.val := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact data.2.1
        · exact data.2.2.1
      have bound := Finset.card_le_card both
      simpa [order.ne] using bound
    let c := localBlockChainOfCuts s.prop (k := s.val.card-1) (by omega)
    obtain ⟨colors, _, same⟩ := localChainOfColors_onto order c
    exact ⟨colors, Subtype.ext (same.trans (localBlockChainOfCuts_cutSet s.prop _))⟩

noncomputable def localCutWeight {d r n : ℕ} {a b : Finset (Fin n)} (q : ℕ)
    (s : ↥(withinBlockCuts d r a b)) : ℤ :=
  saganSundaram67Factor q ((s.val.card-2)/q)

theorem localCutWeight_sum {d r n : ℕ} {a b : Finset (Fin n)} (order : a ⊂ b) (q : ℕ) :
    (∑ s : ↥(withinBlockCuts d r a b), localCutWeight q s) =
      saganSundaram67BlockSum d r q (b.card-a.card) := by
  classical
  let eq := Equiv.ofBijective _ (localColorsToCuts_bijective (d := d) (r := r) order)
  have preserve (colors : ColoredOrderedBlocks ↥(b \ a) d r) :
      coloredBlockWeight q colors = localCutWeight q (eq colors) := by
    change saganSundaram67Factor q ((colors.1.val-1)/q) =
      saganSundaram67Factor q (((localColorsToCuts order colors).val.card-2)/q)
    rw [localColorsToCuts_card]
    congr 2
  rw [← blockCard order.le, ← coloredOrderedBlocks_sum (α := ↥(b \ a))]
  exact (Fintype.sum_equiv eq _ _ preserve).symm
