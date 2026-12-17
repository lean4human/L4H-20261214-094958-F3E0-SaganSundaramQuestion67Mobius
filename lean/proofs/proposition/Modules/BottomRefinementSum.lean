import BlockRefinementFamilies

open scoped BigOperators

noncomputable def bottomRefinementChoices {n : ℕ} (d r : ℕ) (upper : Finset (Finset (Fin n))) :
    Finset (Finset (Finset (Fin n))) := by
  classical
  exact Finset.univ.filter fun mid => upper ⊆ mid ∧ saganSundaram67Valid d r n mid

theorem bottomRefinementChoices_mem {d r n : ℕ} {upper mid : Finset (Finset (Fin n))} :
    mid ∈ bottomRefinementChoices d r upper ↔ upper ⊆ mid ∧ saganSundaram67Valid d r n mid := by
  classical
  simp [bottomRefinementChoices]

private def properBlockCuts {n : ℕ} (s : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  (s.erase ∅).erase Finset.univ

private theorem properBlockCuts_mem {n : ℕ} {s : Finset (Finset (Fin n))} {x : Finset (Fin n)} :
    x ∈ properBlockCuts s ↔ x ∈ s ∧ x ≠ ∅ ∧ x ≠ Finset.univ := by
  simp only [properBlockCuts, Finset.mem_erase]
  tauto

private theorem properBlockCuts_endpoints {n : ℕ} {s : Finset (Finset (Fin n))}
    (zero : ∅ ∈ s) (full : Finset.univ ∈ s) :
    saganSundaram67Endpoints (properBlockCuts s) = s := by
  ext x
  simp only [saganSundaram67Endpoints, Finset.mem_insert, properBlockCuts_mem]
  constructor
  · rintro (rfl | rfl | h)
    · exact zero
    · exact full
    · exact h.1
  · intro h
    by_cases isEmpty : x = ∅
    · exact Or.inl isEmpty
    by_cases isFull : x = Finset.univ
    · exact Or.inr (Or.inl isFull)
    exact Or.inr (Or.inr ⟨h,isEmpty,isFull⟩)

private theorem properBlockCuts_of_endpoints {d r n : ℕ} {s : Finset (Finset (Fin n))}
    (valid : saganSundaram67Valid d r n s) : properBlockCuts (saganSundaram67Endpoints s) = s := by
  ext x
  simp only [properBlockCuts_mem, saganSundaram67Endpoints, Finset.mem_insert]
  constructor
  · rintro ⟨rfl | rfl | h,neEmpty,neFull⟩
    · exact (neEmpty rfl).elim
    · exact (neFull rfl).elim
    · exact h
  · intro h
    exact ⟨Or.inr (Or.inr h), Finset.nonempty_iff_ne_empty.mp (valid.2.1 x h).1,
      (valid.2.1 x h).2⟩

noncomputable def bottomRefinementEquiv {d r n : ℕ} {upper : Finset (Finset (Fin n))}
    (valid : saganSundaram67Valid d r n upper) :
    ↥(bottomRefinementChoices d r upper) ≃ BlockRefinementFamily d r (saganSundaram67Endpoints upper) := by
  let ends := saganSundaram67Endpoints upper
  have zero : ∅ ∈ ends := by simp [ends,saganSundaram67Endpoints]
  have full : Finset.univ ∈ ends := by simp [ends,saganSundaram67Endpoints]
  have chain : cutChain ends := orderedCut_endpoints_comparable valid
  let extract (mid : ↥(bottomRefinementChoices d r upper)) : BlockRefinementFamily d r ends := by
    have h := bottomRefinementChoices_mem.mp mid.prop
    have sub : ends ⊆ saganSundaram67Endpoints mid.val := by
      simp only [ends,saganSundaram67Endpoints]
      exact Finset.insert_subset_insert ∅ (Finset.insert_subset_insert Finset.univ h.1)
    have residues : cutGapResidues d r (saganSundaram67Endpoints mid.val) := by
      intro p hp
      rw [cutGapsOn_endpoints] at hp
      exact h.2.2.2.2 _ hp
    exact fun p => ⟨cutsBetween (saganSundaram67Endpoints mid.val) p.val,
      cutsBetween_mem_withinBlockCuts sub (orderedCut_endpoints_comparable h.2) residues p.prop⟩
  let assemble (pieces : BlockRefinementFamily d r ends) : ↥(bottomRefinementChoices d r upper) := by
    let middle := assembleBlockRefinements pieces
    have inc : ends ⊆ middle := assembleBlockRefinements_upper pieces
    have endpoints : saganSundaram67Endpoints (properBlockCuts middle) = middle :=
      properBlockCuts_endpoints (inc zero) (inc full)
    have sub : upper ⊆ properBlockCuts middle := by
      intro x hx
      have hx' : x ∈ ends := by simp [ends,saganSundaram67Endpoints,hx]
      exact properBlockCuts_mem.mpr ⟨inc hx',Finset.nonempty_iff_ne_empty.mp (valid.2.1 x hx).1,
        (valid.2.1 x hx).2⟩
    have mc := assembleBlockRefinements_chain chain pieces
    have admissible : saganSundaram67Valid d r n (properBlockCuts middle) := by
      refine ⟨valid.1, ?_, ?_, ?_⟩
      · intro x hx
        have info := properBlockCuts_mem.mp hx
        exact ⟨Finset.nonempty_iff_ne_empty.mpr info.2.1,info.2.2⟩
      · intro x hx y hy
        exact mc x (properBlockCuts_mem.mp hx).1 y (properBlockCuts_mem.mp hy).1
      · rw [← cutGapsOn_endpoints,endpoints]
        exact assembleBlockRefinements_residues chain zero full pieces
    exact ⟨properBlockCuts middle,bottomRefinementChoices_mem.mpr ⟨sub,admissible⟩⟩
  refine ⟨extract,assemble,?_,?_⟩
  · intro mid
    apply Subtype.ext
    change properBlockCuts (assembleBlockRefinements (extract mid)) = mid.val
    have data := bottomRefinementChoices_mem.mp mid.prop
    have sub : ends ⊆ saganSundaram67Endpoints mid.val :=
      Finset.insert_subset_insert ∅ (Finset.insert_subset_insert Finset.univ data.1)
    have residues : cutGapResidues d r (saganSundaram67Endpoints mid.val) := by
      rw [cutGapResidues, cutGapsOn_endpoints]
      exact data.2.2.2.2
    rw [show assembleBlockRefinements (extract mid) = saganSundaram67Endpoints mid.val from
      assembleBlockRefinements_extract sub (orderedCut_endpoints_comparable data.2) residues zero full]
    exact properBlockCuts_of_endpoints (bottomRefinementChoices_mem.mp mid.prop).2
  · intro pieces
    funext p
    apply Subtype.ext
    change cutsBetween (saganSundaram67Endpoints (properBlockCuts (assembleBlockRefinements pieces)))
      p.val = (pieces p).val
    rw [properBlockCuts_endpoints (assembleBlockRefinements_upper pieces zero)
      (assembleBlockRefinements_upper pieces full)]
    exact assembleBlockRefinements_restrict chain pieces p

private theorem cutsBetween_card {n : ℕ} {upper mid : Finset (Finset (Fin n))}
    (sub : upper ⊆ mid)
    {p : Finset (Fin n) × Finset (Fin n)} (hp : p ∈ saganSundaram67Gaps upper) :
    (cutsBetween (saganSundaram67Endpoints mid) p).card - 2 =
      (mid.filter fun c => p.1 ⊂ c ∧ c ⊂ p.2).card := by
  rcases p with ⟨a,b⟩
  rw [← cutGapsOn_endpoints] at hp
  obtain ⟨aIn,bIn,ab,_⟩ := cutGapsOn_mem.mp hp
  have sub' : saganSundaram67Endpoints upper ⊆ saganSundaram67Endpoints mid := by
    exact Finset.insert_subset_insert ∅ (Finset.insert_subset_insert Finset.univ sub)
  let cut := mid.filter fun c => a ⊂ c ∧ c ⊂ b
  have aOut : a ∉ cut := by simp [cut]
  have bOut : b ∉ cut := by simp [cut]
  have aOut' : a ∉ insert b cut := by simp [ab.ne,aOut]
  have sets : cutsBetween (saganSundaram67Endpoints mid) (a,b) = insert a (insert b cut) := by
    ext x
    simp only [cutsBetween, Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨h,ax,xb⟩
      rcases lt_or_eq_of_le ax with lt | eq
      · rcases lt_or_eq_of_le xb with lt' | eq
        · have hne : x ≠ ∅ := fun eq => (lt.ne) (Finset.Subset.antisymm (eq ▸ ax) (eq.symm ▸ Finset.empty_subset a))
          have hfull : x ≠ Finset.univ := fun eq => lt'.ne
            (Finset.Subset.antisymm xb (eq.symm ▸ Finset.subset_univ b))
          have midIn : x ∈ mid := by simpa [saganSundaram67Endpoints,hne,hfull] using h
          exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨midIn,lt,lt'⟩))
        · exact Or.inr (Or.inl eq)
      · exact Or.inl eq.symm
    · rintro (rfl | rfl | h)
      · exact ⟨sub' aIn,le_rfl,ab.le⟩
      · exact ⟨sub' bIn,ab.le,le_rfl⟩
      · obtain ⟨xIn,lo,hi⟩ := Finset.mem_filter.mp h
        exact ⟨by simp [saganSundaram67Endpoints,xIn],lo.le,hi.le⟩
  rw [sets,Finset.card_insert_of_notMem aOut',Finset.card_insert_of_notMem bOut]
  simp [cut]

theorem bottomRefinement_sum {d r n : ℕ} {upper : Finset (Finset (Fin n))}
    (valid : saganSundaram67Valid d r n upper) (q : ℕ) :
    (∑ mid ∈ bottomRefinementChoices d r upper, genuineIntervalWeight q mid upper) =
      ∏ p ∈ saganSundaram67Gaps upper, saganSundaram67BlockSum d r q (p.2.card-p.1.card) := by
  classical
  let gaps := cutGapsOn (saganSundaram67Endpoints upper)
  let e := bottomRefinementEquiv valid
  let w (p : ↥gaps) (s : ↥(withinBlockCuts d r p.val.1 p.val.2)) := localCutWeight q s
  have each (mid : ↥(bottomRefinementChoices d r upper)) :
      genuineIntervalWeight q mid.val upper = ∏ p : ↥gaps, w p ((e mid) p) := by
    unfold genuineIntervalWeight
    rw [← cutGapsOn_endpoints]
    change (∏ p ∈ gaps, saganSundaram67Factor q
      (((mid.val.filter fun c => p.1 ⊂ c ∧ c ⊂ p.2).card) / q)) = _
    rw [← Finset.prod_attach]
    apply Finset.prod_congr rfl
    intro p _
    change _ = saganSundaram67Factor q
      (((cutsBetween (saganSundaram67Endpoints mid.val) p.val).card - 2) / q)
    rw [cutsBetween_card (bottomRefinementChoices_mem.mp mid.prop).1 (cutGapsOn_endpoints upper ▸ p.prop)]
  have weighted := Fintype.sum_equiv e _ (fun pieces => ∏ p : ↥gaps, w p (pieces p)) each
  rw [← Fintype.prod_sum] at weighted
  have pSum (p : ↥gaps) :
      (∑ s : ↥(withinBlockCuts d r p.val.1 p.val.2), w p s) =
        saganSundaram67BlockSum d r q (p.val.2.card-p.val.1.card) := by
    rcases p with ⟨⟨a,b⟩,hp⟩
    exact localCutWeight_sum (cutGapsOn_mem.mp hp).2.2.1 q
  rw [Finset.prod_congr rfl (fun p _ => pSum p)] at weighted
  change (∑ mid ∈ (bottomRefinementChoices d r upper).attach, genuineIntervalWeight q mid.val upper) =
    (∏ p ∈ gaps.attach, saganSundaram67BlockSum d r q (p.val.2.card-p.val.1.card)) at weighted
  rw [Finset.sum_attach _ (fun mid => genuineIntervalWeight q mid upper),
    Finset.prod_attach _ (fun p : Finset (Fin n) × Finset (Fin n) =>
      saganSundaram67BlockSum d r q (p.2.card-p.1.card))] at weighted
  simpa only [gaps,cutGapsOn_endpoints] using weighted
