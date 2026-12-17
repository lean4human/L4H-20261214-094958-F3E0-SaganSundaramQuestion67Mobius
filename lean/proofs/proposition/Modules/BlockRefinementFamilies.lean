import BlockGapGeometry

def cutsBetween {n : ℕ} (s : Finset (Finset (Fin n))) (p : Finset (Fin n) × Finset (Fin n)) :
    Finset (Finset (Fin n)) :=
  s.filter fun u => p.1 ⊆ u ∧ u ⊆ p.2

abbrev BlockRefinementFamily {n : ℕ} (d r : ℕ) (upper : Finset (Finset (Fin n))) :=
  (p : ↥(cutGapsOn upper)) → ↥(withinBlockCuts d r p.val.1 p.val.2)

theorem cutsBetween_mem_withinBlockCuts {d r n : ℕ} {upper middle : Finset (Finset (Fin n))}
    (sub : upper ⊆ middle) (chain : cutChain middle) (valid : cutGapResidues d r middle)
    {p : Finset (Fin n) × Finset (Fin n)} (hp : p ∈ cutGapsOn upper) :
    cutsBetween middle p ∈ withinBlockCuts d r p.1 p.2 := by
  rcases p with ⟨a,b⟩
  obtain ⟨ha,hb,ab,_⟩ := cutGapsOn_mem.mp hp
  apply withinBlockCuts_mem.mpr
  refine ⟨fun _ h => (Finset.mem_filter.mp h).2,
    Finset.mem_filter.mpr ⟨sub ha,le_rfl,ab.le⟩,
    Finset.mem_filter.mpr ⟨sub hb,ab.le,le_rfl⟩,
    fun _ hx _ hy => chain _ (Finset.mem_filter.mp hx).1 _ (Finset.mem_filter.mp hy).1,?_⟩
  rintro ⟨x,y⟩ h
  obtain ⟨hx,hy,xy,noInside⟩ := cutGapsOn_mem.mp h
  obtain ⟨mx,ax,_⟩ := Finset.mem_filter.mp hx
  obtain ⟨my,_,yb⟩ := Finset.mem_filter.mp hy
  apply valid (x,y)
  refine cutGapsOn_mem.mpr ⟨mx,my,xy,?_⟩
  rintro ⟨z,hz,lo,hi⟩
  exact noInside ⟨z,Finset.mem_filter.mpr ⟨hz,ax.trans lo.le,hi.le.trans yb⟩,lo,hi⟩

noncomputable def assembleBlockRefinements {d r n : ℕ} {upper : Finset (Finset (Fin n))}
    (pieces : BlockRefinementFamily d r upper) : Finset (Finset (Fin n)) :=
  upper ∪ Finset.univ.biUnion (fun p => (pieces p).val)

theorem assembleBlockRefinements_upper {d r n : ℕ} {upper : Finset (Finset (Fin n))}
    (pieces : BlockRefinementFamily d r upper) : upper ⊆ assembleBlockRefinements pieces :=
  Finset.subset_union_left

private theorem assembleBlockRefinements_piece {d r n : ℕ} {upper : Finset (Finset (Fin n))}
    (pieces : BlockRefinementFamily d r upper) (p : ↥(cutGapsOn upper)) :
    (pieces p).val ⊆ assembleBlockRefinements pieces := by
  intro u hu
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p,Finset.mem_univ _,hu⟩)

private theorem cut_compare_gap {n : ℕ} {upper : Finset (Finset (Fin n))}
    (chain : cutChain upper) {p : Finset (Fin n) × Finset (Fin n)}
    (hp : p ∈ cutGapsOn upper) {u : Finset (Fin n)} (hu : u ∈ upper) :
    u ⊆ p.1 ∨ p.2 ⊆ u := by
  rcases p with ⟨a,b⟩
  obtain ⟨ha,hb,_,none⟩ := cutGapsOn_mem.mp hp
  rcases chain u hu a ha with le | ge
  · exact Or.inl le
  rcases lt_or_eq_of_le ge with ax | eq
  · rcases chain b hb u hu with le | ge
    · exact Or.inr le
    rcases lt_or_eq_of_le ge with xb | eq
    · exact (none ⟨u,hu,ax,xb⟩).elim
    · exact Or.inr eq.ge
  · exact Or.inl eq.ge

theorem assembleBlockRefinements_chain {d r n : ℕ} {upper : Finset (Finset (Fin n))}
    (chain : cutChain upper) (pieces : BlockRefinementFamily d r upper) :
    cutChain (assembleBlockRefinements pieces) := by
  intro x hx y hy
  rcases Finset.mem_union.mp hx with hx | hx <;> rcases Finset.mem_union.mp hy with hy | hy
  · exact chain x hx y hy
  · obtain ⟨q,_,hy⟩ := Finset.mem_biUnion.mp hy
    have bounds := (withinBlockCuts_mem.mp (pieces q).prop).1 y hy
    exact (cut_compare_gap chain q.prop hx).imp (fun h => h.trans bounds.1)
      (fun h => bounds.2.trans h)
  · obtain ⟨p,_,hx⟩ := Finset.mem_biUnion.mp hx
    have bounds := (withinBlockCuts_mem.mp (pieces p).prop).1 x hx
    exact ((cut_compare_gap chain p.prop hy).imp (fun h => h.trans bounds.1)
      (fun h => bounds.2.trans h)).symm
  · obtain ⟨p,_,hx⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨q,_,hy⟩ := Finset.mem_biUnion.mp hy
    rcases blockGap_order chain p.prop q.prop with same | before | after
    · have eq : p = q := Subtype.ext same
      subst q
      exact (withinBlockCuts_mem.mp (pieces p).prop).2.2.2.1 x hx y hy
    · exact Or.inl (((withinBlockCuts_mem.mp (pieces p).prop).1 x hx).2.trans
        (before.trans ((withinBlockCuts_mem.mp (pieces q).prop).1 y hy).1))
    · exact Or.inr (((withinBlockCuts_mem.mp (pieces q).prop).1 y hy).2.trans
        (after.trans ((withinBlockCuts_mem.mp (pieces p).prop).1 x hx).1))

theorem assembleBlockRefinements_restrict {d r n : ℕ} {upper : Finset (Finset (Fin n))}
    (chain : cutChain upper) (pieces : BlockRefinementFamily d r upper)
    (p : ↥(cutGapsOn upper)) :
    cutsBetween (assembleBlockRefinements pieces) p.val = (pieces p).val := by
  have info := withinBlockCuts_mem.mp (pieces p).prop
  ext x
  constructor
  · intro hx
    obtain ⟨inAssembled,lo,hi⟩ := Finset.mem_filter.mp hx
    rcases Finset.mem_union.mp inAssembled with original | added
    · rcases cut_compare_gap chain p.prop original with le | ge
      · exact (Finset.Subset.antisymm le lo) ▸ info.2.1
      · exact (Finset.Subset.antisymm hi ge) ▸ info.2.2.1
    · obtain ⟨q,_,hx⟩ := Finset.mem_biUnion.mp added
      have bounds := (withinBlockCuts_mem.mp (pieces q).prop).1 x hx
      rcases blockGap_order chain p.prop q.prop with same | before | after
      · exact (Subtype.ext same : p = q).symm ▸ hx
      · exact (Finset.Subset.antisymm hi (before.trans bounds.1)) ▸ info.2.2.1
      · exact (Finset.Subset.antisymm (bounds.2.trans after) lo) ▸ info.2.1
  · intro hx
    exact Finset.mem_filter.mpr ⟨assembleBlockRefinements_piece pieces p hx,info.1 x hx⟩

theorem assembleBlockRefinements_residues {d r n : ℕ} {upper : Finset (Finset (Fin n))}
    (chain : cutChain upper) (zero : ∅ ∈ upper) (full : Finset.univ ∈ upper)
    (pieces : BlockRefinementFamily d r upper) :
    cutGapResidues d r (assembleBlockRefinements pieces) := by
  rintro ⟨x,y⟩ hp
  have details := cutGapsOn_mem.mp hp
  obtain ⟨p,hp',lo,hi⟩ :=
    blockGap_cover_interval (assembleBlockRefinements_chain chain pieces)
      (assembleBlockRefinements_upper pieces) zero full hp
  let idx : ↥(cutGapsOn upper) := ⟨p,hp'⟩
  have eq := assembleBlockRefinements_restrict chain pieces idx
  apply (withinBlockCuts_mem.mp (pieces idx).prop).2.2.2.2 (x,y)
  rw [← eq]
  refine cutGapsOn_mem.mpr ⟨Finset.mem_filter.mpr ⟨details.1,lo,details.2.2.1.le.trans hi⟩,
    Finset.mem_filter.mpr ⟨details.2.1,lo.trans details.2.2.1.le,hi⟩,details.2.2.1,?_⟩
  rintro ⟨z,hz,xz,zy⟩
  exact details.2.2.2 ⟨z,(Finset.mem_filter.mp hz).1,xz,zy⟩

theorem assembleBlockRefinements_extract {d r n : ℕ} {upper middle : Finset (Finset (Fin n))}
    (sub : upper ⊆ middle) (chain : cutChain middle) (valid : cutGapResidues d r middle)
    (zero : ∅ ∈ upper) (full : Finset.univ ∈ upper) :
    assembleBlockRefinements (d := d) (r := r)
      (fun p => ⟨cutsBetween middle p.val,cutsBetween_mem_withinBlockCuts sub chain valid p.prop⟩) =
      middle := by
  ext x
  constructor
  · intro hx
    rcases Finset.mem_union.mp hx with h | h
    · exact sub h
    · obtain ⟨p,_,h⟩ := Finset.mem_biUnion.mp h
      exact (Finset.mem_filter.mp h).1
  · intro hx
    by_cases h : x ∈ upper
    · exact Finset.mem_union_left _ h
    obtain ⟨p,hp,lo,hi⟩ := blockGap_cover_cut (fun _ ha _ hb => chain _ (sub ha) _ (sub hb))
      zero full (fun _ ha => chain _ (sub ha) x hx) h
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨⟨p,hp⟩,Finset.mem_univ _,Finset.mem_filter.mpr ⟨hx,lo.le,hi.le⟩⟩)
