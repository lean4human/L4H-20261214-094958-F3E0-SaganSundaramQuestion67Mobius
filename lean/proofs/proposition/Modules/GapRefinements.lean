import SingleGapSum

noncomputable def localRankRefinements (q a b : ℕ) : Finset (Finset ℕ) := by
  classical
  exact (Finset.Icc a b).powerset.filter fun s => a ∈ s ∧ b ∈ s ∧ orderedRankGapsAdmissible q s

theorem localRankRefinements_mem {q a b : ℕ} {s : Finset ℕ} :
    s ∈ localRankRefinements q a b ↔
      (∀ x ∈ s, a ≤ x ∧ x ≤ b) ∧ a ∈ s ∧ b ∈ s ∧ orderedRankGapsAdmissible q s := by
  classical
  unfold localRankRefinements
  rw [Finset.mem_filter, Finset.mem_powerset]
  constructor
  · rintro ⟨bound,rest⟩
    exact ⟨fun x hx => Finset.mem_Icc.mp (bound hx),rest⟩
  · rintro ⟨bound,rest⟩
    exact ⟨fun x hx => Finset.mem_Icc.mpr (bound x hx),rest⟩

noncomputable def rankIntermediateChoices (q total : ℕ) (upper : Finset ℕ) :
    Finset (Finset ℕ) := by
  classical
  exact (Finset.range (total+1)).powerset.filter fun s => upper ⊆ s ∧ orderedRankGapsAdmissible q s

theorem rankIntermediateChoices_mem {q total : ℕ} {upper s : Finset ℕ} :
    s ∈ rankIntermediateChoices q total upper ↔
      (∀ x ∈ s, x ≤ total) ∧ upper ⊆ s ∧ orderedRankGapsAdmissible q s := by
  classical
  unfold rankIntermediateChoices
  rw [Finset.mem_filter,Finset.mem_powerset]
  constructor
  · rintro ⟨bounded, rest⟩
    exact ⟨fun x hx => Nat.le_of_lt_succ (Finset.mem_range.mp (bounded hx)),rest⟩
  · rintro ⟨bounded, rest⟩
    exact ⟨fun x hx => Finset.mem_range.mpr (Nat.lt_succ_of_le (bounded x hx)),rest⟩

def restrictRankInterval (s : Finset ℕ) (p : ℕ × ℕ) : Finset ℕ :=
  s.filter fun z => p.1 ≤ z ∧ z ≤ p.2

private theorem insert_interval_endpoints {s : Finset ℕ} {a b : ℕ}
    (sBounds : ∀ z ∈ s, a ≤ z ∧ z ≤ b) (aIn : a ∈ s) (bIn : b ∈ s) :
    insert a (insert b (s.filter fun z => a < z ∧ z < b)) = s := by
  ext z
  constructor
  · intro hz
    rcases Finset.mem_insert.mp hz with rfl | rest
    · exact aIn
    rcases Finset.mem_insert.mp rest with rfl | inside
    · exact bIn
    · exact (Finset.mem_filter.mp inside).1
  · intro hz
    obtain ⟨lo,hi⟩ := sBounds z hz
    rcases lt_or_eq_of_le lo with above | eq
    · rcases lt_or_eq_of_le hi with below | eq
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hz,above,below⟩))
      · exact Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl eq))
    · exact Finset.mem_insert.mpr (Or.inl eq.symm)

private theorem localRestrictedRank_valid {q : ℕ} {mid : Finset ℕ}
    (valid : orderedRankGapsAdmissible q mid) {a b : ℕ}
    (aIn : a ∈ mid) (bIn : b ∈ mid) (le : a ≤ b) :
    restrictRankInterval mid (a,b) ∈ localRankRefinements q a b := by
  apply localRankRefinements_mem.mpr
  refine ⟨fun z hz => (Finset.mem_filter.mp hz).2,
    Finset.mem_filter.mpr ⟨aIn,le_rfl,le⟩,Finset.mem_filter.mpr ⟨bIn,le,le_rfl⟩,?_⟩
  rintro ⟨x,y⟩ hp
  obtain ⟨hx,hy,ordered,noInside⟩ := orderedRankGaps_mem_iff.mp hp
  obtain ⟨inX,xLo,_⟩ := Finset.mem_filter.mp hx
  obtain ⟨inY,_,yHi⟩ := Finset.mem_filter.mp hy
  apply valid (x,y)
  refine orderedRankGaps_mem_iff.mpr ⟨inX,inY,ordered,?_⟩
  rintro ⟨z,hz,lo,hi⟩
  exact noInside ⟨z,Finset.mem_filter.mpr ⟨hz,xLo.trans lo.le,hi.le.trans yHi⟩,lo,hi⟩

noncomputable def rankIntermediateChoicesEquiv (q total : ℕ) (upper : Finset ℕ)
    (zero : 0 ∈ upper) (top : total ∈ upper) (boundedUpper : ∀ x ∈ upper, x ≤ total) :
    ↥(rankIntermediateChoices q total upper) ≃
      ((p : ↥(orderedRankGaps upper)) → ↥(localRankRefinements q p.val.1 p.val.2)) := by
  classical
  let extract (mid : ↥(rankIntermediateChoices q total upper)) (p : ↥(orderedRankGaps upper)) :
      ↥(localRankRefinements q p.val.1 p.val.2) := by
    have ⟨_, upperSub, valid⟩ := rankIntermediateChoices_mem.mp mid.prop
    rcases p with ⟨⟨a,b⟩,hp⟩
    have ⟨left,right,lo,_⟩ := orderedRankGaps_mem_iff.mp hp
    exact ⟨restrictRankInterval mid.val (a,b),
      localRestrictedRank_valid valid (upperSub left) (upperSub right) lo.le⟩
  let interiorChoices (pieces : (p : ↥(orderedRankGaps upper)) →
      ↥(localRankRefinements q p.val.1 p.val.2)) (p : ℕ × ℕ) : Finset ℕ :=
    if hp : p ∈ orderedRankGaps upper then (pieces ⟨p,hp⟩).val.filter (fun z => p.1 < z ∧ z < p.2)
    else ∅
  have insideAll (pieces : (p : ↥(orderedRankGaps upper)) →
      ↥(localRankRefinements q p.val.1 p.val.2)) :
      ∀ p ∈ orderedRankGaps upper, ∀ z ∈ interiorChoices pieces p, p.1 < z ∧ z < p.2 := by
    intro p hp z hz
    dsimp [interiorChoices] at hz
    rw [dite_eq_left hp] at hz
    exact (Finset.mem_filter.mp hz).2
  let assemble (pieces : (p : ↥(orderedRankGaps upper)) →
      ↥(localRankRefinements q p.val.1 p.val.2)) : ↥(rankIntermediateChoices q total upper) := by
    let choice := interiorChoices pieces
    let result := upper ∪ (orderedRankGaps upper).biUnion choice
    have globally : orderedRankGapsAdmissible q result := by
      apply (orderedRankGaps_assemble_valid_iff zero top boundedUpper choice (insideAll pieces)).mpr
      intro p hp
      have localProps := localRankRefinements_mem.mp (pieces ⟨p,hp⟩).prop
      have all : insert p.1 (insert p.2 (choice p)) = (pieces ⟨p,hp⟩).val := by
        dsimp [choice,interiorChoices]
        rw [dite_eq_left hp]
        exact insert_interval_endpoints localProps.1 localProps.2.1 localProps.2.2.1
      rw [all]
      exact localProps.2.2.2
    have bounded : ∀ z ∈ result, z ≤ total := by
      intro z hz
      rcases Finset.mem_union.mp hz with h | h
      · exact boundedUpper z h
      · obtain ⟨⟨a,b⟩, hp, hMem⟩ := Finset.mem_biUnion.mp h
        exact (insideAll pieces (a,b) hp z hMem).2.le.trans
          (boundedUpper b (orderedRankGaps_mem_iff.mp hp).2.1)
    exact ⟨result,rankIntermediateChoices_mem.mpr ⟨bounded,Finset.subset_union_left,globally⟩⟩
  refine ⟨extract,assemble,?_ , ?_⟩
  · intro mid
    have ⟨bounded,upperSub,_⟩ := rankIntermediateChoices_mem.mp mid.prop
    apply Subtype.ext
    change upper ∪ (orderedRankGaps upper).biUnion (interiorChoices (extract mid)) = mid.val
    rw [← orderedRankGaps_reassemble upperSub zero top bounded]
    congr 1
    ext z
    constructor <;> intro hz <;> rcases Finset.mem_biUnion.mp hz with ⟨p,hp,has⟩
    · have eq : z ∈ interiorChoices (extract mid) p ↔ z ∈ mid.val ∧ p.1 < z ∧ z < p.2 := by
        unfold interiorChoices
        rw [dite_eq_left hp]
        change z ∈ (restrictRankInterval mid.val p).filter _ ↔ _
        simp only [restrictRankInterval,Finset.mem_filter]
        constructor
        · rintro ⟨⟨inMid, _⟩, lo, hi⟩
          exact ⟨inMid, lo, hi⟩
        · rintro ⟨inMid, lo, hi⟩
          exact ⟨⟨inMid,lo.le,hi.le⟩,lo,hi⟩
      exact Finset.mem_biUnion.mpr ⟨p,hp,Finset.mem_filter.mpr (eq.mp has)⟩
    · unfold interiorChoices
      apply Finset.mem_biUnion.mpr
      refine ⟨p,hp,?_⟩
      rw [dite_eq_left hp]
      obtain ⟨inMid,lo,hi⟩ := Finset.mem_filter.mp has
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨inMid,lo.le,hi.le⟩,lo,hi⟩
  · intro pieces
    funext p
    apply Subtype.ext
    change restrictRankInterval (assemble pieces).val p.val = (pieces p).val
    have ⟨left,right,lo,_⟩ := orderedRankGaps_mem_iff.mp p.prop
    have props := localRankRefinements_mem.mp (pieces p).prop
    have leftIn : p.val.1 ∈ (assemble pieces).val := Finset.mem_union_left _ left
    have rightIn : p.val.2 ∈ (assemble pieces).val := Finset.mem_union_left _ right
    have leftInRestricted : p.val.1 ∈ restrictRankInterval (assemble pieces).val p.val :=
      Finset.mem_filter.mpr ⟨leftIn,le_rfl,lo.le⟩
    have rightInRestricted : p.val.2 ∈ restrictRankInterval (assemble pieces).val p.val :=
      Finset.mem_filter.mpr ⟨rightIn,lo.le,le_rfl⟩
    have localInside := orderedRankGaps_local_union_restrict (interiorChoices pieces) (insideAll pieces) p.prop
    have restrictedBounds : ∀ z ∈ restrictRankInterval (assemble pieces).val p.val,
        p.val.1 ≤ z ∧ z ≤ p.val.2 :=
      fun _ hz => (Finset.mem_filter.mp hz).2
    have sameInside : ((restrictRankInterval (assemble pieces).val p.val).filter
        fun z => p.val.1 < z ∧ z < p.val.2) = ((pieces p).val.filter
        fun z => p.val.1 < z ∧ z < p.val.2) := by
      calc
        _ = (assemble pieces).val.filter (fun z => p.val.1 < z ∧ z < p.val.2) := by
          ext z
          simp only [restrictRankInterval,Finset.mem_filter]
          constructor
          · rintro ⟨⟨inMid, _⟩,lo,hi⟩
            exact ⟨inMid,lo,hi⟩
          · rintro ⟨inMid,lo,hi⟩
            exact ⟨⟨inMid,lo.le,hi.le⟩,lo,hi⟩
        _ = _ := by
          change ((upper ∪ (orderedRankGaps upper).biUnion (interiorChoices pieces)).filter
            fun z => p.val.1 < z ∧ z < p.val.2) = _
          rw [localInside]
          simp [interiorChoices,p.prop]
    calc
      _ = insert p.val.1 (insert p.val.2
          ((restrictRankInterval (assemble pieces).val p.val).filter fun z => p.val.1 < z ∧ z < p.val.2)) :=
        (insert_interval_endpoints restrictedBounds leftInRestricted rightInRestricted).symm
      _ = insert p.val.1 (insert p.val.2 ((pieces p).val.filter fun z => p.val.1 < z ∧ z < p.val.2)) := by
        rw [sameInside]
      _ = _ := insert_interval_endpoints props.1 props.2.1 props.2.2.1
