import IntermediateCutFamilies

def orderedRankGaps (s : Finset ℕ) : Finset (ℕ × ℕ) :=
  (s.product s).filter fun p => p.1 < p.2 ∧ ¬ ∃ c ∈ s, p.1 < c ∧ c < p.2

theorem orderedRankGaps_mem_iff {s : Finset ℕ} {a b : ℕ} :
    (a,b) ∈ orderedRankGaps s ↔ a ∈ s ∧ b ∈ s ∧ a < b ∧
      ¬ ∃ c ∈ s, a < c ∧ c < b := by
  unfold orderedRankGaps
  constructor
  · intro h
    obtain ⟨members, order, gaps⟩ := Finset.mem_filter.mp h
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp members
    exact ⟨ha,hb,order,gaps⟩
  · rintro ⟨ha,hb,order,gaps⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha,hb⟩,order,gaps⟩

theorem orderedRankGaps_unique_cover {s : Finset ℕ} {a b c d x y : ℕ}
    (first : (a,b) ∈ orderedRankGaps s) (second : (c,d) ∈ orderedRankGaps s)
    (less : x < y) (lo : a ≤ x) (hi : y ≤ b) (low : c ≤ x) (high : y ≤ d) :
    (a,b) = (c,d) := by
  obtain ⟨aIn,bIn,_,firstGap⟩ := orderedRankGaps_mem_iff.mp first
  obtain ⟨cIn,dIn,_,secondGap⟩ := orderedRankGaps_mem_iff.mp second
  have eqStart : a = c := by
    rcases lt_trichotomy a c with earlier | equal | later
    · exact False.elim (firstGap ⟨c,cIn,earlier,by omega⟩)
    · exact equal
    · exact False.elim (secondGap ⟨a,aIn,later,by omega⟩)
  have eqEnd : b = d := by
    rcases lt_trichotomy b d with earlier | equal | later
    · exact False.elim (secondGap ⟨b,bIn,by omega,earlier⟩)
    · exact equal
    · exact False.elim (firstGap ⟨d,dIn,by omega,later⟩)
  exact Prod.ext eqStart eqEnd

theorem orderedRankGaps_cover_interval {s : Finset ℕ} {total x y : ℕ}
    (zero : 0 ∈ s) (top : total ∈ s) (less : x < y) (inside : y ≤ total)
    (noInterior : ¬ ∃ c ∈ s, x < c ∧ c < y) :
    ∃ p ∈ orderedRankGaps s, p.1 ≤ x ∧ y ≤ p.2 := by
  let before := s.filter fun a => a ≤ x
  let after := s.filter fun b => y ≤ b
  have beforeNe : before.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨zero, Nat.zero_le _⟩⟩
  have afterNe : after.Nonempty := ⟨total, Finset.mem_filter.mpr ⟨top, inside⟩⟩
  let a := before.max' beforeNe
  let b := after.min' afterNe
  have aMem : a ∈ before := Finset.max'_mem _ _
  have bMem : b ∈ after := Finset.min'_mem _ _
  have aInfo := Finset.mem_filter.mp aMem
  have bInfo := Finset.mem_filter.mp bMem
  refine ⟨(a,b), orderedRankGaps_mem_iff.mpr ⟨aInfo.1,bInfo.1,by omega,?_⟩,aInfo.2,bInfo.2⟩
  rintro ⟨c,cIn,lo,hi⟩
  by_cases leX : c ≤ x
  · have le := Finset.le_max' before c (Finset.mem_filter.mpr ⟨cIn,leX⟩)
    omega
  by_cases geY : y ≤ c
  · have le := Finset.min'_le after c (Finset.mem_filter.mpr ⟨cIn,geY⟩)
    omega
  exact noInterior ⟨c,cIn,by omega,by omega⟩

theorem orderedRankGaps_cover_interior {s : Finset ℕ} {total x : ℕ}
    (zero : 0 ∈ s) (top : total ∈ s) (below : x < total) (xOut : x ∉ s) :
    ∃ p ∈ orderedRankGaps s, p.1 < x ∧ x < p.2 := by
  obtain ⟨p, pMem, lo, hi⟩ :=
    orderedRankGaps_cover_interval zero top (Nat.lt_succ_self x) (by omega)
      (by rintro ⟨c,_,lc,hc⟩; omega)
  have pInfo := orderedRankGaps_mem_iff.mp pMem
  refine ⟨p,pMem,?_ , by omega⟩
  by_contra! pAtX
  have eq : p.1 = x := by omega
  exact xOut (eq ▸ pInfo.1)

theorem orderedRankGaps_local_union_restrict {s : Finset ℕ}
    (choices : ℕ × ℕ → Finset ℕ)
    (bounds : ∀ p ∈ orderedRankGaps s, ∀ z ∈ choices p, p.1 < z ∧ z < p.2)
    {p : ℕ × ℕ} (pMem : p ∈ orderedRankGaps s) :
    ((s ∪ (orderedRankGaps s).biUnion choices).filter fun z => p.1 < z ∧ z < p.2) = choices p := by
  classical
  rcases p with ⟨a,b⟩
  have pInfo := orderedRankGaps_mem_iff.mp pMem
  ext z
  constructor
  · intro hz
    obtain ⟨united, lo, hi⟩ := Finset.mem_filter.mp hz
    rcases Finset.mem_union.mp united with original | added
    · exact False.elim (pInfo.2.2.2 ⟨z,original,lo,hi⟩)
    obtain ⟨⟨c,d⟩, qMem, qHas⟩ := Finset.mem_biUnion.mp added
    obtain ⟨lo', hi'⟩ := bounds (c,d) qMem z qHas
    have equal : (a,b) = (c,d) :=
      orderedRankGaps_unique_cover pMem qMem (Nat.lt_succ_self z) lo.le
        (by omega) lo'.le (by omega)
    exact equal.symm ▸ qHas
  · intro hz
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(a,b),pMem,hz⟩), bounds _ pMem _ hz⟩

theorem orderedRankGaps_reassemble {upper middle : Finset ℕ} {total : ℕ}
    (sub : upper ⊆ middle) (zero : 0 ∈ upper) (top : total ∈ upper)
    (bound : ∀ z ∈ middle, z ≤ total) :
    upper ∪ (orderedRankGaps upper).biUnion (fun p => middle.filter fun z => p.1 < z ∧ z < p.2) =
      middle := by
  ext z
  constructor
  · intro hz
    rcases Finset.mem_union.mp hz with original | added
    · exact sub original
    · obtain ⟨p, _, pHas⟩ := Finset.mem_biUnion.mp added
      exact (Finset.mem_filter.mp pHas).1
  · intro hz
    by_cases upperHas : z ∈ upper
    · exact Finset.mem_union_left _ upperHas
    have less : z < total := by
      refine lt_of_le_of_ne (bound z hz) fun eq => ?_
      exact upperHas (eq.symm ▸ top)
    obtain ⟨p, pMem, inGap⟩ := orderedRankGaps_cover_interior zero top less upperHas
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p,pMem,Finset.mem_filter.mpr ⟨hz,inGap⟩⟩)

def orderedRankGapsAdmissible (q : ℕ) (s : Finset ℕ) : Prop :=
  ∀ p ∈ orderedRankGaps s, q ∣ p.2-p.1-1

theorem orderedRankGaps_assemble_valid_iff {upper : Finset ℕ} {q total : ℕ}
    (zero : 0 ∈ upper) (top : total ∈ upper)
    (topOrder : ∀ z ∈ upper, z ≤ total) (choices : ℕ × ℕ → Finset ℕ)
    (bounds : ∀ p ∈ orderedRankGaps upper, ∀ z ∈ choices p, p.1 < z ∧ z < p.2) :
    orderedRankGapsAdmissible q (upper ∪ (orderedRankGaps upper).biUnion choices) ↔
      ∀ p ∈ orderedRankGaps upper,
        orderedRankGapsAdmissible q (insert p.1 (insert p.2 (choices p))) := by
  classical
  let middle := upper ∪ (orderedRankGaps upper).biUnion choices
  have upperSub : upper ⊆ middle := Finset.subset_union_left
  have localSub {p : ℕ × ℕ} (hp : p ∈ orderedRankGaps upper) :
      insert p.1 (insert p.2 (choices p)) ⊆ middle := by
    rcases p with ⟨a,b⟩
    obtain ⟨aIn,bIn,_,_⟩ := orderedRankGaps_mem_iff.mp hp
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hs
    · exact upperSub aIn
    rcases Finset.mem_insert.mp hs with rfl | hs
    · exact upperSub bIn
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(a,b),hp,hs⟩)
  have intermediate_bound : ∀ z ∈ middle, z ≤ total := by
    intro z hz
    rcases Finset.mem_union.mp hz with first | rest
    · exact topOrder z first
    · obtain ⟨⟨a,b⟩, mem, contains⟩ := Finset.mem_biUnion.mp rest
      exact ((bounds (a,b) mem z contains).2).le.trans
        (topOrder b (orderedRankGaps_mem_iff.mp mem).2.1)
  have inLocal {p : ℕ × ℕ} (hp : p ∈ orderedRankGaps upper) {z : ℕ}
      (hz : z ∈ middle) (left : p.1 ≤ z) (right : z ≤ p.2) :
      z ∈ insert p.1 (insert p.2 (choices p)) := by
    rcases Nat.lt_or_eq_of_le left with lt | eq
    · rcases Nat.lt_or_eq_of_le right with lt' | eq'
      · have belongs : z ∈ middle.filter (fun z => p.1 < z ∧ z < p.2) :=
          Finset.mem_filter.mpr ⟨hz,lt,lt'⟩
        rw [orderedRankGaps_local_union_restrict choices bounds hp] at belongs
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem belongs)
      · exact Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl eq'))
    · exact Finset.mem_insert.mpr (Or.inl eq.symm)
  constructor
  · intro all ⟨a,b⟩ hp ⟨x,y⟩ localGap
    have info := orderedRankGaps_mem_iff.mp hp
    obtain ⟨xLocal,yLocal,xy,noInterior⟩ := orderedRankGaps_mem_iff.mp localGap
    have localBounds : ∀ z ∈ insert a (insert b (choices (a,b))), a ≤ z ∧ z ≤ b := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact ⟨le_rfl,info.2.2.1.le⟩
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact ⟨info.2.2.1.le,le_rfl⟩
      · exact ⟨(bounds _ hp _ hz).1.le,(bounds _ hp _ hz).2.le⟩
    apply all (x,y)
    refine orderedRankGaps_mem_iff.mpr ⟨localSub hp xLocal,localSub hp yLocal,xy,?_⟩
    rintro ⟨z,hz,lo,hi⟩
    exact noInterior ⟨z,inLocal hp hz ((localBounds _ xLocal).1.trans lo.le)
      (hi.le.trans (localBounds _ yLocal).2),lo,hi⟩
  · intro all ⟨x,y⟩ midGap
    obtain ⟨xIn,yIn,xy,none⟩ := orderedRankGaps_mem_iff.mp midGap
    obtain ⟨⟨a,b⟩, hp, lo, hi⟩ := orderedRankGaps_cover_interval zero top xy
      (intermediate_bound y yIn) (fun ⟨z,hz,less,greater⟩ => none ⟨z,upperSub hz,less,greater⟩)
    apply all (a,b) hp (x,y)
    refine orderedRankGaps_mem_iff.mpr ⟨inLocal hp xIn lo (xy.le.trans hi),
      inLocal hp yIn (lo.trans xy.le) hi,xy,?_⟩
    exact fun ⟨z,hz,less,greater⟩ => none ⟨z,localSub hp hz,less,greater⟩
