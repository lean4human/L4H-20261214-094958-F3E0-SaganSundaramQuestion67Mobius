import GenuineRefinements

open scoped BigOperators

theorem natural_restricted_rank_card {n : ℕ} {lower mid : Finset (Finset (Fin n))}
    (sub : mid ⊆ lower) (enum : OrderedCutEnumeration (saganSundaram67Endpoints lower))
    {i j : Fin (saganSundaram67Endpoints lower).card}
    (ordered : i < j) (inI : (enum.lookup i).val ∈ saganSundaram67Endpoints mid)
    (inJ : (enum.lookup j).val ∈ saganSundaram67Endpoints mid) :
    (restrictRankInterval (enum.naturalRanks (saganSundaram67Endpoints mid)) (i.val,j.val)).card - 2 =
      (mid.filter fun c => (enum.lookup i).val ⊂ c ∧ c ⊂ (enum.lookup j).val).card := by
  let a := (enum.lookup i).val
  let b := (enum.lookup j).val
  let cuts := mid.filter fun c => a ⊂ c ∧ c ⊂ b
  let rankCuts := enum.naturalRanks cuts
  let room := restrictRankInterval (enum.naturalRanks (saganSundaram67Endpoints mid)) (i.val,j.val)
  have iRank := (enum.naturalRanks_mem i).mpr inI
  have jRank := (enum.naturalRanks_mem j).mpr inJ
  have between (k : Fin (saganSundaram67Endpoints lower).card) (lo : i < k) (hi : k < j) :
      (enum.lookup k).val ∈ saganSundaram67Endpoints mid ↔ (enum.lookup k).val ∈ cuts := by
    have l : a ⊂ (enum.lookup k).val := enum.strictlyIncreasing lo
    have r : (enum.lookup k).val ⊂ b := enum.strictlyIncreasing hi
    constructor
    · intro endpoint
      have notEmpty : (enum.lookup k).val ≠ ∅ := by
        intro eq
        have h := l
        rw [eq] at h
        exact (not_lt_of_ge (Finset.empty_subset a)) h
      have notUniv : (enum.lookup k).val ≠ Finset.univ := by
        intro eq
        have h := r
        rw [eq] at h
        exact (not_lt_of_ge (Finset.subset_univ b)) h
      have member : (enum.lookup k).val ∈ mid := by
        have h : (enum.lookup k).val = ∅ ∨ (enum.lookup k).val = Finset.univ ∨
            (enum.lookup k).val ∈ mid := Finset.mem_insert.mp endpoint |>.elim Or.inl
              (fun rest => Or.inr (Finset.mem_insert.mp rest))
        exact (h.resolve_left notEmpty).resolve_left notUniv
      exact Finset.mem_filter.mpr ⟨member,l,r⟩
    · intro need
      have member := (Finset.mem_filter.mp need).1
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem member)
  have parts : room = insert i.val (insert j.val rankCuts) := by
    ext x
    constructor
    · intro h
      obtain ⟨rank,xLo,xHi⟩ := Finset.mem_filter.mp h
      by_cases eq : x = i.val
      · exact Finset.mem_insert.mpr (Or.inl eq)
      by_cases eq' : x = j.val
      · exact Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl eq'))
      let k : Fin (saganSundaram67Endpoints lower).card := ⟨x,enum.naturalRanks_bound rank⟩
      have lo : i < k := show i.val < x by omega
      have hi : k < j := show x < j.val by omega
      have kIn := (enum.naturalRanks_mem k).mp rank
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        ((enum.naturalRanks_mem k).mpr ((between k lo hi).mp kIn)))
    · intro h
      rcases Finset.mem_insert.mp h with rfl | h
      · exact Finset.mem_filter.mpr ⟨iRank,le_rfl,ordered.le⟩
      rcases Finset.mem_insert.mp h with rfl | h
      · exact Finset.mem_filter.mpr ⟨jRank,ordered.le,le_rfl⟩
      let k : Fin (saganSundaram67Endpoints lower).card := ⟨x,enum.naturalRanks_bound h⟩
      have kIn := (enum.naturalRanks_mem k).mp h
      obtain ⟨_, low, high⟩ := Finset.mem_filter.mp kIn
      have kl := enum.strictlyIncreasing.lt_iff_lt.mp low
      have kh := enum.strictlyIncreasing.lt_iff_lt.mp high
      exact Finset.mem_filter.mpr
        ⟨(enum.naturalRanks_mem k).mpr ((between k kl kh).mpr kIn),kl.le,kh.le⟩
  have iAway : i.val ∉ rankCuts := by
    intro h
    exact (lt_irrefl a) ((Finset.mem_filter.mp ((enum.naturalRanks_mem i).mp h)).2.1)
  have jAway : j.val ∉ rankCuts := by
    intro h
    exact (lt_irrefl b) ((Finset.mem_filter.mp ((enum.naturalRanks_mem j).mp h)).2.2)
  have distinct : i.val ≠ j.val := Nat.ne_of_lt ordered
  have iAway' : i.val ∉ insert j.val rankCuts := by simp [iAway,distinct]
  have cSub : cuts ⊆ saganSundaram67Endpoints lower := by
    intro z hz
    have inMid := (Finset.mem_filter.mp hz).1
    have inLow := sub inMid
    simp [saganSundaram67Endpoints,inLow]
  change room.card-2 = cuts.card
  rw [parts,Finset.card_insert_of_notMem iAway',Finset.card_insert_of_notMem jAway,
    enum.naturalRanks_card cSub]
  omega

noncomputable def genuineIntervalWeight {n : ℕ} (q : ℕ)
    (mid upper : Finset (Finset (Fin n))) : ℤ := by
  classical
  exact ∏ p ∈ saganSundaram67Gaps upper,
    saganSundaram67Factor q ((mid.filter fun c => p.1 ⊂ c ∧ c ⊂ p.2).card / q)

private theorem gap_ends_mem {n : ℕ} {s : Finset (Finset (Fin n))}
    {p : Finset (Fin n) × Finset (Fin n)} (hp : p ∈ saganSundaram67Gaps s) :
    p.1 ∈ saganSundaram67Endpoints s ∧ p.2 ∈ saganSundaram67Endpoints s :=
  Finset.mem_product.mp (Finset.mem_filter.mp hp).1

theorem genuineIntervalWeight_eq_rankWeight {n : ℕ} (q : ℕ)
    {lower upper mid : Finset (Finset (Fin n))}
    (upperMid : upper ⊆ mid) (midLower : mid ⊆ lower)
    (enum : OrderedCutEnumeration (saganSundaram67Endpoints lower)) :
    genuineIntervalWeight q mid upper =
      ∏ p ∈ orderedRankGaps (enum.naturalRanks (saganSundaram67Endpoints upper)),
        saganSundaram67Factor q
          (((restrictRankInterval (enum.naturalRanks (saganSundaram67Endpoints mid)) p).card-2)/q) := by
  classical
  have sub := orderedCut_endpoints_subset (upperMid.trans midLower)
  let L := saganSundaram67Endpoints lower
  let gapRank (p : Finset (Fin n) × Finset (Fin n)) (hp : p ∈ saganSundaram67Gaps upper) :
      Fin L.card × Fin L.card :=
    (enum.lookup.symm ⟨p.1,sub (gap_ends_mem hp).1⟩,
      enum.lookup.symm ⟨p.2,sub (gap_ends_mem hp).2⟩)
  have decode (p : Finset (Fin n) × Finset (Fin n)) (hp : p ∈ saganSundaram67Gaps upper) :
      ((enum.lookup (gapRank p hp).1).val, (enum.lookup (gapRank p hp).2).val) = p := by
    unfold gapRank
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  unfold genuineIntervalWeight
  refine Finset.prod_bij
    (fun p hp => ((gapRank p hp).1.val,(gapRank p hp).2.val)) ?_ ?_ ?_ ?_
  · intro p hp
    apply (enum.naturalRanks_gap_iff sub _ _).mpr
    rwa [decode]
  · intro p hp s hs same
    have left : (gapRank p hp).1 = (gapRank s hs).1 :=
      Fin.ext (congrArg Prod.fst same)
    have right : (gapRank p hp).2 = (gapRank s hs).2 :=
      Fin.ext (congrArg Prod.snd same)
    rw [← decode p hp, ← decode s hs, left, right]
  · intro p hp
    rcases p with ⟨a,b⟩
    have info := orderedRankGaps_mem_iff.mp hp
    let i : Fin L.card := ⟨a,enum.naturalRanks_bound info.1⟩
    let j : Fin L.card := ⟨b,enum.naturalRanks_bound info.2.1⟩
    let s := ((enum.lookup i).val,(enum.lookup j).val)
    have h : s ∈ saganSundaram67Gaps upper := (enum.naturalRanks_gap_iff sub i j).mp hp
    refine ⟨s,h,?_⟩
    have left : (gapRank s h).1 = i := by
      apply enum.lookup.injective
      apply Subtype.ext
      exact congrArg Prod.fst (decode s h)
    have right : (gapRank s h).2 = j := by
      apply enum.lookup.injective
      apply Subtype.ext
      exact congrArg Prod.snd (decode s h)
    rw [left,right]
  · intro p hp
    let i := (gapRank p hp).1
    let j := (gapRank p hp).2
    have left : (enum.lookup i).val = p.1 := congrArg Prod.fst (decode p hp)
    have right : (enum.lookup j).val = p.2 := congrArg Prod.snd (decode p hp)
    have edge : ((enum.lookup i).val,(enum.lookup j).val) ∈ saganSundaram67Gaps upper := by
      rw [left,right]
      exact hp
    have increasing : i < j := ((enum.selectedRanks_gap_iff sub i j).mp edge).2.2.1
    have insideI : (enum.lookup i).val ∈ saganSundaram67Endpoints mid :=
      left ▸ orderedCut_endpoints_subset upperMid (gap_ends_mem hp).1
    have insideJ : (enum.lookup j).val ∈ saganSundaram67Endpoints mid :=
      right ▸ orderedCut_endpoints_subset upperMid (gap_ends_mem hp).2
    have same := natural_restricted_rank_card midLower enum increasing insideI insideJ
    rw [left,right] at same
    rw [same]

theorem genuineRefinementChoices_sum {d r n : ℕ} (residue : r < d)
    {lower upper : Finset (Finset (Fin n))} (lowerValid : saganSundaram67Valid d r n lower)
    (upperValid : saganSundaram67Valid d r n upper) (included : upper ⊆ lower) :
    (∑ mid ∈ genuineRefinementChoices d r lower upper,
      genuineIntervalWeight (d/Nat.gcd d r) mid upper) =
      if lower = upper then 1 else 0 := by
  classical
  let ends := saganSundaram67Endpoints lower
  let enum := orderedCut_enumeration ends (orderedCut_endpoints_comparable lowerValid)
  let t := ends.card-1
  let q := d/Nat.gcd d r
  let rankedUpper := enum.naturalRanks (saganSundaram67Endpoints upper)
  have dPos : 0 < d := by omega
  have qPos : 0 < q := Nat.div_pos (Nat.gcd_le_left _ dPos) (Nat.gcd_pos_of_pos_left _ dPos)
  have endsNe : ends.Nonempty := ⟨∅,by simp [ends,saganSundaram67Endpoints]⟩
  have totalEq : ends.card = t+1 := by
    have one := Finset.card_pos.mpr endsNe
    dsimp [t]
    omega
  have bounds := enum.naturalRanks_endpoints (mid := upper) totalEq
  have rankBound : ∀ z ∈ rankedUpper, z ≤ t := by
    intro z hz
    have h := enum.naturalRanks_bound hz
    omega
  have rankValid := (intermediateCut_valid_iff_natural_admissible lowerValid residue included enum).mp upperValid
  let choices := genuineRefinementChoicesEquiv residue lowerValid upperValid included enum totalEq
  have eqWeighted :=
    Fintype.sum_equiv choices
      (fun mid => genuineIntervalWeight q mid.val upper)
      (fun mid => ∏ p ∈ orderedRankGaps rankedUpper,
        saganSundaram67Factor q (((restrictRankInterval mid.val p).card-2)/q))
      (fun mid => by
        have info := genuineRefinementChoices_mem.mp mid.prop
        exact genuineIntervalWeight_eq_rankWeight q info.2.1 info.1 enum)
  change (∑ mid ∈ (genuineRefinementChoices d r lower upper).attach,
      genuineIntervalWeight q mid.val upper) =
    (∑ mid ∈ (rankIntermediateChoices q t rankedUpper).attach,
      ∏ p ∈ orderedRankGaps rankedUpper, saganSundaram67Factor q (((restrictRankInterval mid.val p).card-2)/q))
    at eqWeighted
  rw [Finset.sum_attach _ (fun mid => genuineIntervalWeight q mid upper),
    Finset.sum_attach _ (fun mid : Finset ℕ => ∏ p ∈ orderedRankGaps rankedUpper,
      saganSundaram67Factor q (((restrictRankInterval mid p).card-2)/q))] at eqWeighted
  rw [eqWeighted, rankIntermediateChoices_sum q t qPos rankedUpper bounds.1 bounds.2 rankBound rankValid]
  have same : rankedUpper = Finset.range (t+1) ↔ lower = upper := by
    rw [← totalEq, ← enum.naturalRanks_full]
    constructor
    · intro eq
      have inc := (enum.naturalRanks_subset_iff (subset_rfl (a := ends))).mp eq.ge
      have lo := midpoint_subset_of_endpoint_subset lowerValid.2.1 inc
      exact Finset.Subset.antisymm lo included
    · rintro rfl
      rfl
  by_cases h : lower = upper
  · exact (ite_eq_left (same.mpr h)).trans (ite_eq_left h).symm
  · exact (ite_eq_right (mt same.mp h)).trans (ite_eq_right h).symm
