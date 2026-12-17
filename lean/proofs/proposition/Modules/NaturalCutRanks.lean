import GapTranslation

def OrderedCutEnumeration.naturalRanks {n : ℕ} {ends : Finset (Finset (Fin n))}
    (enum : OrderedCutEnumeration ends) (s : Finset (Finset (Fin n))) : Finset ℕ :=
  (enum.selectedRanks s).map Fin.valEmbedding

theorem OrderedCutEnumeration.naturalRanks_mem {n : ℕ} {ends s : Finset (Finset (Fin n))}
    (enum : OrderedCutEnumeration ends) (i : Fin ends.card) :
    i.val ∈ enum.naturalRanks s ↔ (enum.lookup i).val ∈ s := by
  constructor
  · intro hi
    obtain ⟨j, hj, eq⟩ := Finset.mem_map.mp hi
    have jEq : j = i := Fin.ext eq
    have inS := (Finset.mem_filter.mp hj).2
    exact jEq ▸ inS
  · intro hi
    exact Finset.mem_map.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩,rfl⟩

theorem OrderedCutEnumeration.naturalRanks_bound {n : ℕ} {ends s : Finset (Finset (Fin n))}
    (enum : OrderedCutEnumeration ends) {k : ℕ} (hk : k ∈ enum.naturalRanks s) : k < ends.card := by
  obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hk
  exact i.isLt

theorem OrderedCutEnumeration.naturalRanks_card {n : ℕ} {ends s : Finset (Finset (Fin n))}
    (enum : OrderedCutEnumeration ends) (sub : s ⊆ ends) :
    (enum.naturalRanks s).card = s.card := by
  rw [OrderedCutEnumeration.naturalRanks,Finset.card_map,enum.selectedRanks_card sub]

theorem OrderedCutEnumeration.naturalRanks_mono {n : ℕ} {ends : Finset (Finset (Fin n))}
    (enum : OrderedCutEnumeration ends) : Monotone enum.naturalRanks := by
  intro l r lr k hk
  obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hk
  exact Finset.mem_map.mpr ⟨i,enum.selectedRanks_mono lr hi,rfl⟩

theorem OrderedCutEnumeration.naturalRanks_subset_iff {n : ℕ}
    {ends l r : Finset (Finset (Fin n))} (enum : OrderedCutEnumeration ends) (sub : l ⊆ ends) :
    enum.naturalRanks l ⊆ enum.naturalRanks r ↔ l ⊆ r := by
  constructor
  · intro small cut inL
    let i := enum.lookup.symm ⟨cut,sub inL⟩
    have eq : (enum.lookup i).val = cut := by dsimp [i]; rw [Equiv.apply_symm_apply]
    have iIn : i.val ∈ enum.naturalRanks l := (enum.naturalRanks_mem i).mpr (eq ▸ inL)
    have remains := (enum.naturalRanks_mem i).mp (small iIn)
    exact eq ▸ remains
  · exact fun h => enum.naturalRanks_mono h

theorem OrderedCutEnumeration.naturalRanks_full {n : ℕ} {ends : Finset (Finset (Fin n))}
    (enum : OrderedCutEnumeration ends) :
    enum.naturalRanks ends = Finset.range ends.card := by
  ext j
  constructor
  · exact fun hj => Finset.mem_range.mpr (enum.naturalRanks_bound hj)
  · intro hj
    let i : Fin ends.card := ⟨j,Finset.mem_range.mp hj⟩
    exact (enum.naturalRanks_mem i).mpr (enum.lookup i).prop

theorem OrderedCutEnumeration.naturalRanks_gap_iff {n : ℕ}
    {ends mid : Finset (Finset (Fin n))} (enum : OrderedCutEnumeration ends)
    (sub : saganSundaram67Endpoints mid ⊆ ends) (i j : Fin ends.card) :
    (i.val,j.val) ∈ orderedRankGaps (enum.naturalRanks (saganSundaram67Endpoints mid)) ↔
      ((enum.lookup i).val,(enum.lookup j).val) ∈ saganSundaram67Gaps mid := by
  rw [orderedRankGaps_mem_iff, enum.selectedRanks_gap_iff sub i j]
  have iMembership : i.val ∈ enum.naturalRanks (saganSundaram67Endpoints mid) ↔
      i ∈ enum.selectedRanks (saganSundaram67Endpoints mid) := by
    rw [enum.naturalRanks_mem]
    exact (Finset.mem_filter.trans (by simp)).symm
  have jMembership : j.val ∈ enum.naturalRanks (saganSundaram67Endpoints mid) ↔
      j ∈ enum.selectedRanks (saganSundaram67Endpoints mid) := by
    rw [enum.naturalRanks_mem]
    exact (Finset.mem_filter.trans (by simp)).symm
  have excludes :
      (∃ k ∈ enum.naturalRanks (saganSundaram67Endpoints mid), i.val < k ∧ k < j.val) ↔
      ∃ k ∈ enum.selectedRanks (saganSundaram67Endpoints mid), i < k ∧ k < j := by
    constructor
    · rintro ⟨k, has, left, right⟩
      let idx : Fin ends.card := ⟨k, enum.naturalRanks_bound has⟩
      obtain ⟨l, inSelection, eq⟩ := Finset.mem_map.mp has
      have eqIdx : l = idx := Fin.ext eq
      exact ⟨idx,eqIdx ▸ inSelection,left,right⟩
    · rintro ⟨k, has, left, right⟩
      exact ⟨k.val,Finset.mem_map.mpr ⟨k,has,rfl⟩,left,right⟩
  rw [iMembership,jMembership,excludes]
  rfl

theorem orderedCut_endpoints_subset {n : ℕ} {lower mid : Finset (Finset (Fin n))}
    (chain : mid ⊆ lower) :
    saganSundaram67Endpoints mid ⊆ saganSundaram67Endpoints lower := by
  unfold saganSundaram67Endpoints
  exact Finset.insert_subset_insert _ (Finset.insert_subset_insert _ chain)

theorem intermediateCut_valid_iff_natural_admissible {d r n : ℕ}
    {lower mid : Finset (Finset (Fin n))} (lowerValid : saganSundaram67Valid d r n lower)
    (residue : r < d) (sub : mid ⊆ lower)
    (enum : OrderedCutEnumeration (saganSundaram67Endpoints lower)) :
    saganSundaram67Valid d r n mid ↔ orderedRankGapsAdmissible (d / Nat.gcd d r)
      (enum.naturalRanks (saganSundaram67Endpoints mid)) := by
  have endsSub := orderedCut_endpoints_subset sub
  constructor
  · intro valid ⟨a,b⟩ gap
    have info := orderedRankGaps_mem_iff.mp gap
    let i : Fin (saganSundaram67Endpoints lower).card := ⟨a,enum.naturalRanks_bound info.1⟩
    let j : Fin (saganSundaram67Endpoints lower).card := ⟨b,enum.naturalRanks_bound info.2.1⟩
    have newGap := (enum.naturalRanks_gap_iff endsSub i j).mp gap
    exact (orderedCut_interval_merge_criterion lowerValid residue enum
      (show i < j from info.2.2.1)).mp (valid.2.2.2 _ newGap)
  · intro valid
    apply (intermediateCut_valid_iff_rank_gaps lowerValid residue sub enum).mpr
    intro i hi j hj ordered noMiddle
    have actual := (enum.selectedRanks_gap_iff endsSub i j).mpr ⟨hi,hj,ordered,noMiddle⟩
    exact valid (i.val,j.val) ((enum.naturalRanks_gap_iff endsSub i j).mpr actual)
