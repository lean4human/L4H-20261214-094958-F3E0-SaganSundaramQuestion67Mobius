import RankCutFamilies

def OrderedCutEnumeration.selectedRanks {n : ℕ} {ends : Finset (Finset (Fin n))}
    (enum : OrderedCutEnumeration ends) (middle : Finset (Finset (Fin n))) :
    Finset (Fin ends.card) :=
  Finset.univ.filter fun i => (enum.lookup i).val ∈ middle

private theorem OrderedCutEnumeration.selectedRanks_mem_iff {n : ℕ}
    {ends middle : Finset (Finset (Fin n))} (enum : OrderedCutEnumeration ends) (i : Fin ends.card) :
    i ∈ enum.selectedRanks middle ↔ (enum.lookup i).val ∈ middle := by
  simp [OrderedCutEnumeration.selectedRanks]

theorem OrderedCutEnumeration.selectedRanks_image {n : ℕ} {ends middle : Finset (Finset (Fin n))}
    (enum : OrderedCutEnumeration ends) (small : middle ⊆ ends) :
    (enum.selectedRanks middle).image (fun i => (enum.lookup i).val) = middle := by
  ext u
  constructor
  · rintro hu
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
    exact (enum.selectedRanks_mem_iff i).mp hi
  · intro hu
    let i := enum.lookup.symm ⟨u, small hu⟩
    have eq : (enum.lookup i).val = u := by
      dsimp [i]
      rw [Equiv.apply_symm_apply]
    exact Finset.mem_image.mpr ⟨i, (enum.selectedRanks_mem_iff i).mpr (eq ▸ hu), eq⟩

theorem OrderedCutEnumeration.selectedRanks_card {n : ℕ} {ends middle : Finset (Finset (Fin n))}
    (enum : OrderedCutEnumeration ends) (small : middle ⊆ ends) :
    (enum.selectedRanks middle).card = middle.card := by
  have inj : Function.Injective (fun i => (enum.lookup i).val) :=
    enum.strictlyIncreasing.injective
  have sizes := congrArg Finset.card (enum.selectedRanks_image small)
  rw [Finset.card_image_of_injective _ inj] at sizes
  exact sizes

theorem OrderedCutEnumeration.selectedRanks_gap_iff {n : ℕ}
    {ends middle : Finset (Finset (Fin n))} (enum : OrderedCutEnumeration ends)
    (small : saganSundaram67Endpoints middle ⊆ ends) (i j : Fin ends.card) :
    ((enum.lookup i).val, (enum.lookup j).val) ∈ saganSundaram67Gaps middle ↔
      i ∈ enum.selectedRanks (saganSundaram67Endpoints middle) ∧
      j ∈ enum.selectedRanks (saganSundaram67Endpoints middle) ∧ i < j ∧
      ¬ ∃ k ∈ enum.selectedRanks (saganSundaram67Endpoints middle), i < k ∧ k < j := by
  have middleStatement :
      (∃ u ∈ saganSundaram67Endpoints middle, (enum.lookup i).val ⊂ u ∧ u ⊂ (enum.lookup j).val) ↔
      ∃ k ∈ enum.selectedRanks (saganSundaram67Endpoints middle), i < k ∧ k < j := by
    constructor
    · rintro ⟨u, hu, before, after⟩
      let k := enum.lookup.symm ⟨u, small hu⟩
      have eq : (enum.lookup k).val = u := by
        dsimp [k]
        rw [Equiv.apply_symm_apply]
      refine ⟨k, (enum.selectedRanks_mem_iff k).mpr (eq ▸ hu), ?_, ?_⟩
      · exact enum.strictlyIncreasing.lt_iff_lt.mp (eq ▸ before)
      · exact enum.strictlyIncreasing.lt_iff_lt.mp (eq ▸ after)
    · rintro ⟨k, hk, before, after⟩
      exact ⟨(enum.lookup k).val, (enum.selectedRanks_mem_iff k).mp hk,
        enum.strictlyIncreasing before, enum.strictlyIncreasing after⟩
  unfold saganSundaram67Gaps
  constructor
  · intro h
    obtain ⟨both, ordered, noMiddle⟩ := Finset.mem_filter.mp h
    obtain ⟨hi, hj⟩ := Finset.mem_product.mp both
    exact ⟨(enum.selectedRanks_mem_iff i).mpr hi, (enum.selectedRanks_mem_iff j).mpr hj,
      enum.strictlyIncreasing.lt_iff_lt.mp ordered, fun existsRank => noMiddle (middleStatement.mpr existsRank)⟩
  · rintro ⟨hi,hj,ordered,noMiddle⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨(enum.selectedRanks_mem_iff i).mp hi, (enum.selectedRanks_mem_iff j).mp hj⟩,
      enum.strictlyIncreasing ordered, fun existsCut => noMiddle (middleStatement.mp existsCut)⟩

private theorem orderedCut_endpoints_mono {n : ℕ} {l m : Finset (Finset (Fin n))} (sub : m ⊆ l) :
    saganSundaram67Endpoints m ⊆ saganSundaram67Endpoints l := by
  unfold saganSundaram67Endpoints
  exact Finset.insert_subset_insert _ (Finset.insert_subset_insert _ sub)

theorem intermediateCut_valid_iff_rank_gaps {d r n : ℕ}
    {lower middle : Finset (Finset (Fin n))} (lowerValid : saganSundaram67Valid d r n lower)
    (residue : r < d) (sub : middle ⊆ lower)
    (enum : OrderedCutEnumeration (saganSundaram67Endpoints lower)) :
    saganSundaram67Valid d r n middle ↔
      ∀ i ∈ enum.selectedRanks (saganSundaram67Endpoints middle),
      ∀ j ∈ enum.selectedRanks (saganSundaram67Endpoints middle), i < j →
      (¬ ∃ k ∈ enum.selectedRanks (saganSundaram67Endpoints middle), i < k ∧ k < j) →
      d / Nat.gcd d r ∣ j.val-i.val-1 := by
  have endsSub := orderedCut_endpoints_mono sub
  constructor
  · intro valid i hi j hj ordered adjacent
    have gap := (enum.selectedRanks_gap_iff endsSub i j).mpr ⟨hi,hj,ordered,adjacent⟩
    exact (orderedCut_interval_merge_criterion lowerValid residue enum ordered).mp
      (valid.2.2.2 _ gap)
  · intro rankGaps
    refine ⟨lowerValid.1, fun u hu => lowerValid.2.1 u (sub hu), ?_, ?_⟩
    · exact fun u hu v hv => lowerValid.2.2.1 u (sub hu) v (sub hv)
    · rintro ⟨a,b⟩ gap
      have both := Finset.mem_product.mp (Finset.mem_filter.mp gap).1
      have ai : a ∈ saganSundaram67Endpoints lower := endsSub both.1
      have bi : b ∈ saganSundaram67Endpoints lower := endsSub both.2
      let i := enum.lookup.symm ⟨a,ai⟩
      let j := enum.lookup.symm ⟨b,bi⟩
      have aEq : (enum.lookup i).val = a := by dsimp [i]; rw [Equiv.apply_symm_apply]
      have bEq : (enum.lookup j).val = b := by dsimp [j]; rw [Equiv.apply_symm_apply]
      have rankGap :
          ((enum.lookup i).val,(enum.lookup j).val) ∈ saganSundaram67Gaps middle := by
        simpa only [aEq,bEq] using gap
      obtain ⟨hi,hj,ordered,adjacent⟩ := (enum.selectedRanks_gap_iff endsSub i j).mp rankGap
      have result := (orderedCut_interval_merge_criterion lowerValid residue enum ordered).mpr
        (rankGaps i hi j hj ordered adjacent)
      simpa only [aEq,bEq] using result

theorem OrderedCutEnumeration.selectedRanks_image_inverse {n : ℕ}
    {ends : Finset (Finset (Fin n))} (enum : OrderedCutEnumeration ends)
    (ranks : Finset (Fin ends.card)) :
    enum.selectedRanks (ranks.image (fun i => (enum.lookup i).val)) = ranks := by
  ext i
  rw [enum.selectedRanks_mem_iff]
  constructor
  · intro h
    obtain ⟨j, hj, eq⟩ := Finset.mem_image.mp h
    exact enum.strictlyIncreasing.injective eq ▸ hj
  · intro hi
    exact Finset.mem_image_of_mem _ hi

theorem OrderedCutEnumeration.selectedRanks_mono {n : ℕ}
    {ends : Finset (Finset (Fin n))} (enum : OrderedCutEnumeration ends) :
    Monotone enum.selectedRanks := by
  intro m k sub i inM
  exact (enum.selectedRanks_mem_iff i).mpr (sub ((enum.selectedRanks_mem_iff i).mp inM))

theorem OrderedCutEnumeration.selectedRanks_subset_iff {n : ℕ}
    {ends lower upper : Finset (Finset (Fin n))} (enum : OrderedCutEnumeration ends)
    (lowerSub : lower ⊆ ends) :
    enum.selectedRanks lower ⊆ enum.selectedRanks upper ↔ lower ⊆ upper := by
  constructor
  · intro small u belongs
    rw [← enum.selectedRanks_image lowerSub] at belongs
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp belongs
    exact (enum.selectedRanks_mem_iff i).mp (small hi)
  · exact fun sub => enum.selectedRanks_mono sub

theorem OrderedCutEnumeration.min_max {n : ℕ} {ends : Finset (Finset (Fin n))}
    (enum : OrderedCutEnumeration ends) (zero : ∅ ∈ ends) (top : Finset.univ ∈ ends) {t : ℕ}
    (eq : ends.card = t+1) :
    (enum.lookup ⟨0,by omega⟩).val = ∅ ∧ (enum.lookup ⟨t,by omega⟩).val = Finset.univ := by
  let i := enum.lookup.symm ⟨∅,zero⟩
  let j := enum.lookup.symm ⟨Finset.univ,top⟩
  have lo : (enum.lookup i).val = ∅ := by dsimp [i]; rw [Equiv.apply_symm_apply]
  have hi : (enum.lookup j).val = Finset.univ := by dsimp [j]; rw [Equiv.apply_symm_apply]
  have ilow : (⟨0, by omega⟩ : Fin ends.card) ≤ i := by change 0 ≤ i.val; omega
  have jhigh : j ≤ (⟨t, by omega⟩ : Fin ends.card) := by change j.val ≤ t; have := j.isLt; omega
  have min := enum.strictlyIncreasing.monotone ilow
  have max := enum.strictlyIncreasing.monotone jhigh
  rw [lo] at min
  rw [hi] at max
  exact ⟨Finset.Subset.antisymm min (Finset.empty_subset _),
    Finset.Subset.antisymm (Finset.subset_univ _) max⟩

theorem rank_family_restore_endpoints {n : ℕ} {lower : Finset (Finset (Fin n))}
    {ends : Finset (Finset (Fin n))} (inside : ends ⊆ saganSundaram67Endpoints lower)
    (zero : ∅ ∈ ends) (top : Finset.univ ∈ ends) :
    ∃ mid ⊆ lower, saganSundaram67Endpoints mid = ends := by
  let mid := (ends.erase ∅).erase Finset.univ
  have sub : mid ⊆ lower := by
    intro x hx
    obtain ⟨xTop, before⟩ := Finset.mem_erase.mp hx
    obtain ⟨xZero, has⟩ := Finset.mem_erase.mp before
    have h := inside has
    simpa [saganSundaram67Endpoints,xZero,xTop] using h
  refine ⟨mid,sub,?_⟩
  ext x
  change x ∈ insert ∅ (insert Finset.univ mid) ↔ x ∈ ends
  by_cases a : x = ∅
  · simpa only [a, Finset.mem_insert, true_or, true_iff] using zero
  by_cases b : x = Finset.univ
  · rw [b]
    simp [top]
  simp [mid,a,b]

theorem rank_family_restore_endpoints_unique {n : ℕ} {lower l r : Finset (Finset (Fin n))}
    (lowerProper : ∀ x ∈ lower, x.Nonempty ∧ x ≠ Finset.univ)
    (subL : l ⊆ lower) (subR : r ⊆ lower)
    (same : saganSundaram67Endpoints l = saganSundaram67Endpoints r) : l = r := by
  have lToR : l ⊆ r := by
    intro x hx
    have parts := lowerProper x (subL hx)
    have inEnds : x ∈ saganSundaram67Endpoints l := by simp [saganSundaram67Endpoints,hx]
    rw [same] at inEnds
    have nonzero : x ≠ ∅ := Finset.nonempty_iff_ne_empty.mp parts.1
    simpa [saganSundaram67Endpoints,nonzero,parts.2] using inEnds
  have rToL : r ⊆ l := by
    intro x hx
    have parts := lowerProper x (subR hx)
    have inEnds : x ∈ saganSundaram67Endpoints r := by simp [saganSundaram67Endpoints,hx]
    rw [← same] at inEnds
    have nonzero : x ≠ ∅ := Finset.nonempty_iff_ne_empty.mp parts.1
    simpa [saganSundaram67Endpoints,nonzero,parts.2] using inEnds
  exact Finset.Subset.antisymm lToR rToL
