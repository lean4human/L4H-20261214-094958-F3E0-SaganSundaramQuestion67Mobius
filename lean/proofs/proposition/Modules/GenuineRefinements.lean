import NaturalCutRanks

open scoped BigOperators

noncomputable def genuineRefinementChoices {n : ℕ} (d r : ℕ)
    (lower upper : Finset (Finset (Fin n))) : Finset (Finset (Finset (Fin n))) := by
  classical
  exact lower.powerset.filter fun mid => upper ⊆ mid ∧ saganSundaram67Valid d r n mid

theorem genuineRefinementChoices_mem {d r n : ℕ} {lower upper mid : Finset (Finset (Fin n))} :
    mid ∈ genuineRefinementChoices d r lower upper ↔
      mid ⊆ lower ∧ upper ⊆ mid ∧ saganSundaram67Valid d r n mid := by
  classical
  unfold genuineRefinementChoices
  rw [Finset.mem_filter,Finset.mem_powerset]

theorem midpoint_subset_of_endpoint_subset {n : ℕ} {lower upper : Finset (Finset (Fin n))}
    (proper : ∀ x ∈ lower, x.Nonempty ∧ x ≠ Finset.univ)
    (incl : saganSundaram67Endpoints lower ⊆ saganSundaram67Endpoints upper) :
    lower ⊆ upper := by
  intro x hx
  have nonzero : x ≠ ∅ := Finset.nonempty_iff_ne_empty.mp (proper x hx).1
  have notFull := (proper x hx).2
  have xIn : x ∈ saganSundaram67Endpoints lower := by simp [saganSundaram67Endpoints,hx]
  simpa [saganSundaram67Endpoints, nonzero, notFull] using incl xIn

theorem OrderedCutEnumeration.naturalRanks_endpoints {n : ℕ} {lower mid : Finset (Finset (Fin n))}
    (enum : OrderedCutEnumeration (saganSundaram67Endpoints lower))
    {t : ℕ} (eq : (saganSundaram67Endpoints lower).card = t+1) :
    0 ∈ enum.naturalRanks (saganSundaram67Endpoints mid) ∧
      t ∈ enum.naturalRanks (saganSundaram67Endpoints mid) := by
  have bounds := enum.min_max (by simp [saganSundaram67Endpoints])
    (by simp [saganSundaram67Endpoints]) eq
  let i : Fin (saganSundaram67Endpoints lower).card := ⟨0, by omega⟩
  let j : Fin (saganSundaram67Endpoints lower).card := ⟨t, by omega⟩
  have left : (enum.lookup i).val = ∅ := bounds.1
  have right : (enum.lookup j).val = Finset.univ := bounds.2
  have emptyIn : ∅ ∈ saganSundaram67Endpoints mid := by simp [saganSundaram67Endpoints]
  have univIn : Finset.univ ∈ saganSundaram67Endpoints mid := by simp [saganSundaram67Endpoints]
  exact ⟨(enum.naturalRanks_mem i).mpr (left ▸ emptyIn),
    (enum.naturalRanks_mem j).mpr (right ▸ univIn)⟩

private def liftNaturalRanks {n : ℕ} {ends : Finset (Finset (Fin n))}
    (enum : OrderedCutEnumeration ends) (ranks : Finset ℕ) :=
  ((Finset.univ : Finset (Fin ends.card)).filter fun i => i.val ∈ ranks).image
    (fun i => (enum.lookup i).val)

private theorem naturalRanks_liftNaturalRanks {n : ℕ} {ends : Finset (Finset (Fin n))}
    (enum : OrderedCutEnumeration ends) (ranks : Finset ℕ) (bound : ∀ k ∈ ranks, k < ends.card) :
    enum.naturalRanks (liftNaturalRanks enum ranks) = ranks := by
  unfold OrderedCutEnumeration.naturalRanks liftNaturalRanks
  rw [enum.selectedRanks_image_inverse]
  ext k
  constructor
  · intro hk
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hk
    exact (Finset.mem_filter.mp hi).2
  · intro hk
    exact Finset.mem_map.mpr ⟨⟨k,bound k hk⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩,rfl⟩

private theorem liftNaturalRanks_subset {n : ℕ} {ends : Finset (Finset (Fin n))}
    (enum : OrderedCutEnumeration ends) (ranks : Finset ℕ) : liftNaturalRanks enum ranks ⊆ ends := by
  intro c hc
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hc
  exact (enum.lookup i).prop

noncomputable def genuineRefinementChoicesEquiv {d r n : ℕ} (residue : r < d)
    {lower upper : Finset (Finset (Fin n))}
    (lowerValid : saganSundaram67Valid d r n lower) (upperValid : saganSundaram67Valid d r n upper)
    (upperSubset : upper ⊆ lower) (enum : OrderedCutEnumeration (saganSundaram67Endpoints lower))
    {t : ℕ} (eq : (saganSundaram67Endpoints lower).card = t+1) :
    ↥(genuineRefinementChoices d r lower upper) ≃
      ↥(rankIntermediateChoices (d/Nat.gcd d r) t (enum.naturalRanks (saganSundaram67Endpoints upper))) := by
  classical
  let target := rankIntermediateChoices (d/Nat.gcd d r) t
    (enum.naturalRanks (saganSundaram67Endpoints upper))
  let forward (mid : ↥(genuineRefinementChoices d r lower upper)) : ↥target := by
    obtain ⟨sub,above,valid⟩ := genuineRefinementChoices_mem.mp mid.prop
    let selected := enum.naturalRanks (saganSundaram67Endpoints mid.val)
    have bounded : ∀ k ∈ selected, k ≤ t := by
      intro k hk
      have := enum.naturalRanks_bound hk
      omega
    have upperSub := enum.naturalRanks_mono (orderedCut_endpoints_subset above)
    have admissible := (intermediateCut_valid_iff_natural_admissible lowerValid residue sub enum).mp valid
    exact ⟨selected,rankIntermediateChoices_mem.mpr ⟨bounded,upperSub,admissible⟩⟩
  refine Equiv.ofBijective forward ⟨?_,?_⟩
  · intro x y same
    have natEq : enum.naturalRanks (saganSundaram67Endpoints x.val) =
        enum.naturalRanks (saganSundaram67Endpoints y.val) := congrArg Subtype.val same
    have xSub := (genuineRefinementChoices_mem.mp x.prop).1
    have ySub := (genuineRefinementChoices_mem.mp y.prop).1
    have endsSame := Finset.Subset.antisymm
      ((enum.naturalRanks_subset_iff (orderedCut_endpoints_subset xSub)).mp natEq.le)
      ((enum.naturalRanks_subset_iff (orderedCut_endpoints_subset ySub)).mp natEq.ge)
    exact Subtype.ext (rank_family_restore_endpoints_unique lowerValid.2.1 xSub ySub endsSame)
  · intro nat
    have ⟨bound,upperSub,admissible⟩ := rankIntermediateChoices_mem.mp nat.prop
    have actualBound : ∀ k ∈ nat.val, k < (saganSundaram67Endpoints lower).card := by
      intro k hk
      have := bound k hk
      omega
    let lifted := liftNaturalRanks enum nat.val
    have natEq : enum.naturalRanks lifted = nat.val := naturalRanks_liftNaturalRanks enum _ actualBound
    have endpoints := enum.naturalRanks_endpoints (mid := upper) eq
    have zero : 0 ∈ nat.val := upperSub endpoints.1
    have top : t ∈ nat.val := upperSub endpoints.2
    let i : Fin (saganSundaram67Endpoints lower).card := ⟨0,by omega⟩
    let j : Fin (saganSundaram67Endpoints lower).card := ⟨t,by omega⟩
    have bounds := enum.min_max (by simp [saganSundaram67Endpoints])
      (by simp [saganSundaram67Endpoints]) eq
    have zeroLifted : ∅ ∈ lifted := by
      have has : i.val ∈ enum.naturalRanks lifted := natEq.symm ▸ zero
      have liftHas := (enum.naturalRanks_mem i).mp has
      exact bounds.1 ▸ liftHas
    have topLifted : Finset.univ ∈ lifted := by
      have has : j.val ∈ enum.naturalRanks lifted := natEq.symm ▸ top
      have liftHas := (enum.naturalRanks_mem j).mp has
      exact bounds.2 ▸ liftHas
    obtain ⟨mid, sub, enEq⟩ :=
      rank_family_restore_endpoints (liftNaturalRanks_subset enum nat.val) zeroLifted topLifted
    have ranksEq : enum.naturalRanks (saganSundaram67Endpoints mid) = nat.val := by
      rw [enEq,natEq]
    have upperIn : upper ⊆ mid := by
      apply midpoint_subset_of_endpoint_subset upperValid.2.1
      apply (enum.naturalRanks_subset_iff (orderedCut_endpoints_subset upperSubset)).mp
      rw [ranksEq]
      exact upperSub
    have valid := (intermediateCut_valid_iff_natural_admissible lowerValid residue sub enum).mpr
      (ranksEq.symm ▸ admissible)
    exact ⟨⟨mid,genuineRefinementChoices_mem.mpr ⟨sub,upperIn,valid⟩⟩,Subtype.ext ranksEq⟩
