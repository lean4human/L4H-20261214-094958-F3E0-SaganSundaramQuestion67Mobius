import RankGapDecomposition

open scoped BigOperators

noncomputable def rankCutChoices (q total : ℕ) : Finset (Finset ℕ) := by
  classical
  exact (Finset.range (total+1)).powerset.filter fun s =>
    0 ∈ s ∧ total ∈ s ∧ orderedRankGapsAdmissible q s

theorem rankCutChoices_mem {q total : ℕ} {s : Finset ℕ} :
    s ∈ rankCutChoices q total ↔ 0 ∈ s ∧ total ∈ s ∧
      (∀ z ∈ s, z ≤ total) ∧ orderedRankGapsAdmissible q s := by
  classical
  unfold rankCutChoices
  rw [Finset.mem_filter, Finset.mem_powerset]
  constructor
  · rintro ⟨bound, h0, ht, adm⟩
    exact ⟨h0, ht, fun z hz => Nat.le_of_lt_succ (Finset.mem_range.mp (bound hz)), adm⟩
  · rintro ⟨h0, ht, bound, adm⟩
    exact ⟨fun z hz => Finset.mem_range.mpr (Nat.lt_succ_of_le (bound z hz)), h0, ht, adm⟩

private theorem fussRankCutFamily_iff {q total t : ℕ} {s : Finset ℕ} :
    (s.card = t+1 ∧ s ∈ rankCutChoices q total) ↔
    (s.card = t+1 ∧ 0 ∈ s ∧ total ∈ s ∧ (∀ z ∈ s, z ≤ total) ∧
      ∀ a ∈ s, ∀ b ∈ s, a < b → (¬ ∃ c ∈ s, a < c ∧ c < b) → q ∣ b-a-1) := by
  rw [rankCutChoices_mem]
  constructor
  · rintro ⟨card, z, endRank, bound, adm⟩
    exact ⟨card,z,endRank,bound,fun a ha b hb ordered next =>
      adm (a,b) (orderedRankGaps_mem_iff.mpr ⟨ha,hb,ordered,next⟩)⟩
  · rintro ⟨card,z,endRank,bound,adm⟩
    refine ⟨card,z,endRank,bound,?_⟩
    intro p hp
    rcases p with ⟨a,b⟩
    obtain ⟨ha,hb,hlt,hn⟩ := orderedRankGaps_mem_iff.mp hp
    exact adm a ha b hb hlt hn

private def rankCutChoiceIndex (q : ℕ) (s : Finset ℕ) : ℕ := (s.card-2)/q

private theorem rankCutChoice_card {q m : ℕ} (qPos : 0 < q)
    {s : Finset ℕ} (valid : s ∈ rankCutChoices q (q*m+1)) :
    ∃ k ≤ m, s.card = q*k+2 ∧ rankCutChoiceIndex q s = k := by
  have two : 1 < s.card := by
    have rules := rankCutChoices_mem.mp valid
    exact Finset.one_lt_card.mpr ⟨0,rules.1,q*m+1,rules.2.1,by omega⟩
  let t := s.card-1
  have ht : s.card = t+1 := by dsimp [t]; omega
  let explicitChoice : fussRankCutFamily q (q*m+1) t :=
    ⟨s,fussRankCutFamily_iff.mp ⟨ht,valid⟩⟩
  have tPos : 0 < t := by dsimp [t]; omega
  obtain ⟨k,hk,eq⟩ := fussRankSubdivisions_count_parameters qPos tPos
    ((fussRankSubdivisionsEquivCutFamily q (q*m+1) t).symm explicitChoice)
  have cardEq : s.card = q*k+2 := by omega
  refine ⟨k,hk,cardEq,?_⟩
  unfold rankCutChoiceIndex
  rw [cardEq, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ qPos]

private theorem rankCutChoiceFiber_card {q m k : ℕ} (qPos : 0 < q) (hk : k ≤ m) :
    ((rankCutChoices q (q*m+1)).filter (fun s => rankCutChoiceIndex q s = k)).card =
      (m+(q-1)*k).choose (q*k) := by
  classical
  let fiber := (rankCutChoices q (q*m+1)).filter (fun s => rankCutChoiceIndex q s = k)
  have same (s : Finset ℕ) : s ∈ fiber ↔ s.card = q*k+2 ∧ s ∈ rankCutChoices q (q*m+1) := by
    constructor
    · intro hs
      obtain ⟨valid, idx⟩ := Finset.mem_filter.mp hs
      obtain ⟨i,_,cardEq,iIdx⟩ := rankCutChoice_card qPos valid
      have sameIdx := iIdx.symm.trans idx
      exact ⟨sameIdx ▸ cardEq, valid⟩
    · rintro ⟨cardEq,valid⟩
      refine Finset.mem_filter.mpr ⟨valid,?_⟩
      rw [rankCutChoiceIndex,cardEq,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ qPos]
  let equivalence : fiber ≃ fussRankCutFamily q (q*m+1) (q*k+1) :=
    ⟨fun s => ⟨s.val, fussRankCutFamily_iff.mp ((same s.val).mp s.prop)⟩,
     fun s => ⟨s.val, (same s.val).mpr (fussRankCutFamily_iff.mpr s.prop)⟩,
     fun s => Subtype.ext rfl, fun s => Subtype.ext rfl⟩
  have cards := Nat.card_congr equivalence
  rw [Nat.card_eq_fintype_card, Fintype.card_coe, fuss_rank_cut_families_count q m k qPos hk] at cards
  exact cards

theorem orderedRankGaps_single_interval_sum (q m : ℕ) (qPos : 0 < q) :
    (∑ s ∈ rankCutChoices q (q*m+1), saganSundaram67Factor q ((s.card-2)/q)) =
      if m=0 then 1 else 0 := by
  classical
  have maps : ∀ s ∈ rankCutChoices q (q*m+1), rankCutChoiceIndex q s ∈ Finset.range (m+1) := by
    intro s hs
    obtain ⟨k, hk, _, idx⟩ := rankCutChoice_card qPos hs
    exact Finset.mem_range.mpr (idx.symm ▸ Nat.lt_succ_of_le hk)
  change (∑ s ∈ rankCutChoices q (q*m+1), saganSundaram67Factor q (rankCutChoiceIndex q s)) = _
  rw [← Finset.sum_fiberwise_of_maps_to maps]
  rw [← fuss_interval_cancellation q m qPos]
  apply Finset.sum_congr rfl
  intro k hk
  have pointwise s (hs : s ∈ (rankCutChoices q (q*m+1)).filter
      (fun s => rankCutChoiceIndex q s = k)) :
      saganSundaram67Factor q (rankCutChoiceIndex q s) = saganSundaram67Factor q k := by
    rw [(Finset.mem_filter.mp hs).2]
  rw [Finset.sum_congr rfl pointwise, Finset.sum_const, nsmul_eq_mul,
    rankCutChoiceFiber_card qPos (Nat.le_of_lt_succ (Finset.mem_range.mp hk))]
