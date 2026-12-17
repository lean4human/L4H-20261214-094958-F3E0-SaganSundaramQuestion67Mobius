import GapRefinements

open scoped BigOperators

private theorem translated_rank_gap_iff (start : ℕ) {s : Finset ℕ} {a b : ℕ} :
    (start+a,start+b) ∈ orderedRankGaps (s.image (start + ·)) ↔
      (a,b) ∈ orderedRankGaps s := by
  rw [orderedRankGaps_mem_iff, orderedRankGaps_mem_iff]
  have transMem (z : ℕ) : start+z ∈ s.image (start + ·) ↔ z ∈ s := by
    constructor
    · intro hz
      obtain ⟨y, hy, eq⟩ := Finset.mem_image.mp hz
      have h : y = z := by omega
      exact h ▸ hy
    · exact Finset.mem_image_of_mem _
  have existsBetween :
      (∃ c ∈ s.image (start + ·), start+a < c ∧ c < start+b) ↔
      ∃ d ∈ s, a < d ∧ d < b := by
    constructor
    · rintro ⟨c,hc,lo,hi⟩
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hc
      exact ⟨d,hd,by omega,by omega⟩
    · rintro ⟨d,hd,lo,hi⟩
      exact ⟨start+d,Finset.mem_image_of_mem _ hd,by omega,by omega⟩
  rw [transMem a, transMem b, existsBetween]
  simp

private theorem translated_rank_admissible_iff {q : ℕ} (start : ℕ) (s : Finset ℕ) :
    orderedRankGapsAdmissible q (s.image (start + ·)) ↔ orderedRankGapsAdmissible q s := by
  constructor
  · intro valid ⟨a,b⟩ hp
    have h := valid (start+a,start+b) ((translated_rank_gap_iff start).mpr hp)
    change q ∣ (start+b)-(start+a)-1 at h
    change q ∣ b-a-1
    simpa only [Nat.add_sub_add_left] using h
  · intro valid ⟨x,y⟩ hp
    have props := orderedRankGaps_mem_iff.mp hp
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp props.1
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp props.2.1
    have h := valid (a,b) ((translated_rank_gap_iff start).mp hp)
    change q ∣ (start+b)-(start+a)-1
    simpa only [Nat.add_sub_add_left] using h

noncomputable def localRankRefinementsEquiv (q a b : ℕ) (ordered : a ≤ b) :
    ↥(localRankRefinements q a b) ≃ ↥(rankCutChoices q (b-a)) := by
  let normalize (s : Finset ℕ) := s.image (· - a)
  let translate (s : Finset ℕ) := s.image (a + ·)
  have inverse (s : Finset ℕ) (lower : ∀ x ∈ s, a ≤ x) :
      translate (normalize s) = s := by
    dsimp [translate,normalize]
    rw [Finset.image_image]
    have agree : Set.EqOn ((a + ·) ∘ (· - a)) id (s : Set ℕ) := by
      intro x hx
      have := lower x hx
      simp only [Function.comp_apply,id]
      omega
    rw [Finset.image_congr agree,Finset.image_id]
  let forward (s : ↥(localRankRefinements q a b)) : ↥(rankCutChoices q (b-a)) := by
    have ⟨bounds, first, last, valid⟩ := localRankRefinements_mem.mp s.prop
    refine ⟨normalize s.val, rankCutChoices_mem.mpr ⟨?_,?_,?_,?_⟩⟩
    · exact Finset.mem_image.mpr ⟨a,first,by omega⟩
    · exact Finset.mem_image_of_mem _ last
    · intro x hx
      obtain ⟨idx, inS, rfl⟩ := Finset.mem_image.mp hx
      have h := bounds idx inS
      omega
    · apply (translated_rank_admissible_iff a _).mp
      change orderedRankGapsAdmissible q (translate (normalize s.val))
      rw [inverse _ (fun x hx => (bounds x hx).1)]
      exact valid
  let backward (s : ↥(rankCutChoices q (b-a))) : ↥(localRankRefinements q a b) := by
    have ⟨first,last,bounds,valid⟩ := rankCutChoices_mem.mp s.prop
    refine ⟨translate s.val, localRankRefinements_mem.mpr ⟨?_,?_,?_,?_⟩⟩
    · intro x hx
      obtain ⟨idx, inS, rfl⟩ := Finset.mem_image.mp hx
      have h := bounds idx inS
      omega
    · exact Finset.mem_image.mpr ⟨0,first,by omega⟩
    · exact Finset.mem_image.mpr ⟨b-a,last,by omega⟩
    · exact (translated_rank_admissible_iff a _).mpr valid
  refine ⟨forward,backward,?_ , ?_⟩
  · intro s
    apply Subtype.ext
    exact inverse _ (fun x hx => ((localRankRefinements_mem.mp s.prop).1 x hx).1)
  · intro s
    apply Subtype.ext
    change normalize (translate s.val) = s.val
    dsimp [normalize,translate]
    rw [Finset.image_image]
    simp [Function.comp_def]

theorem localRankRefinementsEquiv_card {q a b : ℕ} (ordered : a ≤ b)
    (s : ↥(localRankRefinements q a b)) :
    ((localRankRefinementsEquiv q a b ordered) s).val.card = s.val.card := by
  change (s.val.image (· - a)).card = s.val.card
  apply Finset.card_image_of_injOn
  intro x hx y hy eq
  have hx' := (localRankRefinements_mem.mp s.prop).1 x hx
  have hy' := (localRankRefinements_mem.mp s.prop).1 y hy
  change x-a = y-a at eq
  omega

theorem localRankRefinements_sum {q a b m : ℕ} (qPos : 0 < q) (ordered : a ≤ b)
    (width : b-a = q*m+1) :
    (∑ s ∈ localRankRefinements q a b, saganSundaram67Factor q ((s.card-2)/q)) =
      if m=0 then 1 else 0 := by
  classical
  have weight (s : ↥(localRankRefinements q a b)) :
      saganSundaram67Factor q ((s.val.card-2)/q) =
        saganSundaram67Factor q ((((localRankRefinementsEquiv q a b ordered) s).val.card-2)/q) := by
    rw [localRankRefinementsEquiv_card ordered]
  have sumSame := Fintype.sum_equiv (localRankRefinementsEquiv q a b ordered)
    (fun s => saganSundaram67Factor q ((s.val.card-2)/q))
    (fun s => saganSundaram67Factor q ((s.val.card-2)/q)) weight
  change (∑ s ∈ (localRankRefinements q a b).attach,
      saganSundaram67Factor q ((s.val.card-2)/q)) =
    (∑ s ∈ (rankCutChoices q (b-a)).attach, saganSundaram67Factor q ((s.val.card-2)/q)) at sumSame
  rw [Finset.sum_attach _ (fun s : Finset ℕ => saganSundaram67Factor q ((s.card-2)/q)),
    Finset.sum_attach _ (fun s : Finset ℕ => saganSundaram67Factor q ((s.card-2)/q))] at sumSame
  rw [sumSame,width]
  exact orderedRankGaps_single_interval_sum q m qPos

theorem orderedRankGaps_unit_iff_full {total : ℕ} {upper : Finset ℕ}
    (zero : 0 ∈ upper) (top : total ∈ upper) (bound : ∀ x ∈ upper, x ≤ total) :
    (∀ p ∈ orderedRankGaps upper, p.2-p.1 = 1) ↔ upper = Finset.range (total+1) := by
  constructor
  · intro h
    ext x
    constructor
    · exact fun hx => Finset.mem_range.mpr (Nat.lt_succ_of_le (bound x hx))
    · intro hx
      have xLe := Nat.le_of_lt_succ (Finset.mem_range.mp hx)
      by_contra xOut
      have xLo : x < total := lt_of_le_of_ne xLe (fun eq => xOut (eq.symm ▸ top))
      obtain ⟨p,hp,left,right⟩ := orderedRankGaps_cover_interior zero top xLo xOut
      have pOne := h p hp
      omega
  · rintro rfl ⟨a,b⟩ hp
    have ⟨_, hb, lt, empty⟩ := orderedRankGaps_mem_iff.mp hp
    have hi := Finset.mem_range.mp hb
    by_contra eq
    exact empty ⟨a+1,Finset.mem_range.mpr (by omega),by omega,by omega⟩

theorem rankIntermediateChoices_sum (q total : ℕ) (qPos : 0 < q) (upper : Finset ℕ)
    (zero : 0 ∈ upper) (top : total ∈ upper) (bound : ∀ x ∈ upper, x ≤ total)
    (valid : orderedRankGapsAdmissible q upper) :
    (∑ mid ∈ rankIntermediateChoices q total upper,
      ∏ p ∈ orderedRankGaps upper,
        saganSundaram67Factor q (((restrictRankInterval mid p).card-2)/q)) =
      if upper = Finset.range (total+1) then 1 else 0 := by
  classical
  let equiv := rankIntermediateChoicesEquiv q total upper zero top bound
  let f (p : ↥(orderedRankGaps upper)) (s : ↥(localRankRefinements q p.val.1 p.val.2)) :=
    saganSundaram67Factor q ((s.val.card-2)/q)
  have weighted : (∑ mid : ↥(rankIntermediateChoices q total upper),
      ∏ p : ↥(orderedRankGaps upper), saganSundaram67Factor q
        (((restrictRankInterval mid.val p.val).card-2)/q)) =
    (∑ pieces : (p : ↥(orderedRankGaps upper)) → ↥(localRankRefinements q p.val.1 p.val.2),
      ∏ p : ↥(orderedRankGaps upper), f p (pieces p)) :=
    Fintype.sum_equiv equiv _ _ (fun _ => Finset.prod_congr rfl (fun _ _ => rfl))
  rw [← Fintype.prod_sum] at weighted
  have localWeight (p : ↥(orderedRankGaps upper)) :
      (∑ s : ↥(localRankRefinements q p.val.1 p.val.2), f p s) =
        if p.val.2-p.val.1 = 1 then 1 else 0 := by
    rcases p with ⟨⟨a,b⟩, hp⟩
    have h := (orderedRankGaps_mem_iff.mp hp).2.2.1
    obtain ⟨m,eq⟩ := valid (a,b) hp
    change b-a-1 = q*m at eq
    have width : b-a = q*m+1 := by omega
    change (∑ s ∈ (localRankRefinements q a b).attach,
      saganSundaram67Factor q ((s.val.card-2)/q)) = if b-a = 1 then 1 else 0
    rw [Finset.sum_attach _ (fun s : Finset ℕ => saganSundaram67Factor q ((s.card-2)/q)),
      localRankRefinements_sum qPos h.le width, width]
    simp [qPos.ne']
  rw [Finset.prod_congr rfl (fun p _ => localWeight p)] at weighted
  have product :
      (∏ p : ↥(orderedRankGaps upper), if p.val.2-p.val.1 = 1 then (1 : ℤ) else 0) =
        if upper = Finset.range (total+1) then 1 else 0 := by
    by_cases full : upper = Finset.range (total+1)
    · rw [ite_eq_left full]
      apply Finset.prod_eq_one
      intro p _
      rw [ite_eq_left ((orderedRankGaps_unit_iff_full zero top bound).mpr full p.val p.prop)]
    · rw [ite_eq_right full]
      have exist : ∃ p : ↥(orderedRankGaps upper), p.val.2-p.val.1 ≠ 1 := by
        by_contra! h
        exact full ((orderedRankGaps_unit_iff_full zero top bound).mp (fun p hp => h ⟨p,hp⟩))
      obtain ⟨p,pGap⟩ := exist
      apply Finset.prod_eq_zero (Finset.mem_univ p)
      rw [ite_eq_right pGap]
  rw [product] at weighted
  have prodEq (mid : Finset ℕ) :
      (∏ p : ↥(orderedRankGaps upper), saganSundaram67Factor q
        (((restrictRankInterval mid p.val).card-2)/q)) =
        ∏ p ∈ orderedRankGaps upper, saganSundaram67Factor q
          (((restrictRankInterval mid p).card-2)/q) :=
    Finset.prod_attach _ (fun p => saganSundaram67Factor q (((restrictRankInterval mid p).card-2)/q))
  simp_rw [prodEq] at weighted
  change (∑ mid ∈ (rankIntermediateChoices q total upper).attach,
      ∏ p ∈ orderedRankGaps upper, saganSundaram67Factor q (((restrictRankInterval mid.val p).card-2)/q)) = _
    at weighted
  rw [Finset.sum_attach _ (fun mid : Finset ℕ =>
    ∏ p ∈ orderedRankGaps upper, saganSundaram67Factor q (((restrictRankInterval mid p).card-2)/q))]
    at weighted
  exact weighted
