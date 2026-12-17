import LocalBlockWeights

private theorem cut_le_of_card_le {n : ℕ} {a b : Finset (Fin n)}
    (comp : a ⊆ b ∨ b ⊆ a) (card : a.card ≤ b.card) : a ⊆ b := by
  rcases comp with h | h
  · exact h
  · exact (Finset.eq_of_subset_of_card_le h card).ge

private theorem cut_rank_gap_lift {n : ℕ} {upper : Finset (Finset (Fin n))}
    (chain : cutChain upper) {p : ℕ × ℕ}
    (hp : p ∈ orderedRankGaps (upper.image Finset.card)) :
    ∃ q ∈ cutGapsOn upper, q.1.card = p.1 ∧ q.2.card = p.2 := by
  obtain ⟨aIn,bIn,less,none⟩ := orderedRankGaps_mem_iff.mp hp
  obtain ⟨a,ha,ea⟩ := Finset.mem_image.mp aIn
  obtain ⟨b,hb,eb⟩ := Finset.mem_image.mp bIn
  have ab : a.card < b.card := by simpa only [ea,eb] using less
  refine ⟨(a,b),cutGapsOn_mem.mpr ⟨ha,hb,?_,?_⟩,ea,eb⟩
  · exact lt_of_le_of_ne (cut_le_of_card_le (chain a ha b hb) ab.le)
      (fun eq => ab.ne (congrArg Finset.card eq))
  · rintro ⟨c,hc,ac,cb⟩
    exact none ⟨c.card, Finset.mem_image_of_mem _ hc,
      ea ▸ Finset.card_lt_card ac, eb ▸ Finset.card_lt_card cb⟩

theorem blockGap_cover_cut {n : ℕ} {upper : Finset (Finset (Fin n))}
    (chain : cutChain upper) (zero : ∅ ∈ upper) (full : Finset.univ ∈ upper)
    {x : Finset (Fin n)} (comp : ∀ a ∈ upper, a ⊆ x ∨ x ⊆ a)
    (outside : x ∉ upper) :
    ∃ q ∈ cutGapsOn upper, q.1 ⊂ x ∧ x ⊂ q.2 := by
  have bottom : 0 ∈ upper.image Finset.card := Finset.mem_image.mpr ⟨∅,zero,rfl⟩
  have top : n ∈ upper.image Finset.card := by
    exact Finset.mem_image.mpr ⟨Finset.univ,full,by simp⟩
  have neq : x ≠ Finset.univ := fun eq => outside (eq.symm ▸ full)
  have less : x.card < n := by simpa using (Finset.card_lt_iff_ne_univ x).mpr neq
  have absent : x.card ∉ upper.image Finset.card := by
    rintro h
    obtain ⟨u,hu,eq⟩ := Finset.mem_image.mp h
    exact outside ((Finset.Subset.antisymm (cut_le_of_card_le (comp u hu) eq.le)
      (cut_le_of_card_le (comp u hu).symm eq.ge)) ▸ hu)
  obtain ⟨p,hp,left,right⟩ := orderedRankGaps_cover_interior bottom top less absent
  obtain ⟨⟨a,b⟩,hq,eqA,eqB⟩ := cut_rank_gap_lift chain hp
  obtain ⟨ha,hb,_,_⟩ := cutGapsOn_mem.mp hq
  have left' : a.card < x.card := eqA ▸ left
  have right' : x.card < b.card := eqB ▸ right
  exact ⟨(a,b),hq,
    lt_of_le_of_ne (cut_le_of_card_le (comp a ha) left'.le) (fun h => left'.ne (congrArg Finset.card h)),
    lt_of_le_of_ne (cut_le_of_card_le (comp b hb).symm right'.le) (fun h => right'.ne (congrArg Finset.card h))⟩

theorem blockGap_cover_interval {n : ℕ} {upper middle : Finset (Finset (Fin n))}
    (chain : cutChain middle) (sub : upper ⊆ middle)
    (zero : ∅ ∈ upper) (full : Finset.univ ∈ upper)
    {x y : Finset (Fin n)} (hp : (x,y) ∈ cutGapsOn middle) :
    ∃ q ∈ cutGapsOn upper, q.1 ⊆ x ∧ y ⊆ q.2 := by
  obtain ⟨hx,hy,xy,noInside⟩ := cutGapsOn_mem.mp hp
  have bottom : 0 ∈ upper.image Finset.card := Finset.mem_image.mpr ⟨∅,zero,rfl⟩
  have top : n ∈ upper.image Finset.card := Finset.mem_image.mpr ⟨Finset.univ,full,by simp⟩
  have noRank : ¬ ∃ c ∈ upper.image Finset.card, x.card < c ∧ c < y.card := by
    rintro ⟨rank,h,lo,hi⟩
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp h
    exact noInside ⟨c,sub hc,
      lt_of_le_of_ne (cut_le_of_card_le (chain x hx c (sub hc)) lo.le)
        (fun h => lo.ne (congrArg Finset.card h)),
      lt_of_le_of_ne (cut_le_of_card_le (chain c (sub hc) y hy) hi.le)
        (fun h => hi.ne (congrArg Finset.card h))⟩
  obtain ⟨p,hp',lo,hi⟩ := orderedRankGaps_cover_interval bottom top (Finset.card_lt_card xy)
    (by simpa using Finset.card_le_univ y) noRank
  have upperChain : cutChain upper := fun _ ha _ hb => chain _ (sub ha) _ (sub hb)
  obtain ⟨⟨a,b⟩,gap,ea,eb⟩ := cut_rank_gap_lift upperChain hp'
  obtain ⟨ha,hb,_,_⟩ := cutGapsOn_mem.mp gap
  exact ⟨(a,b),gap,cut_le_of_card_le (chain a (sub ha) x hx) (ea ▸ lo),
    cut_le_of_card_le (chain y hy b (sub hb)) (eb ▸ hi)⟩

theorem blockGap_order {n : ℕ} {upper : Finset (Finset (Fin n))}
    (chain : cutChain upper) {p q : Finset (Fin n) × Finset (Fin n)}
    (hp : p ∈ cutGapsOn upper) (hq : q ∈ cutGapsOn upper) :
    p = q ∨ p.2 ⊆ q.1 ∨ q.2 ⊆ p.1 := by
  rcases p with ⟨a,b⟩
  rcases q with ⟨c,d⟩
  obtain ⟨ha,hb,ab,gapAB⟩ := cutGapsOn_mem.mp hp
  obtain ⟨hc,hd,cd,gapCD⟩ := cutGapsOn_mem.mp hq
  have trich {u v : Finset (Fin n)} (hu : u ∈ upper) (hv : v ∈ upper) :
      u ⊂ v ∨ u = v ∨ v ⊂ u := by
    rcases chain u hu v hv with h | h
    · exact (lt_or_eq_of_le h).imp_right Or.inl
    · rcases lt_or_eq_of_le h with strict | eq
      · exact Or.inr (Or.inr strict)
      · exact Or.inr (Or.inl eq.symm)
  rcases trich ha hc with ac | rfl | ca
  · right
    rcases chain b hb c hc with h | h
    · exact Or.inl h
    · rcases lt_or_eq_of_le h with strict | eq
      · exact (gapAB ⟨c,hc,ac,strict⟩).elim
      · exact Or.inl eq.ge
  · rcases trich hb hd with bd | rfl | db
    · exact (gapCD ⟨b,hb,ab,bd⟩).elim
    · exact Or.inl rfl
    · exact (gapAB ⟨d,hd,cd,db⟩).elim
  · right
    rcases chain d hd a ha with h | h
    · exact Or.inr h
    · rcases lt_or_eq_of_le h with strict | eq
      · exact (gapCD ⟨a,ha,ca,strict⟩).elim
      · exact Or.inr eq.ge
