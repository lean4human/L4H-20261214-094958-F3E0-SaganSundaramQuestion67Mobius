import OrderedCutChains

def fussRankCutFamily (q total t : ℕ) :=
  {s : Finset ℕ // s.card = t+1 ∧ 0 ∈ s ∧ total ∈ s ∧
    (∀ k ∈ s, k ≤ total) ∧
    ∀ a ∈ s, ∀ b ∈ s, a < b → (¬ ∃ c ∈ s, a < c ∧ c < b) → q ∣ b-a-1}

private theorem rankSubdivisions_strictMono {q total t : ℕ} (r : fussRankSubdivisions q total t) :
    StrictMono r.val := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  obtain ⟨a,h⟩ := r.prop.2.2 i
  omega

noncomputable def fussRankSubdivisionsEquivCutFamily (q total t : ℕ) :
    fussRankSubdivisions q total t ≃ fussRankCutFamily q total t := by
  let toFamily (r : fussRankSubdivisions q total t) : fussRankCutFamily q total t := by
    let s := Finset.univ.image r.val
    have rankOrder := rankSubdivisions_strictMono r
    have sumSize : s.card = t+1 := by
      dsimp [s]
      rw [Finset.card_image_of_injective _ rankOrder.injective, Finset.card_univ, Fintype.card_fin]
    have zeroIn : 0 ∈ s := Finset.mem_image.mpr ⟨0, Finset.mem_univ _, r.prop.1⟩
    have endIn : total ∈ s :=
      Finset.mem_image.mpr ⟨Fin.last t, Finset.mem_univ _, r.prop.2.1⟩
    have bounded : ∀ k ∈ s, k ≤ total := by
      intro k mk
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp mk
      exact (rankOrder.monotone (Fin.le_last i)).trans_eq r.prop.2.1
    refine ⟨s, sumSize, zeroIn, endIn, bounded, ?_⟩
    intro a ha b hb lt gap
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb
    have iBefore : i.val < j.val := rankOrder.lt_iff_lt.mp lt
    have consecutive : j.val = i.val+1 := by
      by_contra notNext
      let cut : Fin (t+1) := ⟨i.val+1, by have := j.isLt; omega⟩
      have before : i < cut := by change i.val < i.val+1; omega
      have after : cut < j := by change i.val+1 < j.val; omega
      exact gap ⟨r.val cut, Finset.mem_image_of_mem _ (Finset.mem_univ _),
        rankOrder before, rankOrder after⟩
    let k : Fin t := ⟨i.val, by have := j.isLt; omega⟩
    have lEq : k.castSucc = i := Fin.ext rfl
    have rEq : k.succ = j := Fin.ext consecutive.symm
    obtain ⟨a, h⟩ := r.prop.2.2 k
    rw [lEq, rEq] at h
    exact ⟨a, by omega⟩
  let toRanks (s : fussRankCutFamily q total t) : fussRankSubdivisions q total t := by
    let r := s.val.orderEmbOfFin s.prop.1
    have all : ∀ i : Fin (t+1), r i ∈ s.val := s.val.orderEmbOfFin_mem s.prop.1
    have surj : ∀ x ∈ s.val, ∃ i, r i = x := by
      intro x hx
      have range := s.val.range_orderEmbOfFin s.prop.1
      exact Set.mem_range.mp (range.symm ▸ hx)
    have zero : r 0 = 0 := by
      obtain ⟨i, eq⟩ := surj 0 s.prop.2.1
      exact Nat.eq_zero_of_le_zero ((r.monotone (Fin.zero_le i)).trans_eq eq)
    have full : r (Fin.last t) = total := by
      obtain ⟨i, eq⟩ := surj total s.prop.2.2.1
      exact le_antisymm (s.prop.2.2.2.1 _ (all _)) (eq ▸ r.monotone (Fin.le_last i))
    refine ⟨r, zero, full, ?_⟩
    intro i
    have ordered := r.strictMono (Fin.castSucc_lt_succ (i := i))
    have consecutive : ¬ ∃ c ∈ s.val, r i.castSucc < c ∧ c < r i.succ := by
      rintro ⟨c, inS, less, more⟩
      obtain ⟨j, rfl⟩ := surj c inS
      have l : i.val < j.val := r.strictMono.lt_iff_lt.mp less
      have r : j.val < i.val+1 := r.strictMono.lt_iff_lt.mp more
      omega
    obtain ⟨a, equation⟩ := s.prop.2.2.2.2 _ (all _) _ (all _) ordered consecutive
    exact ⟨a, by omega⟩
  refine ⟨toFamily, toRanks, ?_, ?_⟩
  · intro r
    apply Subtype.ext
    change (((Finset.univ.image r.val).orderEmbOfFin _) : Fin (t+1) → ℕ) = r.val
    symm
    exact Finset.orderEmbOfFin_unique _ (fun i => Finset.mem_image_of_mem _ (Finset.mem_univ _))
      (rankSubdivisions_strictMono r)
  · intro s
    apply Subtype.ext
    change Finset.image (s.val.orderEmbOfFin s.prop.1) Finset.univ = s.val
    exact Finset.image_orderEmbOfFin_univ _ _

theorem fuss_rank_cut_families_count (q m k : ℕ) (hq : 0 < q) (hk : k ≤ m) :
    Nat.card (fussRankCutFamily q (q*m+1) (q*k+1)) = (m+(q-1)*k).choose (q*k) :=
  (Nat.card_congr (fussRankSubdivisionsEquivCutFamily q (q*m+1) (q*k+1))).symm.trans
    (fuss_rank_subdivision_count q m k hq hk)
