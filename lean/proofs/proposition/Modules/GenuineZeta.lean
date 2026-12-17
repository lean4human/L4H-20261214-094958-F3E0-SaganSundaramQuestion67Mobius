import GenuineWeights

open scoped BigOperators

abbrev GenuineOrderedCut (d r n : ℕ) :=
  {cuts : OrderDual (Finset (Finset (Fin n))) // saganSundaram67Valid d r n cuts}

private theorem genuine_le_genuine {d r n : ℕ} {a b : GenuineOrderedCut d r n} :
    ((a : SaganSundaram67Poset d r n) ≤ (b : SaganSundaram67Poset d r n)) ↔
      OrderDual.ofDual b.val ⊆ OrderDual.ofDual a.val := by
  rw [WithBot.coe_le_coe]
  rfl

noncomputable def orderedCutZetaInterval {d r n : ℕ} (x z : SaganSundaram67Poset d r n) :
    Finset (SaganSundaram67Poset d r n) := by
  classical
  exact Finset.univ.filter fun y => x ≤ y ∧ y ≤ z

theorem genOrderedCut_zeta {d r n : ℕ} (residue : r < d)
    {lower upper : GenuineOrderedCut d r n} (order : OrderDual.ofDual upper.val ⊆ OrderDual.ofDual lower.val) :
    (∑ y ∈ orderedCutZetaInterval (lower : SaganSundaram67Poset d r n) upper,
        saganSundaram67Formula y upper) =
      @ite ℤ (lower = upper) (Classical.propDecidable _) 1 0 := by
  classical
  let choices := genuineRefinementChoices d r lower.val upper.val
  let yOf (c : Finset (Finset (Fin n))) (hc : c ∈ choices) : SaganSundaram67Poset d r n :=
    some ⟨c,(genuineRefinementChoices_mem.mp hc).2.2⟩
  let actual := orderedCutZetaInterval (lower : SaganSundaram67Poset d r n) upper
  let q := d / Nat.gcd d r
  have aggregate : (∑ c ∈ choices, genuineIntervalWeight q c upper.val) =
      ∑ y ∈ actual, saganSundaram67Formula y (upper : SaganSundaram67Poset d r n) := by
    refine Finset.sum_bij yOf ?_ ?_ ?_ ?_
    · intro c hc
      have info := genuineRefinementChoices_mem.mp hc
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,genuine_le_genuine.mpr info.1,
        genuine_le_genuine.mpr info.2.1⟩
    · intro c hc c' hc' equal
      exact congrArg Subtype.val (Option.some.inj equal)
    · intro y hy
      have info := (Finset.mem_filter.mp hy).2
      cases y with
      | none =>
        have bad : (lower : WithBot (GenuineOrderedCut d r n)) ≤ ⊥ := info.1
        exact (WithBot.not_coe_le_bot _ bad).elim
      | some z =>
        have hc := genuineRefinementChoices_mem.mpr
          ⟨genuine_le_genuine.mp info.1,genuine_le_genuine.mp info.2,z.prop⟩
        exact ⟨z.val,hc,by
          change some (⟨z.val, _⟩ : GenuineOrderedCut d r n) = some z
          exact congrArg some (Subtype.ext rfl)⟩
    · intro c hc
      have yes : yOf c hc ≤ (upper : SaganSundaram67Poset d r n) :=
        genuine_le_genuine.mpr (genuineRefinementChoices_mem.mp hc).2.1
      unfold saganSundaram67Formula
      rw [ite_eq_left yes]
      rfl
  change (∑ y ∈ actual, saganSundaram67Formula y (upper : SaganSundaram67Poset d r n)) = _
  rw [← aggregate, genuineRefinementChoices_sum residue lower.prop upper.prop order]
  by_cases h : lower = upper
  · rw [ite_eq_left h]
    apply ite_eq_left
    exact congrArg (fun x : GenuineOrderedCut d r n => OrderDual.ofDual x.val) h
  · rw [ite_eq_right h]
    apply ite_eq_right
    intro eq
    exact h (Subtype.ext eq)
