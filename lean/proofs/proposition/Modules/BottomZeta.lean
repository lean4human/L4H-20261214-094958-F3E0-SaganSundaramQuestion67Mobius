import BottomRefinementSum

open scoped BigOperators

theorem genuine_coarsens_iff {d r n : ℕ} {a b : GenuineOrderedCut d r n} :
    ((a : SaganSundaram67Poset d r n) ≤ (b : SaganSundaram67Poset d r n)) ↔
      OrderDual.ofDual b.val ⊆ OrderDual.ofDual a.val := by
  rw [WithBot.coe_le_coe]
  rfl

theorem botOrderedCut_zeta {d r n : ℕ} (upper : GenuineOrderedCut d r n) :
    (∑ y ∈ orderedCutZetaInterval ⊥ (upper : SaganSundaram67Poset d r n),
      saganSundaram67Formula y upper) = 0 := by
  classical
  let actual := orderedCutZetaInterval ⊥ (upper : SaganSundaram67Poset d r n)
  let choices := bottomRefinementChoices d r upper.val
  let q := d / Nat.gcd d r
  let yOf (c : Finset (Finset (Fin n))) (hc : c ∈ choices) : SaganSundaram67Poset d r n :=
    some ⟨c, (bottomRefinementChoices_mem.mp hc).2⟩
  have aggregate : (∑ c ∈ choices, genuineIntervalWeight q c upper.val) =
      ∑ y ∈ actual.erase ⊥, saganSundaram67Formula y (upper : SaganSundaram67Poset d r n) := by
    refine Finset.sum_bij yOf ?_ ?_ ?_ ?_
    · intro c hc
      apply Finset.mem_erase.mpr
      exact ⟨WithBot.coe_ne_bot, Finset.mem_filter.mpr ⟨Finset.mem_univ _,bot_le,
        genuine_coarsens_iff.mpr (bottomRefinementChoices_mem.mp hc).1⟩⟩
    · intro c hc c' hc' equal
      exact congrArg Subtype.val (Option.some.inj equal)
    · intro y hy
      obtain ⟨notBot,inside⟩ := Finset.mem_erase.mp hy
      cases y with
      | none => exact (notBot rfl).elim
      | some z =>
        have inc := genuine_coarsens_iff.mp (Finset.mem_filter.mp inside).2.2
        exact ⟨z.val, bottomRefinementChoices_mem.mpr ⟨inc,z.prop⟩,rfl⟩
    · intro c hc
      have order : yOf c hc ≤ (upper : SaganSundaram67Poset d r n) :=
        genuine_coarsens_iff.mpr (bottomRefinementChoices_mem.mp hc).1
      unfold saganSundaram67Formula
      rw [ite_eq_left order]
      rfl
  have bottomIn : (⊥ : SaganSundaram67Poset d r n) ∈ actual :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, bot_le⟩
  have bottomForm : saganSundaram67Formula (⊥ : SaganSundaram67Poset d r n) upper =
      -(∏ p ∈ saganSundaram67Gaps upper.val,
        saganSundaram67BlockSum d r q (p.2.card-p.1.card)) := by
    unfold saganSundaram67Formula
    rw [ite_eq_left bot_le]
  change (∑ y ∈ actual, saganSundaram67Formula y (upper : SaganSundaram67Poset d r n)) = 0
  rw [← Finset.sum_erase_add _ _ bottomIn, ← aggregate, bottomRefinement_sum upper.prop, bottomForm]
  exact add_neg_cancel _
