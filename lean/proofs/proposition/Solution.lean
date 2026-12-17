import Target
import BottomZeta

open scoped BigOperators

theorem wishpool_solution : wishpool_target_prop := by
  classical
  intro d r n _ res x z le
  change (∑ y ∈ orderedCutZetaInterval x z, saganSundaram67Formula y z) =
    if x = z then 1 else 0
  cases z with
  | none =>
    have h : x = (⊥ : SaganSundaram67Poset d r n) := le_antisymm le bot_le
    subst x
    change (∑ y ∈ orderedCutZetaInterval (⊥ : SaganSundaram67Poset d r n) ⊥,
      saganSundaram67Formula y ⊥) = 1
    have onlyBottom : orderedCutZetaInterval (⊥ : SaganSundaram67Poset d r n) ⊥ = {⊥} := by
      ext y
      simp [orderedCutZetaInterval]
    rw [onlyBottom,Finset.sum_singleton]
    simp [saganSundaram67Formula]
  | some upper =>
    cases x with
    | none =>
      change (∑ y ∈ orderedCutZetaInterval (⊥ : SaganSundaram67Poset d r n)
        (upper : SaganSundaram67Poset d r n), saganSundaram67Formula y upper) = 0
      exact botOrderedCut_zeta upper
    | some lower =>
      change (lower : SaganSundaram67Poset d r n) ≤ (upper : SaganSundaram67Poset d r n) at le
      change (∑ y ∈ orderedCutZetaInterval (lower : SaganSundaram67Poset d r n)
        (upper : SaganSundaram67Poset d r n), saganSundaram67Formula y upper) =
        if (lower : SaganSundaram67Poset d r n) = (upper : SaganSundaram67Poset d r n) then 1 else 0
      have inc : OrderDual.ofDual upper.val ⊆ OrderDual.ofDual lower.val :=
        genuine_coarsens_iff.mp le
      exact (genOrderedCut_zeta res inc).trans (by simp only [WithBot.coe_inj])
