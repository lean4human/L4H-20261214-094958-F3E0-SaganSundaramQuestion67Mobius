import OrderedColorChains
import Target

open scoped BigOperators

noncomputable def admissibleBlockProfiles (d r s k : ℕ) : Finset (Fin k → Fin (s+1)) := by
  classical
  exact Finset.univ.filter fun sizes =>
    (∀ i, 0 < (sizes i).val ∧ (sizes i).val % d = r) ∧ (∑ i, (sizes i).val) = s

abbrev ColoredOrderedBlocks (α : Type*) [Fintype α] (d r : ℕ) :=
  Σ k : ↥(Finset.Icc 1 (Fintype.card α)),
    Σ size : ↥(admissibleBlockProfiles d r (Fintype.card α) k.val),
      fiberColorings α (fun i => (size.val i).val)

noncomputable def coloredBlockWeight {α : Type*} [Fintype α] {d r : ℕ}
    (q : ℕ) (colors : ColoredOrderedBlocks α d r) : ℤ :=
  saganSundaram67Factor q ((colors.1.val - 1) / q)

theorem coloredOrderedBlocks_sum {α : Type*} [Fintype α] (d r q : ℕ) :
    (∑ colors : ColoredOrderedBlocks α d r, coloredBlockWeight q colors) =
      saganSundaram67BlockSum d r q (Fintype.card α) := by
  classical
  let s := Fintype.card α
  have inner (k : ↥(Finset.Icc 1 s)) :
      (∑ size : ↥(admissibleBlockProfiles d r s k.val),
        ∑ _f : fiberColorings α (fun i => (size.val i).val),
          saganSundaram67Factor q ((k.val-1)/q)) =
      saganSundaram67Factor q ((k.val-1)/q) *
        (∑ sizes : Fin k.val → Fin (s+1),
          if (∀ i, 0 < (sizes i).val ∧ (sizes i).val % d = r) ∧ (∑ i, (sizes i).val) = s
          then Int.ofNat (s.factorial / ∏ i, ((sizes i).val).factorial) else 0) := by
    have each (size : ↥(admissibleBlockProfiles d r s k.val)) :
        (∑ _f : fiberColorings α (fun i => (size.val i).val),
          saganSundaram67Factor q ((k.val-1)/q)) =
        saganSundaram67Factor q ((k.val-1)/q) *
          Int.ofNat (s.factorial / ∏ i, ((size.val i).val).factorial) := by
      have total : (∑ i, (size.val i).val) = s := (Finset.mem_filter.mp size.prop).2.2
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, fiberColorings_card _ total, mul_comm]
      rfl
    simp_rw [each, ← Finset.mul_sum]
    congr 1
    change (∑ sizes ∈ (admissibleBlockProfiles d r s k.val).attach,
        Int.ofNat (s.factorial / ∏ i, ((sizes.val i).val).factorial)) = _
    rw [Finset.sum_attach _ (fun sizes : Fin k.val → Fin (s+1) =>
      Int.ofNat (s.factorial / ∏ i, ((sizes i).val).factorial))]
    unfold admissibleBlockProfiles
    rw [Finset.sum_filter]
  unfold ColoredOrderedBlocks coloredBlockWeight
  rw [Fintype.sum_sigma]
  simp_rw [Fintype.sum_sigma]
  change (∑ k : ↥(Finset.Icc 1 s),
    ∑ size : ↥(admissibleBlockProfiles d r s k.val),
      ∑ _f : fiberColorings α (fun i => (size.val i).val),
        saganSundaram67Factor q ((k.val-1)/q)) = _
  rw [Finset.sum_congr rfl (fun k _ => inner k)]
  change (∑ k ∈ (Finset.Icc 1 s).attach,
    saganSundaram67Factor q ((k.val-1)/q) *
      (∑ sizes : Fin k.val → Fin (s+1),
        if (∀ i, 0 < (sizes i).val ∧ (sizes i).val % d = r) ∧ (∑ i, (sizes i).val) = s
        then Int.ofNat (s.factorial / ∏ i, ((sizes i).val).factorial) else 0)) =
          saganSundaram67BlockSum d r q s
  rw [Finset.sum_attach _ (fun k : ℕ => saganSundaram67Factor q ((k-1)/q) *
    (∑ sizes : Fin k → Fin (s+1),
      if (∀ i, 0 < (sizes i).val ∧ (sizes i).val % d = r) ∧ (∑ i, (sizes i).val) = s
      then Int.ofNat (s.factorial / ∏ i, ((sizes i).val).factorial) else 0))]
  rfl
