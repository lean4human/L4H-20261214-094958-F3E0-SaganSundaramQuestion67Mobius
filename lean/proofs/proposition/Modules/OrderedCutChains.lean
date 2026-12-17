import RankSubdivisions

open scoped BigOperators

theorem orderedCut_endpoints_comparable {d r n : ℕ} {cuts : Finset (Finset (Fin n))}
    (valid : saganSundaram67Valid d r n cuts) :
    ∀ x ∈ saganSundaram67Endpoints cuts, ∀ y ∈ saganSundaram67Endpoints cuts,
      x ⊆ y ∨ y ⊆ x := by
  intro x hx y hy
  simp only [saganSundaram67Endpoints, Finset.mem_insert] at hx hy
  rcases hx with rfl | rfl | hx
  · exact Or.inl (Finset.empty_subset _)
  · exact Or.inr (Finset.subset_univ _)
  rcases hy with rfl | rfl | hy
  · exact Or.inr (Finset.empty_subset _)
  · exact Or.inl (Finset.subset_univ _)
  exact valid.2.2.1 x hx y hy

theorem orderedCut_card_injOn {n : ℕ} {ends : Finset (Finset (Fin n))}
    (chain : ∀ x ∈ ends, ∀ y ∈ ends, x ⊆ y ∨ y ⊆ x) :
    Set.InjOn Finset.card (ends : Set (Finset (Fin n))) := by
  intro x hx y hy equ
  rcases chain x hx y hy with xy | yx
  · exact Finset.eq_of_subset_of_card_le xy equ.ge
  · exact (Finset.eq_of_subset_of_card_le yx equ.le).symm

structure OrderedCutEnumeration {n : ℕ} (ends : Finset (Finset (Fin n))) where
  lookup : Fin ends.card ≃ ends
  strictlyIncreasing : StrictMono (fun i => ((lookup i : ends) : Finset (Fin n)))

noncomputable def orderedCut_enumeration {n : ℕ} (ends : Finset (Finset (Fin n)))
    (chain : ∀ x ∈ ends, ∀ y ∈ ends, x ⊆ y ∨ y ⊆ x) : OrderedCutEnumeration ends := by
  let sizes := ends.image Finset.card
  have injective := orderedCut_card_injOn chain
  have sizeEq : sizes.card = ends.card := Finset.card_image_of_injOn injective
  let cardInImage : ends → sizes := fun e => ⟨e.val.card, Finset.mem_image_of_mem _ e.2⟩
  have bi : Function.Bijective cardInImage := by
    constructor
    · intro x y eq
      apply Subtype.ext
      exact injective x.property y.property (congrArg Subtype.val eq)
    · intro z
      obtain ⟨x,hx,eq⟩ := Finset.mem_image.mp z.property
      exact ⟨⟨x,hx⟩, Subtype.ext eq⟩
  let sizeEquiv := Equiv.ofBijective cardInImage bi
  let orderSize := sizes.orderIsoOfFin sizeEq
  let enum := orderSize.toEquiv.trans sizeEquiv.symm
  refine ⟨enum, ?_⟩
  intro i j less
  have subLt : orderSize i < orderSize j := orderSize.strictMono less
  have cardOrd : (enum i : Finset (Fin n)).card < (enum j : Finset (Fin n)).card := by
    change (orderSize i).val < (orderSize j).val at subLt
    have idx (v : Fin ends.card) : (enum v : Finset (Fin n)).card = (orderSize v).val := by
      change (sizeEquiv (sizeEquiv.symm (orderSize v))).val = (orderSize v).val
      rw [Equiv.apply_symm_apply]
    rwa [idx, idx]
  rcases chain (enum i).val (enum i).property (enum j).val (enum j).property with lr | rl
  · exact lt_of_le_of_ne lr (fun eq => (Nat.ne_of_lt cardOrd) (congrArg Finset.card eq))
  · exact False.elim ((Nat.not_le_of_gt cardOrd) (Finset.card_le_card rl))

theorem OrderedCutEnumeration.gap_iff {n : ℕ} {ends : Finset (Finset (Fin n))}
    (enum : OrderedCutEnumeration ends) (i j : Fin ends.card) :
    (((enum.lookup i).val : Finset (Fin n)) ⊂ (enum.lookup j).val ∧
      ¬ ∃ c ∈ ends, (enum.lookup i).val ⊂ c ∧ c ⊂ (enum.lookup j).val) ↔
    j.val = i.val + 1 := by
  constructor
  · rintro ⟨ordered, none⟩
    have lt : i < j := enum.strictlyIncreasing.lt_iff_lt.mp ordered
    by_contra different
    let between : Fin ends.card := ⟨i.val + 1, by omega⟩
    have iLt : i < between := by change i.val < i.val+1; omega
    have jGt : between < j := by change i.val+1 < j.val; omega
    exact none ⟨(enum.lookup between).val,(enum.lookup between).property,
      enum.strictlyIncreasing iLt, enum.strictlyIncreasing jGt⟩
  · intro next
    have lt : i < j := by change i.val < j.val; omega
    refine ⟨enum.strictlyIncreasing lt, ?_⟩
    rintro ⟨c,hc,lo,hi⟩
    let p := enum.lookup.symm ⟨c,hc⟩
    have eq : (enum.lookup p).val = c := by
      dsimp [p]
      rw [Equiv.apply_symm_apply]
    rw [← eq] at lo hi
    have lo' := enum.strictlyIncreasing.lt_iff_lt.mp lo
    have hi' := enum.strictlyIncreasing.lt_iff_lt.mp hi
    omega

private def OrderedCutEnumeration.cardAt {n : ℕ} {ends : Finset (Finset (Fin n))}
    (enum : OrderedCutEnumeration ends) (i : ℕ) : ℕ :=
  if h : i < ends.card then (enum.lookup ⟨i,h⟩).val.card else 0

private theorem OrderedCutEnumeration.cardAt_of_lt {n : ℕ} {ends : Finset (Finset (Fin n))}
    (enum : OrderedCutEnumeration ends) {i : ℕ} (hi : i < ends.card) :
    enum.cardAt i = (enum.lookup ⟨i,hi⟩).val.card := by
  simp [OrderedCutEnumeration.cardAt, hi]

private theorem OrderedCutEnumeration.cardAt_mono_on {n : ℕ} {ends : Finset (Finset (Fin n))}
    (enum : OrderedCutEnumeration ends) {i j : ℕ} (lo : i ≤ j) (hi : j < ends.card) :
    enum.cardAt i ≤ enum.cardAt j := by
  rw [enum.cardAt_of_lt (lo.trans_lt hi), enum.cardAt_of_lt hi]
  exact Finset.card_le_card (enum.strictlyIncreasing.monotone (Fin.mk_le_mk.mpr lo))

private def OrderedCutEnumeration.gapSize {n : ℕ} {ends : Finset (Finset (Fin n))}
    (enum : OrderedCutEnumeration ends) (k : ℕ) : ℕ :=
  enum.cardAt (k+1) - enum.cardAt k

private theorem OrderedCutEnumeration.sum_gapSize {n : ℕ} {ends : Finset (Finset (Fin n))}
    (enum : OrderedCutEnumeration ends) (i j : ℕ) (lo : i ≤ j) (hi : j < ends.card) :
    (∑ k ∈ Finset.Ico i j, enum.gapSize k) = enum.cardAt j - enum.cardAt i := by
  induction j, lo using Nat.le_induction with
  | base => simp
  | succ j le prev =>
    change j+1 < ends.card at hi
    have predBound : j < ends.card := by omega
    have prefixEq := prev predBound
    have m1 := enum.cardAt_mono_on le predBound
    have m2 : enum.cardAt j ≤ enum.cardAt (j+1) :=
      enum.cardAt_mono_on (Nat.le_succ j) hi
    calc
      _ = (∑ k ∈ Finset.Ico i j, enum.gapSize k) + enum.gapSize j :=
        Finset.sum_Ico_succ_top le _
      _ = _ := by
        rw [prefixEq]
        change enum.cardAt j - enum.cardAt i + (enum.cardAt (j+1) - enum.cardAt j) =
          enum.cardAt (j+1) - enum.cardAt i
        omega

theorem orderedCut_interval_merge_criterion {d r n : ℕ} {cuts : Finset (Finset (Fin n))}
    (valid : saganSundaram67Valid d r n cuts) (residue : r < d)
    (enum : OrderedCutEnumeration (saganSundaram67Endpoints cuts))
    {i j : Fin (saganSundaram67Endpoints cuts).card} (ordered : i < j) :
    ((enum.lookup j).val.card - (enum.lookup i).val.card) % d = r ↔
      d / Nat.gcd d r ∣ j.val - i.val - 1 := by
  have lo : i.val < j.val := ordered
  let parts := Finset.Ico i.val j.val
  have nonempty : parts.Nonempty := ⟨i.val, Finset.mem_Ico.mpr ⟨le_rfl,lo⟩⟩
  have gapValid : ∀ k ∈ parts, enum.gapSize k % d = r := by
    intro k hk
    obtain ⟨_, kBefore⟩ := Finset.mem_Ico.mp hk
    let low : Fin (saganSundaram67Endpoints cuts).card := ⟨k, kBefore.trans j.isLt⟩
    let high : Fin (saganSundaram67Endpoints cuts).card :=
      ⟨k+1, (Nat.succ_le_of_lt kBefore).trans_lt j.isLt⟩
    have gap := (enum.gap_iff low high).mpr rfl
    have belongs : ((enum.lookup low).val, (enum.lookup high).val) ∈ saganSundaram67Gaps cuts := by
      unfold saganSundaram67Gaps
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨(enum.lookup low).property,(enum.lookup high).property⟩,gap⟩
    unfold OrderedCutEnumeration.gapSize
    rw [enum.cardAt_of_lt high.isLt, enum.cardAt_of_lt low.isLt]
    exact valid.2.2.2 _ belongs
  have total := enum.sum_gapSize i.val j.val lo.le j.isLt
  rw [enum.cardAt_of_lt j.isLt, enum.cardAt_of_lt i.isLt] at total
  have criterion := ordered_partition_finset_merge_size_criterion residue parts nonempty enum.gapSize gapValid
  change ((∑ k ∈ Finset.Ico i.val j.val, enum.gapSize k) % d = r ↔
    d / Nat.gcd d r ∣ (Finset.Ico i.val j.val).card - 1) at criterion
  rw [total, Nat.card_Ico] at criterion
  exact criterion
