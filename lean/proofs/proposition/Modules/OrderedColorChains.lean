import MultinomialColorings

open scoped BigOperators

def colorCumulative {α : Type*} [Fintype α] {k : ℕ} (color : α → Fin k) (j : Fin (k+1)) :
    Finset α :=
  Finset.univ.filter fun x => (color x).val < j.val

private theorem colorCumulative_mono {α : Type*} [Fintype α] {k : ℕ} (color : α → Fin k) :
    Monotone (colorCumulative color) := by
  intro i j ij x hx
  have less := (Finset.mem_filter.mp hx).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,less.trans_le ij⟩

private theorem colorCumulative_zero {α : Type*} [Fintype α] {k : ℕ} (color : α → Fin k) :
    colorCumulative color 0 = ∅ := by simp [colorCumulative]

private theorem colorCumulative_last {α : Type*} [Fintype α] {k : ℕ} (color : α → Fin k) :
    colorCumulative color (Fin.last k) = Finset.univ := by
  ext x
  exact ⟨fun _ => Finset.mem_univ _,
    fun hx => Finset.mem_filter.mpr ⟨hx,(color x).isLt⟩⟩

theorem colorCumulative_fiber {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ}
    (color : α → Fin k) (i : Fin k) :
    colorCumulative color i.succ \ colorCumulative color i.castSucc = colorFiber color i := by
  ext x
  simp only [colorCumulative,colorFiber,Finset.mem_sdiff,Finset.mem_filter,Finset.mem_univ,true_and]
  change (color x).val < i.val+1 ∧ ¬ (color x).val < i.val ↔ color x = i
  rw [← Fin.val_inj]
  omega

structure OrderedFiberChain (α : Type*) [Fintype α] [DecidableEq α] {k : ℕ} (size : Fin k → ℕ) where
  cuts : Fin (k+1) → Finset α
  monotoneCuts : Monotone cuts
  first : cuts 0 = ∅
  last : cuts (Fin.last k) = Finset.univ
  gapSize : ∀ i : Fin k, (cuts i.succ \ cuts i.castSucc).card = size i

private theorem orderedFiberChain_ext {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ}
    {size : Fin k → ℕ} {a b : OrderedFiberChain α size} (eq : a.cuts = b.cuts) : a = b := by
  cases a
  cases b
  cases eq
  rfl

private theorem orderedFiberChain_first_entry {α : Type*} [Fintype α] [DecidableEq α]
    {k : ℕ} {size : Fin k → ℕ} (chain : OrderedFiberChain α size) (x : α) :
    ∃! i : Fin k, x ∈ chain.cuts i.succ \ chain.cuts i.castSucc := by
  classical
  let inStage (j : ℕ) : Prop := ∃ h : j < k+1, x ∈ chain.cuts ⟨j,h⟩
  have someStage : ∃ j, inStage j := by
    refine ⟨k, Nat.lt_succ_self _, ?_⟩
    change x ∈ chain.cuts (Fin.last k)
    rw [chain.last]
    exact Finset.mem_univ _
  let first := Nat.find someStage
  obtain ⟨firstLt, member⟩ := Nat.find_spec someStage
  have firstPos : 0 < first := by
    by_contra! no
    have firstZero : first = 0 := by omega
    have zeroIdx : (⟨first,firstLt⟩ : Fin (k+1)) = 0 := Fin.ext firstZero
    rw [zeroIdx,chain.first] at member
    exact Finset.notMem_empty x member
  let i : Fin k := ⟨first-1,by omega⟩
  have hi : i.succ = ⟨first,firstLt⟩ := by
    apply Fin.ext
    change first-1+1 = first
    omega
  have before : x ∉ chain.cuts i.castSucc := by
    intro hx
    refine (Nat.find_min someStage (show first-1 < first by omega)) ?_
    exact ⟨by omega,hx⟩
  refine ⟨i,Finset.mem_sdiff.mpr ⟨hi.symm ▸ member,before⟩,?_⟩
  intro j hj
  have hIn : x ∈ chain.cuts i.succ := hi.symm ▸ member
  have hOut := (Finset.mem_sdiff.mp hj).2
  have jNotLess : ¬ j < i := by
    intro equivalent
    have pred : j.succ ≤ i.castSucc := by
      change j.val+1 ≤ i.val
      exact equivalent
    exact before (chain.monotoneCuts pred (Finset.mem_sdiff.mp hj).1)
  have iNotLess : ¬ i < j := by
    intro equivalent
    have pred : i.succ ≤ j.castSucc := by
      change i.val+1 ≤ j.val
      exact equivalent
    exact hOut (chain.monotoneCuts pred hIn)
  exact le_antisymm (le_of_not_gt iNotLess) (le_of_not_gt jNotLess)

noncomputable def fiberColoringsEquivChain {α : Type*} [Fintype α] [DecidableEq α]
    {k : ℕ} (size : Fin k → ℕ) : fiberColorings α size ≃ OrderedFiberChain α size := by
  classical
  let toChain (f : fiberColorings α size) : OrderedFiberChain α size :=
    ⟨colorCumulative f.val,colorCumulative_mono f.val,colorCumulative_zero f.val,colorCumulative_last f.val,
      fun i => by rw [colorCumulative_fiber,f.prop i]⟩
  let which (c : OrderedFiberChain α size) (x : α) : Fin k :=
    Classical.choose (orderedFiberChain_first_entry c x)
  have chosen (c : OrderedFiberChain α size) (x : α) :
      x ∈ c.cuts (which c x).succ \ c.cuts (which c x).castSucc :=
    (Classical.choose_spec (orderedFiberChain_first_entry c x)).1
  have unique (c : OrderedFiberChain α size) (x : α) (i : Fin k)
      (here : x ∈ c.cuts i.succ \ c.cuts i.castSucc) : which c x = i :=
    ((Classical.choose_spec (orderedFiberChain_first_entry c x)).2 i here).symm
  let toColor (c : OrderedFiberChain α size) : fiberColorings α size := by
    refine ⟨which c,?_⟩
    intro i
    have sets : colorFiber (which c) i = c.cuts i.succ \ c.cuts i.castSucc := by
      ext x
      simp only [colorFiber,Finset.mem_filter,Finset.mem_univ,true_and]
      constructor
      · intro eq
        exact eq ▸ chosen c x
      · exact unique c x i
    rw [sets,c.gapSize]
  refine ⟨toChain,toColor,?_ ,?_⟩
  · intro f
    apply Subtype.ext
    funext x
    apply unique (toChain f) x (f.val x)
    change x ∈ colorCumulative f.val (f.val x).succ \ colorCumulative f.val (f.val x).castSucc
    rw [colorCumulative_fiber]
    simp [colorFiber]
  · intro c
    have same : colorCumulative (which c) = c.cuts := by
      funext j
      ext x
      simp only [colorCumulative,Finset.mem_filter,Finset.mem_univ,true_and]
      have enter := chosen c x
      constructor
      · intro earlier
        have nextLe : (which c x).succ ≤ j := show (which c x).val+1 ≤ j.val by omega
        exact c.monotoneCuts nextLe (Finset.mem_sdiff.mp enter).1
      · intro jHas
        by_contra! no
        have nextGe : j ≤ (which c x).castSucc := no
        exact (Finset.mem_sdiff.mp enter).2 (c.monotoneCuts nextGe jHas)
    exact orderedFiberChain_ext same
