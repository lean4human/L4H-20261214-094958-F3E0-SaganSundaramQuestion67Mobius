import Mathlib

open scoped BigOperators

def colorFiber {α : Type*} [Fintype α] {k : ℕ} (color : α → Fin k) (i : Fin k) : Finset α :=
  Finset.univ.filter fun x => color x = i

def fiberColorings (α : Type*) [Fintype α] {k : ℕ} (size : Fin k → ℕ) :=
  {color : α → Fin k // ∀ i, (colorFiber color i).card = size i}

noncomputable instance fiberColorings_fintype (α : Type*) [Fintype α]
    {k : ℕ} (size : Fin k → ℕ) : Fintype (fiberColorings α size) := by
  classical
  unfold fiberColorings
  infer_instance

private theorem mem_colorFiber {α : Type*} [Fintype α] {k : ℕ}
    {color : α → Fin k} {i : Fin k} {x : α} :
    x ∈ colorFiber color i ↔ color x = i := by
  simp [colorFiber]

private theorem complementary_fiber_card {α : Type*} [Fintype α] [DecidableEq α]
    {k : ℕ} (chosen : Finset α) (color : α → Fin (k+1)) (tail : ↥(chosenᶜ) → Fin k)
    (zero : ∀ x, color x = 0 ↔ x ∈ chosen)
    (others : ∀ x : ↥(chosenᶜ), (tail x).succ = color x.val) (i : Fin k) :
    (colorFiber tail i).card = (colorFiber color i.succ).card := by
  refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
  · intro x hx
    exact mem_colorFiber.mpr ((others x).symm.trans (congrArg Fin.succ (mem_colorFiber.mp hx)))
  · intro x _ y _ eq
    exact Subtype.ext eq
  · intro x hx
    have colorAt := mem_colorFiber.mp hx
    have out : x ∉ chosen := by
      intro inA
      exact (Fin.succ_ne_zero i) (colorAt.symm.trans ((zero x).mpr inA))
    let member : ↥(chosenᶜ) := ⟨x, by simpa using out⟩
    have valid : tail member = i :=
      Fin.succ_injective k ((others member).trans colorAt)
    exact ⟨member,mem_colorFiber.mpr valid,rfl⟩

private theorem coloring_heq_of_set_eq {α : Type*} {s t : Finset α} {k : ℕ} {size : Fin k → ℕ}
    (same : s = t) (f : fiberColorings ↥s size) (g : fiberColorings ↥t size)
    (agree : ∀ x : ↥s, f.val x = g.val ⟨x.val, same ▸ x.property⟩) :
    HEq f g := by
  subst t
  exact heq_of_eq (Subtype.ext (funext agree))

private noncomputable def colorZeroFiberEquiv {α : Type*} [Fintype α] [DecidableEq α]
    {k : ℕ} (size : Fin (k+1) → ℕ) :
    fiberColorings α size ≃
      (Σ z : (Finset.univ : Finset α).powersetCard (size 0),
        fiberColorings ↥(z.valᶜ) (fun i : Fin k => size i.succ)) := by
  classical
  let toColor (f : fiberColorings α size) :
      Σ z : (Finset.univ : Finset α).powersetCard (size 0),
        fiberColorings ↥(z.valᶜ) (fun i : Fin k => size i.succ) := by
    let z := colorFiber f.val 0
    have belongs : z ∈ (Finset.univ : Finset α).powersetCard (size 0) :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,f.prop 0⟩
    let tail (x : ↥(zᶜ)) : Fin k :=
      (f.val x.val).pred (fun eq => (Finset.mem_compl.mp x.property) (mem_colorFiber.mpr eq))
    have tailVal (x : ↥(zᶜ)) : (tail x).succ = f.val x.val := by
      unfold tail
      exact Fin.succ_pred _ _
    have counts (i : Fin k) : (colorFiber tail i).card = size i.succ :=
      (complementary_fiber_card z f.val tail (fun _ => mem_colorFiber.symm) tailVal i).trans (f.prop i.succ)
    exact ⟨⟨z,belongs⟩, ⟨tail,counts⟩⟩
  let fromColor (record : Σ z : (Finset.univ : Finset α).powersetCard (size 0),
      fiberColorings ↥(z.valᶜ) (fun i : Fin k => size i.succ)) : fiberColorings α size := by
    let z := record.1.val
    let tail := record.2.val
    let color (x : α) : Fin (k+1) :=
      if hx : x ∈ z then 0 else (tail ⟨x,Finset.mem_compl.mpr hx⟩).succ
    have zero (x : α) : color x = 0 ↔ x ∈ z := by
      by_cases hx : x ∈ z <;> simp [color,hx,Fin.succ_ne_zero]
    have first : colorFiber color 0 = z := by
      ext x
      rw [mem_colorFiber,zero]
    have others (x : ↥(zᶜ)) : (tail x).succ = color x.val := by
      dsimp [color]
      rw [ite_eq_right (Finset.mem_compl.mp x.property)]
    refine ⟨color, fun i => ?_⟩
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [first]
      exact (Finset.mem_powersetCard.mp record.1.prop).2
    · exact (complementary_fiber_card z color tail zero others j).symm.trans (record.2.prop j)
  refine ⟨toColor, fromColor, ?_, ?_⟩
  · intro f
    apply Subtype.ext
    funext x
    change (if hx : x ∈ colorFiber f.val 0 then 0 else
      ((f.val x).pred (fun eq => hx (mem_colorFiber.mpr eq))).succ) = f.val x
    split
    · exact (mem_colorFiber.mp ‹_›).symm
    · exact Fin.succ_pred _ _
  · rintro ⟨⟨z,hz⟩,⟨tail,tailCounts⟩⟩
    let joined := fromColor ⟨⟨z,hz⟩,⟨tail,tailCounts⟩⟩
    let split := toColor joined
    have joinVal (x : α) : joined.val x =
        if hx : x ∈ z then 0 else (tail ⟨x,Finset.mem_compl.mpr hx⟩).succ := rfl
    have same : split.1.val = z := by
      change colorFiber joined.val 0 = z
      ext x
      rw [mem_colorFiber,joinVal]
      by_cases hx : x ∈ z <;> simp [hx,Fin.succ_ne_zero]
    have parent : split.1 = ⟨z,hz⟩ := Subtype.ext same
    apply Sigma.ext parent
    change HEq split.2 (⟨tail,tailCounts⟩ : fiberColorings ↥(zᶜ) (fun i : Fin k => size i.succ))
    have correspond (x : ↥(split.1.valᶜ)) :
        split.2.val x = tail ⟨x.val, by simpa only [same] using x.property⟩ := by
      let out := Finset.mem_compl.mp x.property
      have xOut : x.val ∉ z := by simpa only [same] using out
      have nonzero : joined.val x.val ≠ 0 := by
        rw [joinVal, dite_eq_right xOut]
        exact Fin.succ_ne_zero _
      change (joined.val x.val).pred nonzero = _
      apply Fin.succ_injective k
      rw [Fin.succ_pred,joinVal,dite_eq_right xOut]
    exact coloring_heq_of_set_eq (congrArg (fun s : Finset α => sᶜ) same)
      split.2 ⟨tail,tailCounts⟩ correspond

theorem fiberColorings_card {k : ℕ} {α : Type*} [Fintype α] (size : Fin k → ℕ)
    (total : (∑ i, size i) = Fintype.card α) :
    Fintype.card (fiberColorings α size) =
      (Fintype.card α).factorial / (∏ i, (size i).factorial) := by
  classical
  induction k generalizing α with
  | zero =>
    have empty : Fintype.card α = 0 := by simpa using total.symm
    let _ : IsEmpty α := Fintype.card_eq_zero_iff.mp empty
    have one : Fintype.card (fiberColorings α size) = 1 := by
      apply Fintype.card_eq_one_iff.mpr
      refine ⟨⟨fun x => isEmptyElim x, fun i => Fin.elim0 i⟩, ?_⟩
      intro f
      apply Subtype.ext
      funext x
      exact isEmptyElim x
    rw [one,empty]
    simp
  | succ k ih =>
    rw [Fintype.card_congr (colorZeroFiberEquiv size), Fintype.card_sigma]
    let tailTotal := ∑ i : Fin k, size i.succ
    let denominator := ∏ i : Fin k, (size i.succ).factorial
    let picks := (Finset.univ : Finset α).powersetCard (size 0)
    have totalEq : size 0 + tailTotal = Fintype.card α := by
      rw [Fin.sum_univ_succ] at total
      exact total
    have tailCard (z : picks) : Fintype.card ↥(z.valᶜ) = tailTotal := by
      rw [Fintype.card_coe,Finset.card_compl,(Finset.mem_powersetCard.mp z.prop).2]
      omega
    have each (z : picks) :
        Fintype.card (fiberColorings ↥(z.valᶜ) (fun i : Fin k => size i.succ)) =
          tailTotal.factorial / denominator := by
      rw [ih (fun i : Fin k => size i.succ) (tailCard z).symm, tailCard z]
    have quotient := Nat.multinomial_spec Finset.univ (fun i : Fin k => size i.succ)
    change denominator * (tailTotal.factorial / denominator) = tailTotal.factorial at quotient
    have choose :=
      Nat.choose_mul_factorial_mul_factorial (show size 0 ≤ Fintype.card α by omega)
    have sub : Fintype.card α - size 0 = tailTotal := by omega
    rw [sub] at choose
    change (∑ z : picks, Fintype.card
      (fiberColorings ↥(z.valᶜ) (fun i : Fin k => size i.succ))) = _
    have pickCount : picks.card = (Fintype.card α).choose (size 0) := by
      simp [picks, Finset.card_powersetCard]
    rw [Finset.sum_congr rfl (fun z _ => each z), Finset.sum_const, nsmul_eq_mul,
      Finset.card_univ, Fintype.card_coe, pickCount, Fin.prod_univ_succ]
    have positive : 0 < (size 0).factorial * denominator :=
      Nat.mul_pos (Nat.factorial_pos _) (Finset.prod_pos fun _ _ => Nat.factorial_pos _)
    apply Nat.eq_div_of_mul_eq_right (Nat.ne_of_gt positive)
    change ((size 0).factorial * denominator) *
      ((Fintype.card α).choose (size 0) * (tailTotal.factorial / denominator)) =
        (Fintype.card α).factorial
    calc
      _ = (Fintype.card α).choose (size 0) * (size 0).factorial *
          (denominator * (tailTotal.factorial / denominator)) := by ring
      _ = _ := by rw [quotient, choose]
