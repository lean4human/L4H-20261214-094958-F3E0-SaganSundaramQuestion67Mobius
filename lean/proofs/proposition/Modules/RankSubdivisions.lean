import LengthProfiles

open scoped BigOperators

private def partialSize {t : ℕ} (f : Fin t → ℕ) (j : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin t)).filter fun i => i.val < j).sum f

private theorem partialSize_zero {t : ℕ} (f : Fin t → ℕ) : partialSize f 0 = 0 := by
  simp [partialSize]

private theorem partialSize_full {t : ℕ} (f : Fin t → ℕ) : partialSize f t = ∑ i, f i := by
  unfold partialSize
  congr 1
  ext i
  simp

private theorem partialSize_step {t : ℕ} (f : Fin t → ℕ) (j : Fin t) :
    partialSize f (j.val+1) = partialSize f j.val + f j := by
  let low := (Finset.univ : Finset (Fin t)).filter fun i => i.val < j.val
  have notMem : j ∉ low := by simp [low]
  have split : (Finset.univ.filter fun i : Fin t => i.val < j.val+1) = insert j low := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, low,
      ← Fin.val_inj]
    omega
  rw [partialSize, split, Finset.sum_insert notMem, add_comm]
  rfl

def fussRankSubdivisions (q total t : ℕ) :=
  {rank : Fin (t+1) → ℕ //
    rank 0 = 0 ∧ rank (Fin.last t) = total ∧
    ∀ i : Fin t, ∃ a : ℕ, rank i.succ = rank i.castSucc + (q*a+1)}

private def rankJump {t : ℕ} (rank : Fin (t+1) → ℕ) (i : Fin t) : ℕ :=
  rank i.succ - rank i.castSucc

private theorem rankJump_telescope {t : ℕ} (rank : Fin (t+1) → ℕ)
    (start : rank 0 = 0) (mono : ∀ i : Fin t, rank i.castSucc ≤ rank i.succ) :
    ∀ j : Fin (t+1), partialSize (rankJump rank) j.val = rank j := by
  have all : ∀ j : ℕ, ∀ hj : j < t+1, partialSize (rankJump rank) j = rank ⟨j,hj⟩ := by
    intro j
    induction j with
    | zero => intro _; rw [partialSize_zero]; exact start.symm
    | succ j ih =>
      intro hj
      let i : Fin t := ⟨j, by omega⟩
      change partialSize (rankJump rank) (i.val+1) = rank i.succ
      rw [partialSize_step]
      have before : partialSize (rankJump rank) i.val = rank i.castSucc := ih _
      rw [before, rankJump, Nat.add_sub_of_le (mono i)]
  exact fun j => all j.val j.isLt

noncomputable def fussLengthProfileEquivRankSubdivisions (q m k : ℕ) :
    fussLengthProfile q m k ≃ fussRankSubdivisions q (q*m+1) (q*k+1) := by
  let t := q*k+1
  let toRank (p : fussLengthProfile q m k) : fussRankSubdivisions q (q*m+1) t := by
    refine ⟨fun i => partialSize p.val i.val, partialSize_zero _, ?_, ?_⟩
    · change partialSize p.val t = q*m+1
      rw [partialSize_full]
      exact p.prop.1
    · intro i
      obtain ⟨a, gap⟩ := p.prop.2 i
      refine ⟨a, ?_⟩
      change partialSize p.val (i.val+1) = partialSize p.val i.val + (q*a+1)
      rw [partialSize_step, gap]
  have nondecreasing (r : fussRankSubdivisions q (q*m+1) t) :
      ∀ i : Fin t, r.val i.castSucc ≤ r.val i.succ := by
    intro i
    obtain ⟨a, step⟩ := r.prop.2.2 i
    omega
  let toProfile (r : fussRankSubdivisions q (q*m+1) t) : fussLengthProfile q m k := by
    refine ⟨rankJump r.val, ?_, ?_⟩
    · have eq := rankJump_telescope r.val r.prop.1 (nondecreasing r) (Fin.last t)
      change partialSize (rankJump r.val) t = r.val (Fin.last t) at eq
      rw [partialSize_full, r.prop.2.1] at eq
      exact eq
    · intro i
      obtain ⟨a, step⟩ := r.prop.2.2 i
      refine ⟨a, ?_⟩
      rw [rankJump, step, Nat.add_sub_cancel_left]
  refine ⟨toRank, toProfile, ?_, ?_⟩
  · intro p
    apply Subtype.ext
    funext i
    change partialSize p.val (i.val+1) - partialSize p.val i.val = p.val i
    rw [partialSize_step, Nat.add_sub_cancel_left]
  · intro r
    exact Subtype.ext (funext (rankJump_telescope r.val r.prop.1 (nondecreasing r)))

theorem fuss_rank_subdivision_count (q m k : ℕ) (hq : 0 < q) (hk : k ≤ m) :
    Nat.card (fussRankSubdivisions q (q*m+1) (q*k+1)) = (m+(q-1)*k).choose (q*k) :=
  (Nat.card_congr (fussLengthProfileEquivRankSubdivisions q m k)).symm.trans
    (fuss_length_profile_count q m k hq hk)

theorem fussRankSubdivisions_total {q total t : ℕ} (r : fussRankSubdivisions q total t) :
    ∃ extras : ℕ, total = q*extras+t := by
  classical
  let extra (i : Fin t) := Classical.choose (r.prop.2.2 i)
  have steps (i : Fin t) :
      r.val i.succ = r.val i.castSucc + (q*extra i+1) := Classical.choose_spec (r.prop.2.2 i)
  have mono (i : Fin t) : r.val i.castSucc ≤ r.val i.succ := by
    have := steps i
    omega
  have val (i : Fin t) : rankJump r.val i = q*extra i+1 := by
    unfold rankJump
    rw [steps, Nat.add_sub_cancel_left]
  have totalValue := rankJump_telescope r.val r.prop.1 mono (Fin.last t)
  change partialSize (rankJump r.val) t = r.val (Fin.last t) at totalValue
  rw [partialSize_full, r.prop.2.1] at totalValue
  have expansion : (∑ i, rankJump r.val i) = q * (∑ i, extra i) + t := by
    simp only [val, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    rfl
  exact ⟨∑ i, extra i, totalValue.symm.trans expansion⟩

theorem fussRankSubdivisions_count_parameters {q m t : ℕ} (positive : 0 < q)
    (nontrivial : 0 < t) (rank : fussRankSubdivisions q (q*m+1) t) :
    ∃ k ≤ m, t = q*k+1 := by
  obtain ⟨extras, total⟩ := fussRankSubdivisions_total rank
  have extrasLe : extras ≤ m := by
    by_contra! larger
    have extraMul : q*m < q*extras := Nat.mul_lt_mul_of_pos_left larger positive
    omega
  refine ⟨m-extras,Nat.sub_le _ _,?_⟩
  rw [Nat.mul_sub_left_distrib]
  omega
