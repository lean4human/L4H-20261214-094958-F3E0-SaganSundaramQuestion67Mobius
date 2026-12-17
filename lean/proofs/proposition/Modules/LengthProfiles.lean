import FussCancellation
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Sym.NatCard

open scoped BigOperators

def fussLengthProfile (q m k : ℕ) :=
  {f : Fin (q*k+1) → ℕ // (∑ i, f i) = q*m+1 ∧ ∀ i, ∃ a : ℕ, f i = q*a+1}

private theorem sum_expand_fuss {q k : ℕ} (f : Fin (q*k+1) → ℕ) :
    (∑ i, (q*f i+1)) = q*(∑ i, f i) + (q*k+1) := by
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  simp

private theorem choose_count_profiles_arith (q m k : ℕ) (hk : k ≤ m) :
    (q*k+1+(m-k)-1).choose (m-k) = (m+(q-1)*k).choose (q*k) := by
  by_cases hq : q = 0
  · subst q
    simp
  have qEq : q*k = (q-1)*k + k := by
    conv_lhs => rw [show q = (q-1)+1 by omega, Nat.add_mul, one_mul]
  have heads : q*k+1+(m-k)-1 = m+(q-1)*k := by omega
  rw [← heads, ← Nat.choose_symm (show m-k ≤ q*k+1+(m-k)-1 by omega)]
  congr 1
  omega

theorem fuss_length_profile_count (q m k : ℕ) (hq : 0 < q) (hk : k ≤ m) :
    Nat.card (fussLengthProfile q m k) = (m+(q-1)*k).choose (q*k) := by
  let profile := {f : Fin (q*k+1) → ℕ // (∑ i, f i) = m-k}
  let quotient (f : fussLengthProfile q m k) (i : Fin (q*k+1)) := (f.val i-1) / q
  have quotient_repack (a : ℕ) :
      (q*a+1-1)/q = a := by
    rw [Nat.add_sub_cancel, Nat.mul_comm, Nat.mul_div_cancel _ hq]
  have unpack (f : fussLengthProfile q m k) (i : Fin (q*k+1)) :
      f.val i = q * quotient f i + 1 := by
    obtain ⟨a, equ⟩ := f.prop.2 i
    have eq : quotient f i = a := by unfold quotient; rw [equ, quotient_repack]
    rw [eq]
    exact equ
  let toProfile (f : fussLengthProfile q m k) : profile := by
    refine ⟨quotient f, ?_⟩
    have terms : (∑ i, (q*quotient f i+1)) = q*m+1 := by
      simp only [← unpack f]
      exact f.prop.1
    rw [sum_expand_fuss, ← add_assoc, ← Nat.mul_add, Nat.add_left_inj] at terms
    have total := Nat.eq_of_mul_eq_mul_left hq terms
    omega
  let fromProfile (f : profile) : fussLengthProfile q m k := by
    refine ⟨fun i => q*f.val i+1, ?_, fun i => ⟨f.val i,rfl⟩⟩
    rw [sum_expand_fuss, f.prop, ← add_assoc, ← Nat.mul_add, Nat.sub_add_cancel hk]
  let equivalence : fussLengthProfile q m k ≃ profile :=
    ⟨toProfile, fromProfile,
      fun f => Subtype.ext (funext fun i => (unpack f i).symm),
      fun f => Subtype.ext (funext fun i => quotient_repack (f.val i))⟩
  rw [Nat.card_congr equivalence,
    ← Nat.card_congr (Sym.equivNatSumOfFintype (Fin (q*k+1)) (m-k)),
    Sym.natCard_sym_eq_choose, Nat.card_fin]
  exact choose_count_profiles_arith q m k hk

theorem ordered_partition_finset_merge_size_criterion {α : Type*} {d r : ℕ}
    (residue : r < d) (parts : Finset α) (nonempty : parts.Nonempty)
    (size : α → ℕ) (each : ∀ i ∈ parts, size i % d = r) :
    (∑ i ∈ parts, size i) % d = r ↔ d / Nat.gcd d r ∣ parts.card-1 := by
  let t := parts.card
  have tPos : 0 < t := Finset.card_pos.mpr nonempty
  let g := Nat.gcd d r
  let q := d/g
  let a := r/g
  have dPos : 0 < d := by omega
  have gPos : 0 < g := Nat.gcd_pos_of_pos_left _ dPos
  have rMod : r % d = r := Nat.mod_eq_of_lt residue
  have base : (∑ i ∈ parts, size i) ≡ t*r [MOD d] := by
    have h : (∑ i ∈ parts, size i) ≡ (∑ _i ∈ parts, r) [MOD d] := by
      apply Nat.ModEq.sum
      intro i hi
      change size i % d = r % d
      rw [each i hi, rMod]
    simpa [t, nsmul_eq_mul] using h
  have reduced : a.Coprime q := (Nat.coprime_div_gcd_div_gcd gPos).symm
  have dEq : d = g*q := by rw [Nat.mul_comm]; exact (Nat.div_mul_cancel (Nat.gcd_dvd_left d r)).symm
  have rEq : r = g*a := by rw [Nat.mul_comm]; exact (Nat.div_mul_cancel (Nat.gcd_dvd_right d r)).symm
  have sizeEq : t*r-r = g*((t-1)*a) := by
    have hk : 1 ≤ t := tPos
    have flow : t*r-r = (t-1)*r := by rw [Nat.mul_sub_right_distrib, one_mul]
    rw [flow,rEq]
    ring
  have le : r ≤ t*r := by simpa using Nat.mul_le_mul_right r tPos
  have eq :
      (t*r) % d = r ↔ q ∣ (t-1)*a := by
    calc
      _ ↔ r ≡ t*r [MOD d] := by
        change (t*r)%d = r ↔ r % d = (t*r)%d
        rw [rMod]
        exact eq_comm
      _ ↔ d ∣ t*r-r := Nat.modEq_iff_dvd' le
      _ ↔ _ := by
        rw [sizeEq]
        nth_rw 1 [dEq]
        exact Nat.mul_dvd_mul_iff_left gPos
  constructor
  · intro combined
    have modSame : (t*r) % d = (∑ i ∈ parts, size i) % d := base.symm
    rw [combined] at modSame
    exact reduced.symm.dvd_of_dvd_mul_right (eq.mp modSame)
  · intro divides
    exact (show (∑ i ∈ parts, size i) % d = (t*r) % d from base).trans
      (eq.mpr (dvd_mul_of_dvd_left divides _))
