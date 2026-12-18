import IPRADerivations.Combinatorics.WeightedTests.ResidueIncidence
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedFrobeniusAdjoint
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedIntertwinerCount

/-! # Equinumerosity of intertwiners for transposed operators -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot (coincidenceTests coincidence_count exactTests equal_kernels)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p m d S T X Y : PTm n}

/-- Test the intertwining equation for X against a second rectangle Y. -/
def homPair : PTm 3 :=
  let a := fstT (var 2)
  let p := fstT a
  let m := fstT (sndT a)
  let d := sndT (sndT a)
  let b := sndT (var 2)
  eqb (frobenius p m d (var 1) (mul p m m d (fstT b) (var 0)))
    (frobenius p m d (var 1) (mul p m d d (var 0) (sndT b)))

theorem homPair_at (p m d S T X Y : PTm n) :
    Γ ⊢[PRAAx] inst3 homPair X Y (homData p m d S T) ≐
      eqb (frobenius p m d Y (mul p m m d S X)) (frobenius p m d Y (mul p m d d X T)) := by
  unfold homData shape
  ipra_eval [homPair,subst_frobenius,subst_eqb,subst_mul]

theorem homPair_adjoint (m d S T X Y : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] inst3 homPair X Y (homData p m d S T) ≐
      eqb (frobenius p m d X (mul p m m d (transpose p m m S) Y))
        (frobenius p m d X (mul p m d d Y (transpose p d d T))) :=
  (homPair_at _ _ _ _ _ _ _).eqTrans (Common.congrEqb
    ((frobenius_symm _ _ _ _ _).eqTrans (frobenius_left _ _ _ _ _ _ hp))
    ((frobenius_symm _ _ _ _ _).eqTrans (frobenius_right _ _ _ _ _ _ hp)))

private theorem homPair_count {F : PTm 2} {z : PTm n}
    (hp : Γ ⊢[PRAAx] prime p)
    (e : Γ ⊢[PRAAx] coincidenceTests F (size p m d) p (d*m) (mul p m m d S X) (mul p m d d X T) z) :
    let L := size p m d
    Γ ⊢[PRAAx] p * ap2 (sumF F) L z ≐ L + pred p * L * inst2 homTest X (homData p m d S T) := by
  have u := le_trans Common.one_le_two hp.andE₁
  exact (coincidence_count hp (size_eq _ _ _) (mul_lt _ _ _ _ _ u) (mul_lt _ _ _ _ _ u) e).eqTrans
    (congrAdd (.eqRefl _) (congrMul (.eqRefl _) (homTest_at _ _ _ _ _ _).eqSymm))

theorem homPair_rows (m d S T : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    let L := size p m d
    let z := homData p m d S T
    Γ ⊢[PRAAx] exactTests (oB homPair) homTest p L L z z := by
  unfold exactTests
  ipra_enter [_hx] with [hp] using [subst_size,subst_homData,subst_inst2]
  refine (congrMul (.eqRefl _) (oB_at _ _ _ _)).eqTrans (homPair_count hp ?_)
  unfold coincidenceTests
  ipra_enter [_hy] using [subst_homData,subst_size,subst_mul]
  rw [inst2_rowB]
  ipra_rw [fst_pair,snd_pair] using [subst_inst3]
  exact homPair_at _ _ _ _ _ _ _

theorem homPair_columns (m d S T : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    let L := size p m d
    Γ ⊢[PRAAx] exactTests (pB homPair) homTest p L L (homData p m d S T)
      (homData p m d (transpose p m m S) (transpose p d d T)) := by
  have u := le_trans Common.one_le_two hp.andE₁
  unfold exactTests
  ipra_enter [_hy] with [hp,u] using [subst_size,subst_homData,subst_inst2,subst_transpose]
  refine (congrMul (.eqRefl _) (pB_at _ _ _ _)).eqTrans (homPair_count hp ?_)
  unfold coincidenceTests
  ipra_enter [_hx] with [u] using [subst_homData,subst_size,subst_mul,subst_transpose]
  rw [inst2_colB]
  ipra_rw [fst_pair,snd_pair] using [subst_inst3]
  exact homPair_adjoint _ _ _ _ _ _ u

theorem homCount_transpose (m d S T : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] homCount p m d S T ≐ homCount p m d (transpose p m m S) (transpose p d d T) :=
  equal_kernels hp.andE₁ (zero_lt _ _ (le_trans Common.one_le_two hp.andE₁))
    (homPair_rows _ _ _ _ hp) (homPair_columns _ _ _ _ hp)

#print axioms homCount_transpose

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
