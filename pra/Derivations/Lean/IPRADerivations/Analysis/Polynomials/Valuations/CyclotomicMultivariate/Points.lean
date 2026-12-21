import IPRADerivations.Analysis.Polynomials.Valuations.CyclotomicPowers.Norm
import IPRADerivations.Analysis.Polynomials.Horner.MultivariateMatrices.Isolation

/-!
# Updating the variables of an ordered polynomial

The table R records the level and column selected at each step.
Coordinates are processed from right to left. Consequently all the
later variables at the next step are already powers of roots, and
commute with every original point that commutes with I−U.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 21000

namespace LeanProofs.IPRA.Analysis.Polynomials.Valuations.CyclotomicMultivariate

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open CyclotomicAverage (root subst_root)
open CyclotomicPowers (argument subst_argument)
open RationalCyclicAction (difference commutes commute_id commute_difference commute_power flip)
open private commute_sub from IPRADerivations.Analysis.LinearAlgebra.Local.RationalCyclotomicGrid
open RationalMatrixTraceAndProjectors (matSub_sub_cancel)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {p U m H X s R j t i k A : PTm n}

theorem commute_generator (a : Γ ⊢[PRAAx] commutes A (difference U m) m) :
    Γ ⊢[PRAAx] commutes A U m := by
  have e := matSub_sub_cancel (Γ := Γ) (identityMat m) U m m
  exact matEq_trans (matMul_congr_right _ _ _ _ (matEq_symm e))
    (matEq_trans (commute_difference a) (matMul_congr_left _ _ _ _ e))

theorem commute_argument (p H h i j : PTm n)
    (a : Γ ⊢[PRAAx] commutes A (difference U m) m) :
    Γ ⊢[PRAAx] commutes A (argument (root p U m H h i) m j) m :=
  flip (commute_sub (flip (commute_power _ (commute_power _ (commute_power _
    (commute_generator a))))) (flip (commute_id _ _)))

def coordinate (s t : PTm n) := monus s (succ t)
ipra_subst coordinate

theorem coordinate_lt (ht : Γ ⊢[PRAAx] lt t s) :
    Γ ⊢[PRAAx] lt (coordinate s t) s := Common.monus_succ_lt _ _ ht

theorem coordinate_twice (ht : Γ ⊢[PRAAx] lt t s) :
    Γ ⊢[PRAAx] coordinate s (coordinate s t) ≐ t := by
  unfold coordinate
  ipra_rw [← Common.monus_succ_of_lt ht,Common.monus_monus_of_le (le_of_lt ht)]

theorem coordinate_anti (hi : Γ ⊢[PRAAx] lt i s) (a : Γ ⊢[PRAAx] lt k i) :
    Γ ⊢[PRAAx] lt (coordinate s i) (coordinate s k) := by
  unfold coordinate
  ipra_le sl a with natEq (eq_add_of_le hi) - natEq (eq_add_of_le (lt_of_lt_of_le a (le_of_lt hi)))

def chosen (p U m H R t : PTm n) :=
  let q := entry R (succ t)
  root p U m H (fstT q) (sndT q)
ipra_subst chosen [subst_root,subst_entry]

def atPoint (p U m H X s R j t i : PTm n) :=
  let u := coordinate s i
  condVal (isLt u t) (argument (chosen p U m H R u) m j) (entry X i)
ipra_subst atPoint [subst_condVal,subst_isLt,subst_argument,subst_chosen,subst_entry,subst_coordinate]

private def body : PTm 2 :=
  let a := fstT (var (n := 2) 1)
  let b := fstT (sndT (var (n := 2) 1))
  let c := sndT (sndT (var (n := 2) 1))
  atPoint (fstT (fstT a)) (sndT (fstT a)) (fstT (sndT a)) (sndT (sndT a))
    (fstT b) (sndT b) (fstT c) (fstT (sndT c)) (sndT (sndT c)) (var 0)

def points (p U m H X s R j t : PTm n) :=
  sequence body s (pairT (pairT (pairT p U) (pairT m H)) (pairT (pairT X s) (pairT R (pairT j t))))
ipra_subst points [subst_sequence]

theorem point_at (p U m H X R j t : PTm n) (hi : Γ ⊢[PRAAx] lt i s) :
    Γ ⊢[PRAAx] entry (points p U m H X s R j t) i ≐ atPoint p U m H X s R j t i := by
  refine (sequence_decode _ hi).eqTrans ?_
  ipra_eval [body,subst_atPoint]

theorem point_old (p U m H X R j : PTm n) (hi : Γ ⊢[PRAAx] lt i s)
    (a : Γ ⊢[PRAAx] le t (coordinate s i)) :
    Γ ⊢[PRAAx] entry (points p U m H X s R j t) i ≐ entry X i :=
  (point_at _ _ _ _ _ _ _ _ hi).eqTrans (condVal_zero (isLt_of_le a))

theorem point_new (p U m H X R j : PTm n) (hi : Γ ⊢[PRAAx] lt i s)
    (a : Γ ⊢[PRAAx] lt (coordinate s i) t) :
    Γ ⊢[PRAAx] entry (points p U m H X s R j t) i ≐
      argument (chosen p U m H R (coordinate s i)) m j :=
  (point_at _ _ _ _ _ _ _ _ hi).eqTrans (condVal_one (isLt_of_lt a))

#print axioms commute_generator
#print axioms commute_argument
#print axioms coordinate_lt
#print axioms coordinate_twice
#print axioms coordinate_anti
#print axioms point_at
#print axioms point_old
#print axioms point_new

end LeanProofs.IPRA.Analysis.Polynomials.Valuations.CyclotomicMultivariate
