import IPRADerivations.Analysis.Polynomials.Horner.MultivariateMatrices.Congruence

/-!
# Translating matrix-valued points by the identity

Add I to the first t coordinates. After t increments the next
step changes only coordinate t, including for empty prefixes.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 17000

namespace LeanProofs.IPRA.Analysis.RationalMatrixHorner.Multivariate

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open RationalBlockTriangular (matAdd subst_matAdd)
open RationalMatrixAlgebra
open RationalTableExt (sameList)

variable {n : ℕ} {Γ : List (Fm PTm n)} {m X s t i : PTm n}

private def coordinate (m X t i : PTm n) :=
  condVal (isLt i t) (matAdd (identityMat m) (entry X i) m m) (entry X i)
ipra_subst coordinate [subst_condVal,subst_isLt,subst_matAdd,subst_identityMat,subst_entry]

private def body : PTm 2 :=
  let x := var (n := 2) 1
  coordinate (fstT x) (fstT (sndT x)) (sndT (sndT x)) (var 0)

def increment (m X s t : PTm n) := sequence body s (pairT m (pairT X t))
ipra_subst increment [subst_sequence]

private theorem decode (m X t : PTm n) (hi : Γ ⊢[PRAAx] lt i s) :
    Γ ⊢[PRAAx] entry (increment m X s t) i ≐ coordinate m X t i := by
  refine (sequence_decode _ hi).eqTrans ?_
  ipra_eval [body,subst_coordinate]

theorem increment_early (m X : PTm n) (hi : Γ ⊢[PRAAx] lt i s) (h : Γ ⊢[PRAAx] lt i t) :
    Γ ⊢[PRAAx] entry (increment m X s t) i ≐ matAdd (identityMat m) (entry X i) m m :=
  (decode _ _ _ hi).eqTrans (condVal_one (isLt_of_lt h))

theorem increment_late (m X : PTm n) (hi : Γ ⊢[PRAAx] lt i s) (h : Γ ⊢[PRAAx] le t i) :
    Γ ⊢[PRAAx] entry (increment m X s t) i ≐ entry X i :=
  (decode _ _ _ hi).eqTrans (condVal_zero (isLt_of_le h))

theorem increment_at (m X : PTm n) (hi : Γ ⊢[PRAAx] lt i s) :
    Γ ⊢[PRAAx] entry (increment m X s s) i ≐ matAdd (identityMat m) (entry X i) m m :=
  increment_early _ _ hi hi

theorem increment_zero (m X s : PTm n) :
    Γ ⊢[PRAAx] sameList (increment m X s zero) X s := by
  unfold sameList
  ipra_enter [hi] using [subst_entry,subst_increment]
  exact increment_late _ _ hi (zero_le _)

theorem increment_next (m X : PTm n) (ht : Γ ⊢[PRAAx] lt t s) :
    Γ ⊢[PRAAx] entry (increment m X s (succ t)) t ≐
      matAdd (identityMat m) (entry (increment m X s t) t) m m := by
  refine (increment_early m X ht (Common.lt_succ_of_le (le_refl t))).eqTrans ?_
  ipra_rw [increment_late m X ht (le_refl t)] using [subst_matAdd]

theorem increment_outside (m X s t : PTm n) :
    Γ ⊢[PRAAx] outside (increment m X s t) (increment m X s (succ t)) s t := by
  unfold outside
  ipra_enter [hi,ne] using [subst_entry,subst_increment,neg]
  ipra_cases Order.lt_or_gt_of_ne ne as [early,late] with [hi]
  · exact (increment_early _ _ hi early).eqTrans
      (increment_early _ _ hi (Common.lt_succ_of_le (le_of_lt early))).eqSymm
  · exact (increment_late _ _ hi (le_of_lt late)).eqTrans (increment_late _ _ hi late).eqSymm

#print axioms increment_early
#print axioms increment_late
#print axioms increment_at
#print axioms increment_zero
#print axioms increment_next
#print axioms increment_outside

end LeanProofs.IPRA.Analysis.RationalMatrixHorner.Multivariate
