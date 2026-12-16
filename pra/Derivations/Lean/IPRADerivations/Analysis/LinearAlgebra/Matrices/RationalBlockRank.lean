import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockInvariant
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRankRestriction
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSelectedRange
import IPRADerivations.DiophantineNumberTheory.ProjectiveVectorUnique
import IPRADerivations.Foundations.BoundedInductTactic

/-! # Rank and nullity over a field in the regular representation

The block scan gives a retraction onto the image. Comparing its
trace with the rational column projector counts each successful
pivot exactly h times, for every positive definite target metric.
The field axiom is a fixed premise outside the bounded induction. -/

set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 14500

namespace LeanProofs.IPRA.Analysis.RationalBlockRank

open_ipra
open LeanProofs.IPRA.DiophantineNumberTheory.ProjectiveVectorUnique (mul_of_add)
open RationalBlockAlgebraDeterminant
open RationalDivision (rationalEq_of_eq)
open RationalIndependentColumns (selectedRank nullity rank_nullity trace_of_retraction)
open RationalOrthogonalBasis (natCode_inj)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {E a A G u v h i : PTm n}

def count (A u v h : PTm n) := sndT (scan A u v h v)
ipra_subst count [subst_scan]

theorem invariant (field : Γ ⊢[PRAAx] isRatField E a h)
    (ha : Γ ⊢[PRAAx] isBlockAlgMat E a u v h A)
    (hi : Γ ⊢[PRAAx] le i v) :
    Γ ⊢[PRAAx] good E a A u v h i (scan A u v h i) := by
  ipra_binduct_upto i using [subst_good,subst_scan]
  · exact start _ _ _ _ _ _
  · ipra_step [ih,hj] with [field,ha,hi] using
      [subst_good,subst_scan,subst_isRatField,subst_isBlockAlgMat]
    ipra_rw [scan_succ] using [subst_good]
    exact advance field ha (le_trans hj hi) ih

theorem rank (field : Γ ⊢[PRAAx] isRatField E a h)
    (ha : Γ ⊢[PRAAx] isBlockAlgMat E a u v h A)
    (sym : Γ ⊢[PRAAx] symmetric G (u*h)) (piv : Γ ⊢[PRAAx] positivePivots G (u*h)) :
    Γ ⊢[PRAAx] selectedRank G A (u*h) (v*h) ≐ h*count A u v h := by
  have full := invariant field ha (le_refl v)
  have trace := trace_of_retraction _ _ _ _ _ sym piv (fixes_all full.andE₂.andE₁)
  exact natCode_inj (rationalEq_of_eq (trace.eqSymm.eqTrans full.andE₂.andE₂.andE₂))

theorem kernel (field : Γ ⊢[PRAAx] isRatField E a h)
    (ha : Γ ⊢[PRAAx] isBlockAlgMat E a u v h A)
    (sym : Γ ⊢[PRAAx] symmetric G (u*h)) (piv : Γ ⊢[PRAAx] positivePivots G (u*h)) :
    Γ ⊢[PRAAx] nullity G A (u*h) (v*h) ≐ h*monus v (count A u v h) :=
  mul_of_add ((mul_comm h v).eqTrans ((rank_nullity A (v*h) sym piv).eqTrans
    (congrAdd (rank field ha sym piv) (.eqRefl _))))

#print axioms invariant
#print axioms rank
#print axioms kernel

end LeanProofs.IPRA.Analysis.RationalBlockRank
