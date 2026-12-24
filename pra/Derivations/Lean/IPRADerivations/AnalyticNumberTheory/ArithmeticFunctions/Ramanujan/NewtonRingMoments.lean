import IPRADerivations.Algebra.FiniteAlgebra.CyclicScaleReduction
import IPRADerivations.Algebra.FiniteSeries.BinomialSquareTerms
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.NewtonRingSequence

/-! # The first three odd Newton rows in terms of a single vector

Compute the binomial recurrence in the quotient by derivable equality,
then recover exact iPRA identities between the packed vectors. The
dimension remains a free term in all three identities. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.AnalyticNumberTheory.NewtonNormalized

open_ipra
open LeanProofs.IPRA.Algebra.FiniteAlgebra
open LeanProofs.IPRA.Algebra.FiniteSeries.BinomialSquare (q_one q_three q_five)
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Analysis.RationalAlgebra (minusOne subst_minusOne)
open LeanProofs.IPRA.Analysis.RationalSignedInteger (natCode)
open LeanProofs.IPRA.PTm (num)
open CyclicRing (times subst_times ofVector of_add of_neg of_times of_nat_scale of_exact
  reduce_product reduce_add reduce_scale)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N : PTm n}

def moment (N : PTm n) :=
  let R := projected N zero
  rationalAdd N R (rationalScale N minusOne (times N R R))
ipra_subst moment [subst_rationalAdd,subst_projected,subst_rationalScale,subst_minusOne,subst_times]

theorem of_moment (Γ : List (Fm PTm n)) (N : PTm n) :
    ofVector Γ N (moment N) = BinomialSquare.D (q Γ N) := by
  unfold moment BinomialSquare.D
  dsimp only
  rw [of_add,of_neg,of_times,q_eq,show (num 0 : PTm n) = zero from rfl]
  ring

theorem moment_one (hn : Γ ⊢[PRAAx] le two N) :
    Γ ⊢[PRAAx] projected N one ≐ rationalScale N minusOne (moment N) := by
  refine of_exact Γ N (reduce_product _ _ _ _) (reduce_scale _ _ _) ?_
  rw [of_neg,of_moment]
  exact (q_eq Γ N 1).symm.trans (q_one (row hn))

theorem moment_three (hn : Γ ⊢[PRAAx] le two N) :
    let X := moment N
    Γ ⊢[PRAAx] rationalAdd N (projected N (num 3)) X ≐
      rationalScale N (natCode (num 6)) (times N X X) := by
  dsimp only
  refine of_exact Γ N (reduce_add _ _ _) (reduce_scale _ _ _) ?_
  rw [of_add,of_nat_scale,of_times,of_moment,← q_eq,q_three (row hn)]
  ring

theorem moment_five (hn : Γ ⊢[PRAAx] le two N) :
    let X := moment N
    let Y := times N X X
    Γ ⊢[PRAAx] rationalAdd N (rationalAdd N (projected N (num 5)) X)
      (rationalScale N (natCode (num 120)) (times N Y X)) ≐
      rationalScale N (natCode (num 30)) Y := by
  dsimp only
  refine of_exact Γ N (reduce_add _ _ _) (reduce_scale _ _ _) ?_
  rw [of_add,of_add,of_nat_scale,of_nat_scale,of_times,of_times,of_moment,← q_eq,q_five (row hn)]
  ring

#print axioms of_moment
#print axioms moment_one
#print axioms moment_three
#print axioms moment_five

end LeanProofs.IPRA.AnalyticNumberTheory.NewtonNormalized
