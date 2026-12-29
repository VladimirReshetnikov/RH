import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedShearLift
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedShearReversal

/-! # Opposite lifts cancel at the working precision

Packing the integer representatives recovers both words. Their sum
therefore vanishes modulo p^k, also after multiplying on both sides
by integral frame matrices. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 19500

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra
open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalBlockTriangular (matAdd zeroMat integralRect_matAdd integralRect_zeroMat)
open RationalMatrixAlgebra (integralRect)
open RationalMatrixValuation (modAt leftAt rightAt congrAt)
open RationalRadicalConjugacy (embed)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p k z m b r B U : PTm n}

theorem rationalLift_opposite (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (hz : Γ ⊢[PRAAx] lt z (size (pw p k) b r)) :
    let P := pw p k
    let X := rationalLift P b r z
    let X' := rationalLift P b r (sub P b r zero z)
    Γ ⊢[PRAAx] modAt p k (matAdd X' X b r) (zeroMat b r) b r := by
  intro P X X'
  have h := le_trans (le_trans Common.one_le_two hp.andE₁) (le_base_pw hk)
  have ix := integral_rationalLift P b r z hp
  have ix' := integral_rationalLift P b r (sub P b r zero z) hp
  have x := localPack_rationalLift_self hp hz
  have x' := localPack_rationalLift_self hp (sub_lt b r zero z h)
  refine modAt_of_localPack_eq hp (integralRect_matAdd _ _ _ _ _ hp ix' ix)
    (integralRect_zeroMat p b r hp) ?_
  exact ipra_chain [localPack_add k hp ix' ix, add_eq P b r x' x, opposite_add b r z h,
    ← localPack_zero k b r hp]

theorem embed_rationalLift_opposite (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (ib : Γ ⊢[PRAAx] integralRect p B m b) (iu : Γ ⊢[PRAAx] integralRect p U r m)
    (hz : Γ ⊢[PRAAx] lt z (size (pw p k) b r)) :
    let P := pw p k
    let X := rationalLift P b r z
    let X' := rationalLift P b r (sub P b r zero z)
    Γ ⊢[PRAAx] modAt p k (matAdd (embed B U X' m b r) (embed B U X m b r) m m)
      (zeroMat m m) m m := by
  dsimp only
  unfold embed
  refine congrAt hp (rightAt hp (leftAt hp ib (rationalLift_opposite hp hk hz)) iu) ?_ ?_
  · ipra_mat_expr
  · ipra_mat_expr

#print axioms rationalLift_opposite
#print axioms embed_rationalLift_opposite

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
