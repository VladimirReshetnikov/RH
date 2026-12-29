import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedIdentityBalance
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedSignedMass

/-! # Subtracting two balanced weight tables on a chart -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 21000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra
open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalMatrixAverages (traceDifferenceWeights subst_traceDifferenceWeights)
open RationalMatrixAlgebra (subst_isEq)

variable {n : ℕ} {Γ : List (Fm PTm n)} {W P Q : PTm 2}
  {p a m h z j w x y : PTm n}

theorem identityBalance.subtract (hp : Γ ⊢[PRAAx] prime p)
    (diff : Γ ⊢[PRAAx] traceDifferenceWeights W P Q (keyCount p a m h) w x y)
    (pos : Γ ⊢[PRAAx] identityBalance P p a m h z j x)
    (neg : Γ ⊢[PRAAx] identityBalance Q p a m h z j y) :
    Γ ⊢[PRAAx] identityBalance W p a m h z j w := by
  unfold identityBalance at pos neg ⊢
  ipra_enter [hx,code] with [hp,diff] using [Fermat.subst_prime,subst_traceDifferenceWeights,
    subst_keyCount,subst_isEq,subst_localPack,subst_pieceDepth,subst_keyMatrix,
    subst_identityMass,subst_keyPartner,subst_ap2]
  ipra_scope X _ _ shifting [p,a,m,h,z]
  have ep := (pos.allOpen.wk.wk.impE hx).impE code
  have en := (neg.allOpen.wk.wk.impE hx).impE code
  exact ipra_chain [sourceMass_subtract z' X hp diff, RationalDivision.subtract_congr ep en,
    ← targetMass_subtract z' (keyPartner p' a' m' h' z' X) hp diff]

#print axioms identityBalance.subtract

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
