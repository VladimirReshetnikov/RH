import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrecisionLoss
import IPRADerivations.Core.IntegerBounds

/-! # Visibility of a section at positive precision

If LU is the identity modulo p^k in positive dimension, then
UL cannot vanish modulo the same modulus. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 17500

namespace LeanProofs.IPRA.Analysis.RationalMatrixValuation

open_ipra


open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalDivision (rationalEq_of_eq)
open RationalMatrixAlgebra
open RationalPrimeSumFloor (floor_of_equal)
open RationalPrimeValuationOrder (value_one)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p k m h L U : PTm n}

theorem identity_visible (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] neg (bound p (identityMat m) m m (ZT.ofNat k)) := by
  ipra_enter [small] with [hp,hk,hm]
  have cell := cell_bound small (show _ ⊢[PRAAx] lt zero m from hm) hm
  have low := floor_of_equal _ _ _ _ hp
    (rationalEq_of_eq (identityMat_diag m zero zero hm hm (.eqRefl _)).eqSymm) cell
  have unit := value_one _ hp
  have h := IntOrder.zle_congr_eq (ZT.eq_refl _) unit.andE₂ (low.impE unit.andE₁)
  exact le_lt_absurd _ (ZT.le_of_ofNat_le h) hk

theorem section_visible (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (hm : Γ ⊢[PRAAx] le one m)
    (il : Γ ⊢[PRAAx] integralRect p L m h) (iu : Γ ⊢[PRAAx] integralRect p U h m)
    (norm : Γ ⊢[PRAAx] modAt p k (matMul L U m h m) (identityMat m) m m) :
    Γ ⊢[PRAAx] neg (bound p (matMul U L h m h) h h (ZT.ofNat k)) := by
  ipra_enter [small] with [hp,hk,hm,il,iu,norm]
  have step := of_equal hp (matEq_symm (matMul_assoc _ _ _ _ _ _ _))
    (integral_right hp small iu)
  have u := of_equal hp (matEq_symm (matMul_id_right _ _ _)) (transfer hp step (leftAt hp iu norm))
  exact (identity_visible hp hk hm).impE (transfer hp (integral_left hp il u) norm)

#print axioms identity_visible
#print axioms section_visible

end LeanProofs.IPRA.Analysis.RationalMatrixValuation
