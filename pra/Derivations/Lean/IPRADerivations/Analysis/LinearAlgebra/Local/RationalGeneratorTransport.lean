import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTracePowerColumns
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPowerTransportField
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalRadicalStep
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRestrictedTraces

/-! # Transport of a power basis from one generator identity

The regular representation of the i-th basis vector is the i-th
power of the generator. Hence an equality of the two generator
actions suffices to transport the field property. -/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 950000

namespace LeanProofs.IPRA.Analysis.RationalRegularTransport

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open RationalBlockAlgebraDeterminant (isRatField)
open RationalCyclicAction (power subst_power power_intertwine)
open RationalMatrixAlgebra
open RationalMatrixValuation (regular_power)
open RationalMetricGraph (powerBasis subst_powerBasis generator_column regular_entry)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalStarAlgebraTraceForm (isRatAlg subst_isRatAlg regRep_stdCol regRep_congr_matEq
  isCommRatAlg inRegAlg stdCol subst_stdCol)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E F a T J d i : PTm n}

theorem entry_power (alg : Γ ⊢[PRAAx] isRatAlg E (stdCol d zero) d)
    (basis : Γ ⊢[PRAAx] powerBasis E d) (hd : Γ ⊢[PRAAx] lt one d)
    (hi : Γ ⊢[PRAAx] lt i d) :
    Γ ⊢[PRAAx] matEq (entry E i) (power (entry E one) d i) d d := by
  have reg := regular_power i alg (regular_entry alg hd)
  exact matEq_symm (matEq_trans reg (matEq_trans
    (regRep_congr_matEq (generator_column basis hi)) (regRep_stdCol E d i hi)))

theorem powerTransport_of_generator (alg : Γ ⊢[PRAAx] isRatAlg E (stdCol d zero) d)
    (basis : Γ ⊢[PRAAx] powerBasis E d) (hd : Γ ⊢[PRAAx] lt one d)
    (eq : Γ ⊢[PRAAx] matEq (matMul T J d d d) (matMul J (entry E one) d d d) d d) :
    Γ ⊢[PRAAx] powerTransport E J T d := by
  unfold powerTransport
  ipra_enter [hi] with [alg,basis,hd,eq] using [subst_isRatAlg,subst_stdCol,subst_powerBasis,
    subst_matEq,subst_matMul,subst_entry,subst_power]
  exact matEq_trans (matMul_congr_right _ _ _ _ (entry_power alg basis hd hi))
    (matEq_symm (power_intertwine _ eq))

theorem field_of_generator (src : Γ ⊢[PRAAx] isCommRatAlg E (stdCol d zero) d)
    (basis : Γ ⊢[PRAAx] powerBasis E d) (hd : Γ ⊢[PRAAx] lt one d)
    (fld : Γ ⊢[PRAAx] isRatField F a d) (reg : Γ ⊢[PRAAx] inRegAlg F a d T)
    (pj : Γ ⊢[PRAAx] nonzero (determinant J d))
    (eq : Γ ⊢[PRAAx] matEq (matMul T J d d d) (matMul J (entry E one) d d d) d d) :
    Γ ⊢[PRAAx] isRatField E (stdCol d zero) d :=
  field_of_powerTransport src fld reg pj (powerTransport_of_generator src.andE₁ basis hd eq)

#print axioms entry_power
#print axioms powerTransport_of_generator
#print axioms field_of_generator

end LeanProofs.IPRA.Analysis.RationalRegularTransport
