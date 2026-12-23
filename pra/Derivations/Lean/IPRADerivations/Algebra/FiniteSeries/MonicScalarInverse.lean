import IPRADerivations.Algebra.FiniteSeries.MonicUnitAction
import IPRADerivations.Algebra.FiniteSeries.MonicParameter
import IPRADerivations.Algebra.FiniteAlgebra.Monic.BasisProjection
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.VectorScaling

/-! # Reading the inverse of a scalar in a monic algebra

The constant coordinate of an inverse vector in the quotient
is an inverse of the original scalar modulo q. Thus the scalar
avoids every nontrivial divisor of q. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000

namespace LeanProofs.IPRA.Algebra.FiniteSeries.MonicCoefficients

open_ipra
open Coefficients
open LeanProofs.IPRA.Algebra.FiniteAlgebra (basis_at)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (scalar_vector_at)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)

variable [Coefficients] [MonicCoefficients] [CoordinateCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem scalar_inverse_at_zero (q F R S u V : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (inv : Γ ⊢[PRAAx] coeffMul q F R S (coeffScale q F u (coeffUnit q F R S)) V ≐
      coeffUnit q F R S) :
    Γ ⊢[PRAAx] rem (u * entry V zero) q ≐ one := by
  have pos := le_trans Common.one_le_two hq
  have scaled : Γ ⊢[PRAAx] coeffScale q F u V ≐ coeffUnit q F R S := by
    refine Prf.eqTrans ?_ inv
    refine Prf.eqSymm ((coeff_scalar_left _ _ _ _ _ _ _ pos).eqTrans ?_)
    refine (scalar_right_congr q F u (monic_unit_action q F R S V hq hF hR)).eqTrans ?_
    refine (scale_mul _ _ _ _ _ pos).eqTrans ?_
    ipra_rw [Common.mul_one_right] using [subst_coeffScale]
  rw [CoordinateCoefficients.coordinate_scale] at scaled
  refine (scalar_vector_at q F u V zero hF).eqSymm.eqTrans ?_
  refine (entry_congr (scaled.eqTrans (unit_basis q F R S hq hF hR)) (.eqRefl zero)).eqTrans ?_
  exact (basis_at q F zero zero hq hF).eqTrans (eqb_of_eq (.eqRefl zero))

theorem packet_scalar_unit (q p D I R S u V : PTm n)
    (packet : Γ ⊢[PRAAx] parameterPacket q p D I R S (coeffScale q D u (coeffUnit q D R S)) V) :
    Γ ⊢[PRAAx] neg (dvd p u) := by
  unfold parameterPacket at packet
  ipra_rcases packet as ⟨hp,hq,div,_,_,dim,hR,_,_,inv⟩
  have read := scalar_inverse_at_zero q D R S u V hq (le_trans Common.one_le_two dim) hR inv
  refine .impI ((Common.not_dvd_one hp.wk).impE ?_)
  exact (rem_of_eq read.wk.eqSymm).eqTrans
    ((rem_rem_of_dvd div.wk).eqTrans (dvd_mul_all (entry V zero) Prf.hyp0))

#print axioms scalar_inverse_at_zero
#print axioms packet_scalar_unit

end LeanProofs.IPRA.Algebra.FiniteSeries.MonicCoefficients
