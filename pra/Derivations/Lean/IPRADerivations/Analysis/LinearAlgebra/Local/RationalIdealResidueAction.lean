import IPRADerivations.Analysis.LinearAlgebra.Local.RationalBorderValuation
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIdealMemberResidue
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntegralResidueLift

/-! # The residue action of an element of an ideal

If an ideal contains p and the multiplier, it contains every integral
representative of the product with a p-integral column modulo p.
-/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalMatrixValuation

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalCosetCode (latticeMem)
open RationalCoupled (algMul_comm)
open RationalIntegralBlocks (integerRect integer_mul integral_of_integer)
open RationalIntegralRepresentation (orderData fullIdeal integer_product ideal_left member_of_residue)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat)
open RationalSignedInteger (natCode)
open RationalStarAlgebraTraceForm (algCoords inRegAlg)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p E a h D K A Y Z : PTm n}

theorem ideal_residue_action (hp : Γ ⊢[PRAAx] prime p)
    (ord : Γ ⊢[PRAAx] orderData E a h D) (k : Γ ⊢[PRAAx] fullIdeal E K h)
    (pk : Γ ⊢[PRAAx] latticeMem K h (scaleMat (natCode p) a h one))
    (ra : Γ ⊢[PRAAx] inRegAlg E a h A) (ia : Γ ⊢[PRAAx] integerRect A h h)
    (ak : Γ ⊢[PRAAx] latticeMem K h (algCoords A a h))
    (iy : Γ ⊢[PRAAx] integralRect p Y h one) (iz : Γ ⊢[PRAAx] integerRect Z h one)
    (eq : Γ ⊢[PRAAx] modAt p one (matMul A Y h h one) Z h one) :
    Γ ⊢[PRAAx] latticeMem K h Z := by
  obtain ⟨B,b⟩ := integer_lift hp iy
  have coords := integer_mul ia ord.andE₂.andE₂.andE₁
  have prod := integer_product ord.andE₂.andE₁ b.andE₁ coords
  have mem := ideal_left ord k b.andE₁ coords ak
  have act := matEq_trans (matMul_congr_left B h h one ra)
    (algMul_comm ord.andE₁.andE₁ (algCoords A a h) B)
  have lift := leftAt hp (integral_of_integer hp ia) b.andE₂
  exact member_of_residue ord k (le_trans Common.one_le_two hp.andE₁) pk prod mem iz
    ((rectKey_iff_modAt hp iz prod).iffMpr
      (transAt hp (symmAt hp eq) (transAt hp lift (eqAt hp act))))

#print axioms ideal_residue_action

end LeanProofs.IPRA.Analysis.RationalMatrixValuation
