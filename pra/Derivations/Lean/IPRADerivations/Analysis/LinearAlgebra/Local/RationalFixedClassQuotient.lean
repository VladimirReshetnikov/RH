import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIdealMapFactor
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalTwistedLattice
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalStabilizerQuotient
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalTwistedOrbit
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalActionNorm

/-! # Integrality of the cyclic quotient stabilizing a full ideal -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalCyclicProduct
open RationalIntegralBlocks (integerRect)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat)
open RationalSignedInteger (natCode)
open RationalIntegralBlocks (integer_power)
open RationalMatrixScaling (scaleMat_mul_right)
open RationalStarAlgebraTraceForm (regRep)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {S n L U b W : PTm 1}

def orbitQuotientValue (p : OrderProgram) (S n U b : PTm 1) :=
  divideVector (orbitProduct p.E p.e S p.d U n) p.d (pw b n)

theorem PeriodicAction.integral_quotient (t : PeriodicAction M x p S n)
    (maximal : p.Maximal M x) (a : fullIdeal p.E L p.d ∈ theory M x)
    (iu : integerRect U p.d one ∈ theory M x) (hb : le one b ∈ theory M x)
    (map : MapsIdeal M x L (scaleMat (natCode b) L p.d p.d) p.d (twistedMatrix p.E S p.d U)) :
    let η := orbitQuotientValue p S n U b
    integerRect η p.d one ∈ theory M x ∧
      matEq (orbitProduct p.E p.e S p.d U n) (scaleMat (natCode (pw b n)) η p.d one)
        p.d one ∈ theory M x := by
  let Z := orbitProduct p.E p.e S p.d U n
  have ord := t.source
  have bL := ipra_fact [ord,a,hb] => dilation_full ord a hb
  have ip := ipra_fact [ord,is' := t.integral,iu] => twisted_integer ord.andE₂.andE₁ is' iu
  obtain ⟨iw,eq⟩ := MapsIdeal.factor map ord a bL ip
  have iz := ipra_fact [ord,is' := t.integral,iu] =>
    orbitProduct_integer n ord.andE₂.andE₁ ord.andE₂.andE₂.andE₁ is' iu
  refine maximal.stabilizer_quotient a iz (ipra_fact [hb] => pw_one_le hb n)
    (ipra_fact [iw] => integer_power n iw) ?_
  ipra_derive [ord,act := t.action,per := t.period,eq]
  have full := ipra_chain matEq_trans [
    twisted_power U n ord.andE₁.andE₁ act,
    matMul_congr_right (regRep p.E p.d Z) p.d p.d p.d per,
    matMul_id_right _ _ _]
  have step := matEq_trans eq (scaleMat_mul_right (natCode b) L _ p.d p.d p.d)
  exact ipra_chain matEq_trans [
    matMul_congr_left L p.d p.d p.d (matEq_symm full),
    twisted_lattice n step,
    matEq_symm (scaleMat_mul_right _ _ _ _ _ _)]

#print axioms PeriodicAction.integral_quotient

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
