import IPRADerivations.Analysis.LinearAlgebra.Local.RationalActionProduct
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPowerFactor
import IPRADerivations.Core.EvalTactics

/-! # Monomials in a family of units with natural exponents -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1700000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalCyclicProduct (actionProduct subst_actionProduct)
open RationalMatrixAlgebra (identityMat subst_identityMat)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def seedData (E e d i z : PTm n) := pairT (pairT E e) (pairT d (pairT i z))

def seedFactor (V : PTm 2) (A : PTm 3) : PTm 2 :=
  let h := fstT (var 1)
  let r := sndT (var 1)
  let i := fstT (sndT r)
  let z := sndT (sndT r)
  powerValue (fstT h) (sndT h) (fstT r) (inst2 V (var 0) z) (inst3 A i (var 0) z)

/-- The product of the seed columns raised to the exponents in row i. -/
def monomial (V : PTm 2) (A : PTm 3) (E e d q i z : PTm n) :=
  actionProduct (seedFactor V A) E e (identityMat d) d (seedData E e d i z) q

ipra_subst seedData [subst_pairT]
ipra_subst monomial [subst_actionProduct,subst_identityMat,subst_seedData]

theorem seedFactor_at (V : PTm 2) (A : PTm 3) (E e d i j z : PTm n) :
    Γ ⊢[PRAAx] inst2 (seedFactor V A) j (seedData E e d i z) ≐
      powerValue E e d (inst2 V j z) (inst3 A i j z) := by
  ipra_eval! [seedFactor,seedData,subst_powerValue,subst_inst2,subst_inst3]

#print axioms subst_seedData
#print axioms subst_monomial

#print axioms seedFactor_at

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
