import IPRADerivations.Analysis.LinearAlgebra.Local.RationalMonomial

/-! # Orbit products of monomials with varying exponent rows -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1700000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalCyclicProduct (actionProduct subst_actionProduct)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def orbitData (E e d q z : PTm n) := seedData E e d q z

def orbitRow (V : PTm 2) (A : PTm 3) : PTm 2 :=
  let h := fstT (var 1)
  let r := sndT (var 1)
  monomial V A (fstT h) (sndT h) (fstT r) (fstT (sndT r)) (var 0) (sndT (sndT r))

def orbitMonomial (V : PTm 2) (A : PTm 3) (E e S d q k z : PTm n) :=
  actionProduct (orbitRow V A) E e S d (orbitData E e d q z) k

ipra_subst orbitData [subst_seedData]
ipra_subst orbitMonomial [subst_actionProduct,subst_orbitData]

theorem orbitRow_at (V : PTm 2) (A : PTm 3) (E e d q i z : PTm n) :
    Γ ⊢[PRAAx] inst2 (orbitRow V A) i (orbitData E e d q z) ≐ monomial V A E e d q i z := by
  ipra_eval! [orbitRow,orbitData,seedData,subst_monomial]

#print axioms subst_orbitData
#print axioms subst_orbitMonomial
#print axioms orbitRow_at

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
