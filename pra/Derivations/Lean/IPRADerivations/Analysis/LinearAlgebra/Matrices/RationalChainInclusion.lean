import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalChainDiagram
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalLiftValuation

/-! # Independence of the output columns of a restricted chain

The step determinants and scalar charges used to price a diagram also
certify that the map on its chosen input columns is injective. Only the
restricted chain needs full rank. -/

set_option autoImplicit false
set_option maxHeartbeats 960000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalChainVolume

open_ipra
open RationalFullRankSolver (fullColumns subst_fullColumns)
open RationalLiftChainExchange (LiftTriangle nodeBasis subst_nodeBasis nonzero_ratProd)
open RationalLiftCompression (full_of_gram)
open RationalMatrixAlgebra (matMul subst_matMul)
open RationalPrimeValuation (nonzero nonzero_multiply nonzero_power)
open RationalPrimeValuationOrder (nonzero_divide nonzero_of_nonzero_divide nonzero_of_rationalEq)
open RationalProductValues (regular)

variable {n : ℕ} {Γ : List (Fm PTm n)} {k E q m x : PTm n}

theorem volume_nonzero {A D : PTm 2} {c : PTm n} (k : PTm n)
    (a : Γ ⊢[PRAAx] regular A m x) (d : Γ ⊢[PRAAx] regular D m x)
    (hc : Γ ⊢[PRAAx] nonzero c) :
    Γ ⊢[PRAAx] nonzero (volume A D c k m x) :=
  nonzero_multiply (nonzero_power k (nonzero_divide hc (nonzero_ratProd A m x a)))
    (nonzero_ratProd D m x d)

theorem full_of_restricted {T : LiftTriangle} (h : Γ ⊢[PRAAx] nonzero (restricted T E k m x)) :
    Γ ⊢[PRAAx] fullColumns
      (matMul (nodeBasis T zero m x) E (T.dimAt zero m x) (T.d₀At x) k) (T.dimAt zero m x) k :=
  full_of_gram (nonzero_of_nonzero_divide h).andE₁

namespace Diagram

variable (X : Diagram)

def lifted (k E m x : PTm n) :=
  matMul (nodeBasis X.T zero m x) E (X.T.dimAt zero m x) (X.T.d₀At x) k

ipra_subst lifted [subst_matMul,subst_nodeBasis,LiftTriangle.subst_dimAt,LiftTriangle.subst_d₀At]

theorem ratio_nonzero (h : Γ ⊢[PRAAx] X.tests k E q m x)
    (d : Γ ⊢[PRAAx] regular X.D m x) :
    Γ ⊢[PRAAx] nonzero (X.ratio E m x) := by
  have v := X.factorization h
  exact nonzero_of_rationalEq (volume_nonzero k v.andE₁ d v.andE₂.andE₁) v.andE₂.andE₂

theorem lifted_full (h : Γ ⊢[PRAAx] X.tests k E q m x)
    (d : Γ ⊢[PRAAx] regular X.D m x) :
    Γ ⊢[PRAAx] fullColumns (X.lifted k E m x) (X.T.dimAt zero m x) k := by
  ipra_rw [← h.andE₁] using [subst_fullColumns,subst_lifted]
  exact full_of_restricted (X.ratio_nonzero h d)

#print axioms volume_nonzero
#print axioms full_of_restricted
#print axioms ratio_nonzero
#print axioms lifted_full

end Diagram
end LeanProofs.IPRA.Analysis.RationalChainVolume
