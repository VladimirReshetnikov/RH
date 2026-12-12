import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborCramerProduct
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborRowTests

/-! Convert the determinant clearing law to a natural denominator.
Both orientations are allowed, so there is no need to choose the
sign of any marked basis. -/

set_option autoImplicit false
set_option maxHeartbeats 125000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborCramerClearing

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianScalarDeterminant (scalarDet subst_scalarDet)
open GaussianPolynomialDeterminantTerms (subst_cell)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open GaussianRationalRightInverseRank (identityCells subst_identityCells)
open GaussianRationalHorner (qmul)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReciprocalHorner (qmul_associative)
open SourceCoefficientReductionSignedScalar (signed subst_signed signed_mul signed_congr)
open SpreadNeighborClearing (clear subst_clear)
open SpreadNeighborIntegral (integer integral subst_integer subst_integral)
open SpreadNeighborCoprimeClearing (replace)
open SpreadNeighborCramerColumn (cramer)

variable {n : ℕ} {Γ : List (Fm PTm n)} {X G D N u x : PTm n}

def magnitude (X N D : PTm n) :=
  (scalarDet X N ≐ signed D zero) ⋎ (scalarDet X N ≐ signed zero D)

ipra_subst magnitude [subst_scalarDet,subst_signed]

theorem negative (h : Γ ⊢[PRAAx] integer (qmul (signed zero D) x)) :
    Γ ⊢[PRAAx] integer (clear x D) := by
  have e : Γ ⊢[PRAAx] qmul (signed zero one) (signed zero D) ≐ signed D zero :=
    (signed_mul _ _ _ _).eqTrans (signed_congr (by ipra_ring))
  exact replace ((qmul_associative _ _ _).eqSymm.eqTrans
    ((qmul_congr e (.eqRefl _)).eqTrans (qmul_commutative _ _)))
    (SpreadNeighborIntegralProduct.multiply (SpreadNeighborDiscriminantScalar.integer_signed _ _) h)

theorem clear_entry (v : Γ ⊢[PRAAx] magnitude X N D)
    (h : Γ ⊢[PRAAx] integer (qmul (scalarDet X N) x)) :
    Γ ⊢[PRAAx] integer (clear x D) := by
  unfold magnitude at v
  ipra_rcases v as e | e with [h]
  · exact replace ((qmul_congr e (.eqRefl _)).eqTrans (qmul_commutative _ _)) h
  exact negative (replace (qmul_congr e (.eqRefl _)) h)

theorem inverse (hx : Γ ⊢[PRAAx] integral X N)
    (a : Γ ⊢[PRAAx] identityCells (rightMap X G N N N) N)
    (v : Γ ⊢[PRAAx] magnitude X N D) :
    Γ ⊢[PRAAx] SpreadNeighborRowTests.scaled G N D := by
  ipra_enter [ht,hj] with [hx,a,v] using [subst_integral,subst_identityCells,subst_rightMap,
    subst_magnitude,subst_integer,subst_clear,subst_cell]
  exact clear_entry v (cramer hx a ht hj)

#print axioms inverse

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborCramerClearing
