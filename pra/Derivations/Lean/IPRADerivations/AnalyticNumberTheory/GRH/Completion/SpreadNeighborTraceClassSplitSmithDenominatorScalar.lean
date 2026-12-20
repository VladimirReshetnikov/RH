import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianProductCancellation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithDenominatorReal

/-! Read the forced divisor of any clearing scalar from the first
reciprocal entry in a nontrivial chart. -/

set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Denominator

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianMatrixTransport (clearMap)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalHorner (qmul ofGaussian subst_qmul)
open GaussianRationalSyntheticDivision (qone qmul_congr)
open GaussianRationalNaturalScale (naturalPoint subst_naturalPoint)
open ComplexLogarithmRemainder (oneCode)
open SpreadCodedKroneckerDeterminant
open SpreadCodedMatrixAlgebra
open SpreadNeighborSplitChart
open SpreadCodedLatticeGeometry (diagSplit subst_diagSplit splitDiagVal_lt)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {A B D N X Y U V L R K H J i j a b c p k q l u x y w : PTm n}

open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_self')
open SpreadNeighborCoefficientCount (natural_signed)
open SpreadNeighborDeterminantDivisor (scalar_divisor)
open SpreadCodedLatticeGeometry (diagSplit_at splitDiagEntry_eq)

export GaussianProductCancellation (natural_canonical)

theorem scalar_dvd (hp : Γ ⊢[PRAAx] le one p)
    (h : Γ ⊢[PRAAx] isIntCell (qmul (naturalPoint c) (ofGaussian oneCode p))) :
    Γ ⊢[PRAAx] dvd p c := by
  have r := Common.pos_of_one_le hp
  have e := GaussianProductCancellation.clear_unit_fraction hp (natural_canonical c)
  have g := ((qmul_congr (natural_signed p) (eq_signed_of_isIntCell h)).eqSymm.eqTrans e).eqTrans (natural_signed c)
  exact scalar_divisor r g (dvd_congr (monus_zero _).eqSymm (dvd_self' r))
    (dvd_congr (zero_monus _).eqSymm (dvd_congr_left r.eqSymm (dvd_zero _)))

def inward (p k N : PTm n) :=
  diagSplit (ofGaussian oneCode p) (naturalPoint p) qone k N

theorem diagonal_dvd (hp : Γ ⊢[PRAAx] le one p) (hk : Γ ⊢[PRAAx] lt zero k)
    (hn : Γ ⊢[PRAAx] lt zero N)
    (h : Γ ⊢[PRAAx] integerCells (clearMap (inward p k N) c N) N) :
    Γ ⊢[PRAAx] dvd p c := by
  have e : Γ ⊢[PRAAx] cell (inward p k N) zero zero ≐ ofGaussian oneCode p :=
    (diagSplit_at _ _ _ _ _ _ _ hn hn).eqTrans
      ((splitDiagEntry_eq _ _ _ _ _ _ (.eqRefl _)).eqTrans (splitDiagVal_lt _ _ _ _ _ hk))
  exact scalar_dvd hp (isIntCell_congr ((matScale_at _ _ _ _ _ _ hn hn).eqTrans
    (qmul_congr (.eqRefl _) e)) (integerCells_at h hn hn))

#print axioms natural_canonical
#print axioms scalar_dvd
#print axioms diagonal_dvd

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Denominator
