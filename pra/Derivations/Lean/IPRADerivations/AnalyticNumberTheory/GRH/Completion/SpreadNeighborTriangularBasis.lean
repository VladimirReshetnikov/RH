import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborRankTests

/-! Every upper or lower unitriangular change of rational
coordinates has determinant one. The upper test reads only
the initial part of each row, so it can be applied directly
to all leading principal squares of the same stored matrix. -/

set_option autoImplicit false
set_option maxHeartbeats 125000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborTriangularBasis

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qzero)
open GaussianRationalSyntheticDivision (qone)
open GaussianScalarDeterminant (scalarDet subst_scalarDet constantTable)
open GaussianRationalRowIndependence (transpose subst_transpose)
open GaussianScalarDeterminantTranspose (scalar_det_transpose)
open SpreadNeighborBlockDeterminant (lastUnit subst_lastUnit last)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A N k : PTm n}

def upper (A N : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ lastUnit (Syn.shift A) (var 0))

def triangular (A N : PTm n) := upper A N ⋎ upper (transpose A N N) N

ipra_subst upper [Syn.subst_shift,Syn.shift_subst,subst_lastUnit]
ipra_subst triangular [subst_upper,subst_transpose]

theorem empty (A : PTm n) : Γ ⊢[PRAAx] scalarDet A zero ≐ qone :=
  GaussianPolynomialDeterminant.empty_evaluation (constantTable A zero) zero qzero

theorem leading (u : Γ ⊢[PRAAx] upper A N) (h : Γ ⊢[PRAAx] le k N) :
    Γ ⊢[PRAAx] scalarDet A k ≐ qone := by
  ipra_induct_upto k (trivial) using [subst_scalarDet,GaussianRationalSyntheticDivision.subst_qone]
  · exact empty _
  · ipra_step [ih,hj] with [u,h] using [subst_upper,subst_scalarDet,GaussianRationalSyntheticDivision.subst_qone]
    refine (last ?_).eqTrans ih
    ipra_elim u at (var 0) with [lt_of_lt_of_le hj h] using [subst_lastUnit]

theorem determinant (u : Γ ⊢[PRAAx] triangular A N) :
    Γ ⊢[PRAAx] scalarDet A N ≐ qone := by
  unfold triangular at u
  ipra_rcases u as a | b
  · exact leading a (le_refl _)
  · exact (scalar_det_transpose _ _).eqSymm.eqTrans (leading b (le_refl _))

#print axioms determinant

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborTriangularBasis
