import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPlaceCoverage
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalHeightRecovery

/-! # Detecting the size of every unit by a fixed matrix test -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalBlockTriangular (matAdd)
open RationalColumnHeight (lower_of_recovery)
open RationalEmbeddedLength (entries)
open RationalMatrixAlgebra (matMul matEq identityMat)
open RationalMatrixScaling (scaleMat)
open RationalSignedInteger (natCode)

/-- Matrix tests for a lower height bound. A takes coordinates of
the evaluations, T reconstructs the input at scale S and E is the
error matrix. All bounds concern entries of fixed matrices. -/
def PlaceRows.recovers (g : PlaceRows) (M : PRAModel) (x : M.V)
    (p : OrderProgram) (n q R : PTm 1) : Prop :=
  ∃ A T E m B D S,
    g.covers M x n q A m p.d ∧
    matEq (scaleMat (natCode S) (identityMat p.d) p.d p.d)
      (matAdd (matMul T A p.d m p.d) E p.d p.d) p.d p.d ∈ theory M x ∧
    entries T p.d m B ∈ theory M x ∧ entries E p.d p.d D ∈ theory M x ∧
    le one (m * B) ∈ theory M x ∧
    le (m * B * (R * factor p.d p.D) + p.d * D) S ∈ theory M x

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {n q R : PTm 1}

theorem PlaceRows.detection (g : PlaceRows) (h : g.recovers M x p n q R) :
    g.detects M x p n q R := by
  obtain ⟨A,T,E,m,B,D,S,cover,eq,dec,err,pos,room⟩ := h
  intro v a
  obtain ⟨i,j,hi,hj,hit⟩ := g.attained v cover (ipra_fact [pos] => OrderTactics.one_le_of_mul_left pos)
  refine ⟨i,j,hi,hj,?_⟩
  ipra_derive [hit,eq,dec,err,pos,room,ix := a.integral]
  exact le_congr (mul_assoc _ _ _) (.eqRefl _)
    (le_trans (lower_of_recovery eq dec err pos room ix) hit)

#print axioms PlaceRows.detection

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
