import IPRADerivations.Analysis.LinearAlgebra.Local.RationalRecoveryWeight
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPlaceDetection

/-! # A single recovery test certifies both size and nonvanishing -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2200000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalBlockTriangular (matAdd)
open RationalEmbeddedLength (entries)
open RationalIntegralAdjugate (weight weight_of_recovery)
open RationalMatrixAlgebra (matEq matMul identityMat)
open RationalMatrixScaling (scaleMat)
open RationalSignedInteger (natCode)

/-- Retain the matrix used for reconstruction. The same witness
certifies a positive determinant and the lower height comparison. -/
def SquareRecovery (M : PRAModel) (x : M.V) (p : OrderProgram) (G R : PTm 1) : Prop :=
  ∃ T E B D S,
    matEq (scaleMat (natCode S) (identityMat p.d) p.d p.d)
      (matAdd (matMul T G p.d p.d p.d) E p.d p.d) p.d p.d ∈ theory M x ∧
    entries T p.d p.d B ∈ theory M x ∧ entries E p.d p.d D ∈ theory M x ∧
    le one (p.d * B) ∈ theory M x ∧
    le (p.d * B * (R * factor p.d p.D) + p.d * D) S ∈ theory M x

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {g : PlaceRows} {n q G R : PTm 1}

theorem SquareRecovery.nonzero (h : SquareRecovery M x p G R)
    (hr : le one R ∈ theory M x) (hf : le one (factor p.d p.D) ∈ theory M x) :
    le one (weight G p.d) ∈ theory M x := by
  obtain ⟨T,E,B,D,S,eq,_,err,pos,room⟩ := h
  ipra_derive [eq,err,pos,room,hr,hf]
  apply weight_of_recovery eq err
  have nz := Common.one_le_mul _ _ pos (Common.one_le_mul _ _ hr hf)
  unfold lt
  ipra_le sl nz + sl room

theorem SquareRecovery.recovers (h : SquareRecovery M x p G R)
    (cov : g.covers M x n q G p.d p.d) : g.recovers M x p n q R := by
  obtain ⟨T,E,B,D,S,eq,dec,err,pos,room⟩ := h
  exact ⟨G,T,E,p.d,B,D,S,cov,eq,dec,err,pos,room⟩

#print axioms SquareRecovery.nonzero
#print axioms SquareRecovery.recovers

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
