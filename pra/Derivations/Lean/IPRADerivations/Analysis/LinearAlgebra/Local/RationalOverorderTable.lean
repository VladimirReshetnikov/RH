import IPRADerivations.Analysis.LinearAlgebra.Local.RationalHomothetyNorm
import IPRADerivations.Core.EvalTactics

/-! # The multiplication table in a scaled lattice basis

In the basis G/C the j-th multiplication matrix is computed by
expressing the products of column j with all columns of G in the
basis C G. The decoding law holds for any input matrices. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence subst_sequence sequence_decode)
open RationalCosetCode (factorMatrix subst_factorMatrix)
open RationalMatrixScaling (scaleMat subst_scaleMat)
open RationalSignedInteger (natCode subst_natCode)
open RationalStarAlgebraTraceForm (colOfMat subst_colOfMat)

variable {n : ℕ} {Γ : List (Fm PTm n)} {d j : PTm n}

private def overBody : PTm 2 :=
  let E := fstT (fstT (var 1))
  let G := sndT (fstT (var 1))
  let d := fstT (sndT (var 1))
  let C := sndT (sndT (var 1))
  factorMatrix (scaleMat (natCode C) G d d) (multiplied E G d (colOfMat G (var 0) d)) d d

def overTable (E G d C : PTm n) :=
  sequence overBody d (pairT (pairT E G) (pairT d C))

ipra_subst overTable [subst_sequence,subst_pairT]

theorem overTable_at (E G C : PTm n) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] entry (overTable E G d C) j ≐
      factorMatrix (scaleMat (natCode C) G d d) (multiplied E G d (colOfMat G j d)) d d := by
  refine (sequence_decode overBody hj).eqTrans ?_
  ipra_eval! [overBody,subst_factorMatrix,subst_scaleMat,subst_natCode,subst_multiplied,subst_colOfMat]

#print axioms subst_overTable
#print axioms overTable_at

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
