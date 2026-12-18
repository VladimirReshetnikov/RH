import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianCompressionRows
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianSampledCuts
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRotationRowCosts
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSampledModels

/-! # Sampled rotation tests in Gaussian coordinates

The unaveraged errors use the subgroup cut. The weighted target uses
the full error family and the rational coefficients of the projector. -/

set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 29000

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy.ProjectionData

open_ipra
open LeanProofs.IPRA.Combinatorics.FiniteRetraction (embeds)
open GaussianMatrixEnergy
open GaussianRationalSyntheticBounds (natCode)
open RationalArgmin (rationalLE)
open RationalArithmetic (multiply)
open RationalKroneckerProduct (matKron_id)
open RationalMatrixAlgebra (identityMat subst_identityMat matEq matEq_trans matEq_symm)
open RationalMatrixFamilies (mass)
open RationalRealification (realify_id)
open RationalSignedPairing (moved)
open Regular (centralKernel gate)

variable {n : ℕ} {Γ : List (Fm PTm n)} {D : ProjectionData n}
  {V U T : PTm 2} {G A W k m s N v u t b : PTm n}

def rawFamily (side : Bool) (test U T : PTm 2) := selected (gate side test) (errors U T)

def rawData (W m s u t a z : PTm n) :=
  selectionData s (pairT a z) (errorData (identityMat m) W m s u t)

ipra_subst rawData [subst_selectionData,subst_errorData,subst_identityMat]

theorem sampled_realizes (side : Bool) (test : PTm 2) (a z : PTm n)
    (rows : Γ ⊢[PRAAx] compressionRows V U G A W k m s N v u)
    (h : Γ ⊢[PRAAx] realizes D.model T s N D.modelArg t) :
    let K := D.sampled side V test G (sourceMetric s) A k (s*two) v a z
    Γ ⊢[PRAAx] realizes K.error (rawFamily side test U T) s N K.errorArg (rawData W m s u t a z) :=
  realizes_cut side test a z (realizes_defects rows h)

theorem sampled_mass (side : Bool) (test : PTm 2) (a z : PTm n)
    (rows : Γ ⊢[PRAAx] compressionRows V U G A W k m s N v u)
    (h : Γ ⊢[PRAAx] realizes D.model T s N D.modelArg t)
    (bound : Γ ⊢[PRAAx] rationalLE (multiply (natCode (pw b (num 30)))
      (secondMoment (rawFamily side test U T) s N (rawData W m s u t a z)))
        (natCode (D.subgroupSize*s))) :
    let K := D.sampled side V test G (sourceMetric s) A k (s*two) v a z
    Γ ⊢[PRAAx] rationalLE (multiply (natCode (pw b (num 30)))
      (mass K.error (sourceMetric s) (sourceMetric s) (s*two) N K.errorArg))
        (natCode (K.subgroupSize*(s*two))) :=
  mass_of_realizes (matKron_id s two) (sampled_realizes (D := D) side test a z rows h) bound

def unitaryBounds (D : ProjectionData n) (T : PTm 2) (s t : PTm n) :=
  levelBounds (defects (moved D.locate T)) s D.subgroupSize
    (pairT s (pairT D.indexArg t)) (two*(num 8*num 8)) one

theorem sampled_nearlyUnitary (D : ProjectionData n) (side : Bool) (V test : PTm 2)
    (G A k v a z : PTm n)
    (h : Γ ⊢[PRAAx] realizes D.model T s N D.modelArg t)
    (e : Γ ⊢[PRAAx] embeds D.locate D.decode D.subgroupSize N D.indexArg)
    (bound : Γ ⊢[PRAAx] D.unitaryBounds T s t) :
    let K := D.sampled side V test G (sourceMetric s) A k (s*two) v a z
    Γ ⊢[PRAAx] K.nearlyUnitary (sourceMetric s) (s*two) :=
  uniformDefects_of_gaussian (matKron_id s two) (realizes_moved h e) bound

def gramBounds (D : ProjectionData n) (side : Bool) (test U T : PTm 2)
    (W m s N b u t a z : PTm n) :=
  residualBounds (moved D.locate T) (rawFamily side test U T) D.locate (identityMat N)
    (gramError (identityMat m) W m s) s N D.subgroupSize (pairT D.indexArg t)
    (rawData W m s u t a z) D.indexArg (pw b (num 31))

theorem sampled_gramRows (D : ProjectionData n) (side : Bool) (test : PTm 2) (a z : PTm n)
    (rows : Γ ⊢[PRAAx] compressionRows V U G A W k m s N v u)
    (gram : Γ ⊢[PRAAx] matEq (gramOp G (sourceMetric s) A k (s*two))
      (realified (compressed (identityMat m) W (identityMat m) m s) s s) (s*two) (s*two))
    (h : Γ ⊢[PRAAx] realizes D.model T s N D.modelArg t)
    (e : Γ ⊢[PRAAx] embeds D.locate D.decode D.subgroupSize N D.indexArg)
    (bound : Γ ⊢[PRAAx] D.gramBounds side test U T W m s N b u t a z) :
    let K := D.sampled side V test G (sourceMetric s) A k (s*two) v a z
    Γ ⊢[PRAAx] K.gramRows G (sourceMetric s) A k (s*two) b N :=
  rowDiscrepancies_of_gaussian (matKron_id s two) (realizes_moved h e)
    (realizes_sub gram (matEq_symm (matEq_trans (realified_of_parts (parts_id s)) (realify_id s))))
    (sampled_realizes (D := D) side test a z rows h) bound

def defectBounds (D : ProjectionData n) (side : Bool) (test U T : PTm 2)
    (W m s N b u t a z : PTm n) :=
  let M := centralKernel D.coeff N a D.coeffArg
  let Y := average D.coeff (errors U T) N D.coeffArg (errorData (identityMat m) W m s u t) s
  residualBounds (moved D.locate T) (rawFamily side test U T) D.locate M Y
    s N D.subgroupSize (pairT D.indexArg t) (rawData W m s u t a z) D.indexArg (pw b (num 31))

theorem sampled_defectRows (D : ProjectionData n) (side : Bool) (test : PTm 2) (a z : PTm n)
    (rows : Γ ⊢[PRAAx] compressionRows V U G A W k m s N v u)
    (h : Γ ⊢[PRAAx] realizes D.model T s N D.modelArg t)
    (e : Γ ⊢[PRAAx] embeds D.locate D.decode D.subgroupSize N D.indexArg)
    (bound : Γ ⊢[PRAAx] D.defectBounds side test U T W m s N b u t a z) :
    let K := D.sampled side V test G (sourceMetric s) A k (s*two) v a z
    Γ ⊢[PRAAx] K.defectRows V G (sourceMetric s) A k (s*two) b N a v :=
  rowDiscrepancies_of_gaussian (matKron_id s two) (realizes_moved h e)
    (weighted_of_realizes D.coeff D.coeffArg (realizes_defects rows h))
    (sampled_realizes (D := D) side test a z rows h) bound

#print axioms sampled_realizes
#print axioms sampled_mass
#print axioms sampled_nearlyUnitary
#print axioms sampled_gramRows
#print axioms sampled_defectRows

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy.ProjectionData
