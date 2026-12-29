import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedPieceCodes
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedOrbitWeight
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalFiniteSum

/-! # Sample mass at a deep residue in the standard lattice

Group the weighted samples by their ordinary matrix codes at the full
piece modulus. Reading this table at the least conjugate supplies
a central weight without choosing a chart. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 21400

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra

open LeanProofs.IPRA.Analysis
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalArithmetic (multiply subst_multiply)
open RationalFiniteSum (sum subst_sum)
open RationalMatrixAlgebra (isEq subst_isEq)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def standardArgs (p a m N y w : PTm n) :=
  pairT N (pairT (pairT p a) (pairT m (pairT y w)))

def standardTerms (K W : PTm 2) : PTm 2 :=
  let r := sndT (fstT (var 1))
  let p := fstT (fstT r)
  let a := sndT (fstT r)
  let m := fstT (sndT r)
  let data := sndT (sndT r)
  let A := inst2 K (var 0) (fstT data)
  let hit := isEq (localPack p (a+pieceDepth a) m m A) (sndT (var 1))
  multiply (natCode hit) (inst2 W (var 0) (sndT data))

def standardMass (K W : PTm 2) (p a m N y w j : PTm n) :=
  sum (standardTerms K W) N (pairT (standardArgs p a m N y w) j)

def standardWeights (K W : PTm 2) : PTm 2 :=
  sum (standardTerms K W) (fstT (var 1)) (pairT (var 1) (var 0))

ipra_subst standardArgs [subst_pairT]
ipra_subst standardMass [subst_sum,subst_pairT,subst_standardArgs]

theorem standardTerms_at (K W : PTm 2) (p a m N y w j i : PTm n) :
    Γ ⊢[PRAAx] inst2 (standardTerms K W) i (pairT (standardArgs p a m N y w) j) ≐
      multiply (natCode (isEq (localPack p (a+pieceDepth a) m m (inst2 K i y)) j)) (inst2 W i w) := by
  ipra_eval! [standardTerms,standardArgs,subst_multiply,subst_natCode,subst_isEq,subst_localPack,
    subst_pieceDepth,subst_inst2]

theorem standardWeights_at (K W : PTm 2) (p a m N y w j : PTm n) :
    Γ ⊢[PRAAx] inst2 (standardWeights K W) j (standardArgs p a m N y w) ≐
      standardMass K W p a m N y w j := by
  ipra_eval! [standardWeights,standardMass,standardArgs,subst_sum,subst_pairT]

theorem standardOrbit_at (K W : PTm 2) (p a m N y w j : PTm n) :
    Γ ⊢[PRAAx] inst2 (orbitWeight (standardWeights K W)) j
      (orbitArgs (pieceModulus p a) m (standardArgs p a m N y w)) ≐
      standardMass K W p a m N y w (orbitMinimum (pieceModulus p a) m j) :=
  (orbitWeight_at _ _ _ _ _).eqTrans (standardWeights_at K W p a m N y w _)

#print axioms standardTerms_at
#print axioms standardWeights_at
#print axioms standardOrbit_at

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
