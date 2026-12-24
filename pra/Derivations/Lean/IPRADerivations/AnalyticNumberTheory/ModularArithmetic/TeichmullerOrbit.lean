import IPRADerivations.Analysis.LinearAlgebra.Local.RationalWeightedOrbitEigenvector
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalWeightedOrbitDetection
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.TeichmullerMatrixSum

/-! # A primitive test matrix for every lifted character sum

A left eigenvector modulo q suffices to test nonvanishing. The right
eigenvector at the full precision is a weighted orbit of the identity. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.TeichmullerWeights

open_ipra
open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalCyclicAction (power weightedOrbit subst_weightedOrbit weighted_orbit_integral
  weighted_live weighted_eigen)
open RationalLocalInversion (scaleMat)
open RationalLocalModuleLength (peDivRect peDivRect_congr_matEq)
open RationalMatrixAlgebra
open RationalMatrixValuation (acts modAt transAt natAt)
open RationalSignedInteger (natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q k h M T L m s : PTm n}

def testMatrix (q k h M T m : PTm n) :=
  weightedOrbit T (identityMat m) m m (root q k (primitiveSeed q) h) M
ipra_subst testMatrix [subst_weightedOrbit,subst_identityMat,subst_root,subst_primitiveSeed]

theorem test_spec (hq : Γ ⊢[PRAAx] prime q) (hk : Γ ⊢[PRAAx] le one k)
    (hm : Γ ⊢[PRAAx] le one M) (level : Γ ⊢[PRAAx] pred q ≐ h*M)
    (ht : Γ ⊢[PRAAx] integralRect q T m m)
    (period : Γ ⊢[PRAAx] matEq (power T m M) (identityMat m) m m)
    (hl : Γ ⊢[PRAAx] integralRect q L s m) (live : Γ ⊢[PRAAx] neg (peDivRect q one L s m))
    (eigen : Γ ⊢[PRAAx] modAt q one (matMul L T s m m)
      (scaleMat (natCode (pw (primitiveSeed q) h)) L s m) s m) :
    let U := testMatrix q k h M T m
    Γ ⊢[PRAAx] integralRect q U m m ⋏ neg (peDivRect q one U m m) ⋏
      acts q k T U m m (root q k (primitiveSeed q) h) := by
  have hg := (primitive_seed q hq).andE₁
  have id := integralRect_identityMat q m hq
  have fix := matEq_trans (matMul_id_right _ _ _) period
  refine .andI (weighted_orbit_integral _ _ hq ht id) (.andI ?_
    (weighted_eigen hq id fix (root_period hq hk hg level)))
  refine weighted_live hq ht id hl (transAt hq eigen (natAt hq hl ?_)) ?_
    (root_unit k hq hg level hm)
  · ipra_rw [Common.pw_one] using [rem]
    exact (root_residue k _ h hq).eqSymm
  · exact .impI (live.wk.impE (peDivRect_congr_matEq hq.wk (matEq_symm (matMul_id_right _ _ _)) .hyp0))

#print axioms subst_testMatrix
#print axioms test_spec

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.TeichmullerWeights
