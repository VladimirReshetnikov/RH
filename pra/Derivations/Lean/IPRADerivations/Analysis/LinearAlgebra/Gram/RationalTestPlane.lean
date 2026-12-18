import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalProjectionClearing
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalSingleBlock
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntegralProduct
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockPartitions
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalLoewnerAndFischer

/-! # A rational line with prescribed pairings on a plane

Use the symmetric metric with rows (N,1) and (1,2). The first
coordinate axis has Gram N and pairs to 1 with the second axis.
Scaling its generator by u changes the Gram to N u² and both
pairings to u, leaving the test and its dual integral. -/

set_option autoImplicit false
set_option maxHeartbeats 710000

namespace LeanProofs.IPRA.Analysis.RationalTestPlane

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open GaussianRationalRowIndependence (transpose)
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalArgmin (rationalEq)
open RationalBlockMatrices (hcatMat vcatMat subst_hcatMat subst_vcatMat integralRect_hcatMat
  integralRect_vcatMat)
open RationalBlockPartitions (top bot)
open RationalBlockTriangular (zeroMat subst_zeroMat integralRect_zeroMat transpose_vcatMat
  matEq_hcatMat transpose_identityMat transpose_zeroMat matMul_hcat_vcat
  matAdd_zero_right matAdd_zero_left matAdd_congr_matEq matMul_zero_right determinant_transpose)
open RationalDivision (rationalEq_trans)
open RationalIntegerNormalization (normalize_unit_denominator)
open RationalIntegralBlocks (integral_of_integer)
open RationalLocalOptimalCarry (transpose_matMul)
open RationalLoewnerAndFischer (determinant_one)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)
open RationalMetricPairing (pairing)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSingleBlock (single subst_single single_cell single_integral)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p : PTm n}

def upper (N : PTm n) := hcatMat (single (natCode N)) (identityMat one) one one one
def lower : PTm n := hcatMat (identityMat one) (single (natCode two)) one one one
def metric (N : PTm n) := vcatMat (upper N) lower one one (one+one)
def axis : PTm n := vcatMat (identityMat one) (zeroMat one one) one one one
def probe : PTm n := vcatMat (zeroMat one one) (identityMat one) one one one
def target (u : PTm n) := matMul axis (single u) (one+one) one one

ipra_subst upper [subst_hcatMat,subst_single,subst_natCode,subst_identityMat]
ipra_subst lower [subst_hcatMat,subst_single,subst_natCode,subst_identityMat]
ipra_subst metric [subst_vcatMat,subst_upper,subst_lower]
ipra_subst axis [subst_vcatMat,subst_identityMat,subst_zeroMat]
ipra_subst probe [subst_vcatMat,subst_identityMat,subst_zeroMat]
ipra_subst target [subst_matMul,subst_axis,subst_single]

theorem det_single (u : PTm n) :
    Γ ⊢[PRAAx] rationalEq (determinant (single u) one) u :=
  rationalEq_trans (determinant_one _) (single_cell u)

theorem dual_axis (N : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (transpose axis (one+one) one) (metric N) one (one+one) (one+one))
      (upper N) one (one+one) := by
  have tr := matEq_trans (transpose_vcatMat (Γ := Γ) _ _ _ _ _)
    (matEq_hcatMat (transpose_identityMat (one : PTm n)) (transpose_zeroMat one one))
  exact matEq_trans (matMul_congr_left _ _ _ _ tr) (top _ _ _ _ _)

theorem dual_probe (N : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (transpose probe (one+one) one) (metric N) one (one+one) (one+one))
      lower one (one+one) := by
  have tr := matEq_trans (transpose_vcatMat (Γ := Γ) _ _ _ _ _)
    (matEq_hcatMat (transpose_zeroMat (one : PTm n) one) (transpose_identityMat one))
  exact matEq_trans (matMul_congr_left _ _ _ _ tr) (bot _ _ _ _ _)

theorem row_axis (A B : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (hcatMat A B one one one) axis one (one+one) one) A one one :=
  matEq_trans (matMul_hcat_vcat _ _ _ _ _ _ _ _)
    (matEq_trans (matAdd_congr_matEq (matMul_id_right _ _ _) (matMul_zero_right _ _ _ _))
      (matAdd_zero_right _ _ _))

theorem row_probe (A B : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (hcatMat A B one one one) probe one (one+one) one) B one one :=
  matEq_trans (matMul_hcat_vcat _ _ _ _ _ _ _ _)
    (matEq_trans (matAdd_congr_matEq (matMul_zero_right _ _ _ _) (matMul_id_right _ _ _))
      (matAdd_zero_left _ _ _))

theorem axis_gram (N : PTm n) :
    Γ ⊢[PRAAx] rationalEq (determinant (metricGram (metric N) axis (one+one) one) one) (natCode N) :=
  rationalEq_trans (determinant_congr_matEq _ _ one (matEq_trans
    (matMul_congr_left axis one (one+one) one (dual_axis N)) (row_axis _ _))) (det_single _)

theorem probe_target (N u : PTm n) :
    Γ ⊢[PRAAx] rationalEq (determinant (pairing (metric N) probe (target u) (one+one) one) one) u := by
  have a := matEq_trans (matMul_congr_left axis one (one+one) one (dual_probe (Γ := Γ) N))
    (row_axis _ _)
  have e := matEq_trans (matEq_symm (matMul_assoc _ _ (single u) one (one+one) one one))
    (matEq_trans (matMul_congr_left _ _ _ _ a) (matMul_id_left _ _ _))
  exact rationalEq_trans (determinant_congr_matEq _ _ one e) (det_single _)

theorem target_probe (N u : PTm n) :
    Γ ⊢[PRAAx] rationalEq (determinant (pairing (metric N) (target u) probe (one+one) one) one) u := by
  let T := transpose (single u) one one
  have a := matEq_trans (matMul_congr_left probe one (one+one) one (dual_axis (Γ := Γ) N))
    (row_probe _ _)
  have tr := matEq_trans (matMul_congr_left (metric N) one (one+one) (one+one)
    (transpose_matMul (Γ := Γ) axis (single u) (one+one) one one)) (matMul_assoc _ _ _ _ _ _ _)
  have e := matEq_trans (matMul_congr_left probe one (one+one) one tr)
    (matEq_trans (matMul_assoc _ _ _ _ _ _ _)
      (matEq_trans (matMul_congr_right T one one one a) (matMul_id_right _ _ _)))
  exact rationalEq_trans (determinant_congr_matEq _ _ one e)
    (rationalEq_trans (determinant_transpose _ _) (det_single _))

theorem integral_axis (N : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] integralRect p axis (one+one) one ⋏
      integralRect p (matMul (transpose axis (one+one) one) (metric N) one (one+one) (one+one))
        one (one+one) := by
  have id := integralRect_identityMat p one hp
  have int := integral_of_integer hp (single_integral (x := natCode N) (normalize_unit_denominator (ZT.ofNat N)))
  exact .andI (integralRect_vcatMat _ _ _ _ _ _ id (integralRect_zeroMat _ _ _ hp))
    (integralRect_congr_matEq _ _ _ _ _ hp (wellFormedRect_matMul _ _ _ _ _)
      (dual_axis N) (integralRect_hcatMat _ _ _ _ _ _ int id))

theorem integral_probe (N : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] integralRect p
      (matMul (transpose probe (one+one) one) (metric N) one (one+one) (one+one)) one (one+one) ⋏
      integralRect p probe (one+one) one := by
  have id := integralRect_identityMat p one hp
  have int := integral_of_integer hp (single_integral (x := natCode two) (normalize_unit_denominator (ZT.ofNat two)))
  exact .andI (integralRect_congr_matEq _ _ _ _ _ hp (wellFormedRect_matMul _ _ _ _ _)
    (dual_probe N) (integralRect_hcatMat _ _ _ _ _ _ id int))
    (integralRect_vcatMat _ _ _ _ _ _ (integralRect_zeroMat _ _ _ hp) id)

#print axioms axis_gram
#print axioms probe_target
#print axioms target_probe
#print axioms integral_axis
#print axioms integral_probe

end LeanProofs.IPRA.Analysis.RationalTestPlane
