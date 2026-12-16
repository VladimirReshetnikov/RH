import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalAdaptedCost

/-! # A cut with the full discriminant estimate already discharged -/

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 9600

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants

open_ipra
open RationalBlockTriangular (zeroMat)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalGramFactors (disc)
open RationalIndependentColumns (nullity selectedRank)
open RationalIntegralBlocks (integerRect)
open RationalIntegralSplitting (Adapted after_change)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub)
open RationalPositiveDefiniteInverse (ratInv)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSupMetric (denominatorOf)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {P H U V G L F S Q T b e m τ M f : PTm n}

def Cut.full (x : Cut n) (H b m τ M f : PTm n) :=
  le (pw (τ*x.index) two*magnitude (disc H (x.basis b m) b (x.width+m)))
    (pw (pw M (two*x.rank*f)*x.minor) two*denominatorOf (disc H (x.basis b m) b (x.width+m)))

def Cut.prepared (x : Cut n) (P H U V G b e m τ M f : PTm n) :=
  b ≐ x.width+m ⋏ nullity P (matSub U V b b) b b ≐ x.width ⋏
  selectedRank P (matSub U V b b) b b ≐ m ⋏ x.agrees U V b ⋏
  matEq (matMul G x.common e b x.p) (zeroMat e x.p) e x.p ⋏
  matEq (matMul x.inverse (x.basis b m) (x.width+m) b (x.width+m))
    (identityMat (x.width+m)) (x.width+m) (x.width+m) ⋏ x.full H b m τ M f

theorem Cut.prepare (x : Cut n)
    (inv : Γ ⊢[PRAAx] matEq (matMul L F b b b) (identityMat b) b b)
    (is : Γ ⊢[PRAAx] integerMatrix S b) (ns : Γ ⊢[PRAAx] nonzero (determinant S b))
    (cap : Γ ⊢[PRAAx] le (magnitude (determinant S b)) (pw M (two*x.rank*f)))
    (base : Γ ⊢[PRAAx] le (pw (τ*x.index) two*magnitude (disc H F b b))
      (pw x.minor two*denominatorOf (disc H F b b)))
    (h : Γ ⊢[PRAAx] x.frame P U V G (matMul F S b b b) Q T b e m) :
    Γ ⊢[PRAAx] x.prepared P H U V G b e m τ M f ⋏ integerRect T b (x.width+m) ⋏
      matEq (matMul (matMul F S b b b) T b b (x.width+m)) (x.basis b m) b (x.width+m) := by
  unfold frame at h
  ipra_rcases h as ⟨dim,ker,rk,agree,orth,left,iq,back,forward⟩
  have bound := adapted_cost inv is ns cap dim iq back base
  exact .andI (.andI dim (.andI ker (.andI rk (.andI agree
    (.andI orth (.andI left bound)))))) forward

theorem CutData.prepare (z : CutData n) (U V G e : PTm n)
    (sp : Γ ⊢[PRAAx] symmetric P b) (pp : Γ ⊢[PRAAx] positivePivots P b)
    (inv : Γ ⊢[PRAAx] matEq (matMul L F b b b) (identityMat b) b b)
    (is : Γ ⊢[PRAAx] integerMatrix S b) (ns : Γ ⊢[PRAAx] nonzero (determinant S b))
    (cap : Γ ⊢[PRAAx] le (magnitude (determinant S b)) (pw M (two*z.rank*f)))
    (base : Γ ⊢[PRAAx] le (pw (τ*z.index) two*magnitude (disc H F b b))
      (pw z.minor two*denominatorOf (disc H F b b))) :
    let W := matMul F S b b b
    let c := Adapted.choose (matSub U V b b) W b b b
    let d := Adapted.choose G c.first e b c.p
    let x := z.assemble c d (matMul (ratInv S b) L b b b) b
    let R := c.forward d b
    Γ ⊢[PRAAx] x.prepared P H U V G b e c.q τ M f ⋏ integerRect R b (x.width+c.q) ⋏
      matEq (matMul W R b b (x.width+c.q)) (x.basis b c.q) b (x.width+c.q) := by
  have h := z.choose U V G e sp pp (after_change inv ns)
  exact Cut.prepare _ inv is ns cap base h

#print axioms CutData.prepare

end LeanProofs.IPRA.Analysis.PairedDiscriminants
