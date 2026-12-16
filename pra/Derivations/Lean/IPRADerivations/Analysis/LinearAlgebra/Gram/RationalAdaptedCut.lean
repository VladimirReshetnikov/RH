import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalCutGain
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalAdaptedRefinement
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalChangeNullity

/-! # Choosing a lattice cut by two successive kernels

First split the lattice along the equalizer of U and V. Inside
that kernel split once more along the equations given by G. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 10400

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants

open_ipra
open RationalBlockTriangular (zeroMat)
open RationalIndependentColumns (selectedRank nullity)
open RationalIntegralBlocks (integerRect)
open RationalIntegralSplitting (Adapted change_nullity rank_change_left)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub matMul_sub_left)
open RationalMetricPairing (matEq_of_matSub_zero nonzero_det_of_left_inverse)
open RationalSymmetricFactorization (symmetric positivePivots)

structure CutData (n : ℕ) where
  rank : PTm n
  term : PTm n
  minor : PTm n
  index : PTm n
  weight : PTm n

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {U V W L G P b e : PTm n}

def CutData.assemble (z : CutData n) (c d : Adapted n) (L b : PTm n) : Cut n :=
  ⟨d.first, d.last, c.last, d.p, d.q, matMul (c.restore d b) L (d.p+d.q+c.q) b b,
    z.rank, z.term, z.minor, z.index, z.weight⟩

def Cut.frame (x : Cut n) (P U V G W Q T b e m : PTm n) :=
  b ≐ x.width+m ⋏ nullity P (matSub U V b b) b b ≐ x.width ⋏
  selectedRank P (matSub U V b b) b b ≐ m ⋏ x.agrees U V b ⋏
  matEq (matMul G x.common e b x.p) (zeroMat e x.p) e x.p ⋏
  matEq (matMul x.inverse (x.basis b m) (x.width+m) b (x.width+m))
    (identityMat (x.width+m)) (x.width+m) (x.width+m) ⋏
  integerRect Q (x.width+m) b ⋏ matEq (matMul (x.basis b m) Q b (x.width+m) b) W b b ⋏
  integerRect T b (x.width+m) ⋏ matEq (matMul W T b b (x.width+m)) (x.basis b m) b (x.width+m)

theorem CutData.of_result (z : CutData n) (c d : Adapted n)
    (ker : Γ ⊢[PRAAx] nullity P (matSub U V b b) b b ≐ c.p)
    (rk : Γ ⊢[PRAAx] selectedRank P (matSub U V b b) b b ≐ c.q)
    (h : Γ ⊢[PRAAx] c.result d (matSub U V b b) G W L b e b b) :
    Γ ⊢[PRAAx] (z.assemble c d L b).frame P U V G W (c.restore d b) (c.forward d b) b e c.q := by
  unfold Adapted.result at h
  ipra_rcases h as ⟨dim,k,eq,orth,it,forward,iq,back,inv⟩
  have agree := matEq_of_matSub_zero (matEq_trans
    (matEq_symm (matMul_sub_left U V (d.columns b) b b (d.p+d.q))) eq)
  exact .andI dim (.andI (ker.eqTrans k) (.andI rk (.andI agree
    (.andI orth (.andI inv (.andI iq (.andI back (.andI it forward))))))))

theorem CutData.choose (z : CutData n) (U V G e : PTm n)
    (sp : Γ ⊢[PRAAx] symmetric P b) (pp : Γ ⊢[PRAAx] positivePivots P b)
    (inv : Γ ⊢[PRAAx] matEq (matMul L W b b b) (identityMat b) b b) :
    let c := Adapted.choose (matSub U V b b) W b b b
    let d := Adapted.choose G c.first e b c.p
    Γ ⊢[PRAAx] (z.assemble c d L b).frame P U V G W (c.restore d b) (c.forward d b) b e c.q := by
  have nz := nonzero_det_of_left_inverse _ _ _ inv
  exact z.of_result _ _ (change_nullity P _ W b b sp pp nz)
    (rank_change_left P _ W b b sp pp nz) (Adapted.twice _ G b e inv)

#print axioms CutData.choose

end LeanProofs.IPRA.Analysis.PairedDiscriminants
