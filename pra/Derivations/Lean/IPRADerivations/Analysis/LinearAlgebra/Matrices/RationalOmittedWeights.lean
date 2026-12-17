import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalWeightSupport
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixScreen

/-! # Apply the row test to each scalar weight before summation

Every column uses the same row test. The weights of a retained
row become zero and those of an omitted row remain unchanged. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis.RationalMatrixFamilies

open_ipra
open GaussianRationalFubini (row_entry)
open RationalBlockTriangular (zeroMat subst_zeroMat)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open RationalLocalInversion (scaleMat subst_scaleMat)
open RationalMatrixAlgebra
open RationalNaturalScaling (scale_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {A B W F : PTm 2} {k x z m i : PTm n}

def omitWeights (A B W : PTm 2) : PTm 2 :=
  let w := sndT (var 1)
  condVal (eqb (inst2 A (var 0) w) (inst2 B (var 0) w)) scalarZero W

theorem omitted_weight (A B W : PTm 2) (k i z : PTm n) :
    Γ ⊢[PRAAx] weightAt (omitWeights A B W) k i z ≐
      condVal (eqb (inst2 A k z) (inst2 B k z)) scalarZero (weightAt W k i z) := by
  unfold weightAt
  change Γ ⊢[PRAAx] Syn.subst ![k,pairT i z] (omitWeights A B W) ≐ _
  simp only [omitWeights,subst_condVal,subst_eqb,subst_inst2,subst_scalarZero,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_pair_simp using [subst_condVal,subst_eqb,subst_inst2]

def contributionAt (W F : PTm 2) (k i m z x : PTm n) :=
  inst2 (GaussianRationalFubini.rowBody (distributed W F)) i (pairT k (weightsData m z x))

ipra_subst contributionAt [subst_inst2,subst_weightsData]

theorem contribution_at (W F : PTm 2) (k i m z x : PTm n) :
    Γ ⊢[PRAAx] contributionAt W F k i m z x ≐ scaleMat (weightAt W k i z) (inst2 F i x) m m :=
  (row_entry (distributed W F) k i _).eqTrans (distributed_at _ _ _ _ _ _ _)

theorem omitted_hit (W F : PTm 2) (i m x : PTm n) (hit : Γ ⊢[PRAAx] inst2 A k z ≐ inst2 B k z) :
    Γ ⊢[PRAAx] matEq (contributionAt (omitWeights A B W) F k i m z x) (zeroMat m m) m m := by
  have e := (omitted_weight (Γ := Γ) A B W k i z).eqTrans (condVal_one (eqb_of_eq hit))
  refine matEq_trans (matEq_of_eq (contribution_at _ _ _ _ _ _ _)) ?_
  ipra_rw [e] using [subst_scaleMat,subst_matEq]
  exact scale_zero _ _ _

theorem omitted_miss (W F : PTm 2) (i m x : PTm n)
    (miss : Γ ⊢[PRAAx] neg (inst2 A k z ≐ inst2 B k z)) :
    Γ ⊢[PRAAx] contributionAt (omitWeights A B W) F k i m z x ≐ contributionAt W F k i m z x := by
  have e := (omitted_weight (Γ := Γ) A B W k i z).eqTrans (condVal_zero (eqb_of_ne miss))
  ipra_rw [contribution_at (omitWeights A B W) F k i m z x,contribution_at W F k i m z x,e]
    using [subst_scaleMat]

#print axioms omitted_weight
#print axioms omitted_hit
#print axioms omitted_miss

end LeanProofs.IPRA.Analysis.RationalMatrixFamilies
