import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameMatchedKeys

/-! # Use the residue label in the context to read the representative matrix -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn

open_ipra
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalBlockTriangular (matAdd subst_matAdd zeroMat subst_zeroMat)
open RationalLocalInversion (scaleMat subst_scaleMat)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram subst_metricGram)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open RationalIntegralBlocks (integerRect integer_mul)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalBlockTriangular (matAdd_comm matAdd_congr_matEq)
open RationalMatrixTraceAndProjectors (matAdd_sub_cancel matSub)
open RationalLatticeBox (rectKey rectKey_same rectKey_quotient rectQuotient)
open RationalPositiveDefiniteInverse (ratInv)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {X R Z M q t W G ctx : PTm n} {decoder : PTm 2}

open RationalLatticeBox (subst_rectKey)
open RationalDeterminantPrimeIntegral (subst_integerMatrix)
variable {s L d : PTm n}

/-- In a comparison the common label is established by an exact collision.
The decoder need not identify lifts with congruent columns in other labels. -/
def byScore (decoder : PTm 2) : PTm 2 :=
  inst2 decoder (sndT (var 1)) (fstT (var 1))

theorem byScore_at (decoder : PTm 2) (s ctx a : PTm n) :
    Γ ⊢[PRAAx] inst2 (byScore decoder) a (pairT ctx s) ≐ inst2 decoder s ctx := by
  change Γ ⊢[PRAAx] Syn.subst ![a,pairT ctx s] (byScore decoder) ≐ _
  simp only [byScore,subst_inst2,subst_sndT,subst_fstT,Syn.subst_var,Matrix.cons_val_one]
  exact congrInst2 _ (snd_pair _ _) (fst_pair _ _)

theorem residue_of_score (Z t : PTm n) (size : Γ ⊢[PRAAx] q ≐ d)
    (lev : Γ ⊢[PRAAx] M ≐ L)
    (ok : Γ ⊢[PRAAx] correctResidue X (inst2 decoder s ctx) M q) :
    Γ ⊢[PRAAx] correctResidue X
      (readReduction (byScore decoder) (pairT ctx s) X Z L d t) L d := by
  ipra_rw [size,lev] at ok using [subst_correctResidue,subst_inst2]
  exact correct_of_match ok.andE₁ ok.andE₂ (byScore_at _ _ _ _)

#print axioms residue_of_score

end LeanProofs.IPRA.Analysis.RationalSplitColumn
