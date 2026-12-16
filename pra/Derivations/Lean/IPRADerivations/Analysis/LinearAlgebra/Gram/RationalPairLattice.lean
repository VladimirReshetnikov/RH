import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameCost
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalJointIntegral

/-! # The two common discriminant bounds with one computed numerator

The two families V and V' may be different bases for the same
rational span. Construct the joint lattice once using V, and use
its integral discriminant again for the opposite transition on V'. -/

set_option autoImplicit false
set_option maxHeartbeats 970000
set_option maxRecDepth 11000

namespace LeanProofs.IPRA.Analysis.RationalCommonIndex

open_ipra
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open PairedDiscriminants (magnitude subst_magnitude)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalGramFactors (disc subst_disc)
open RationalImageIntersection (basis joint joint_integral in_span construct transport)
open RationalIntegralBlocks (subst_integerRect)
open RationalLocalInversion (scaleMat subst_scaleMat)
open RationalMatrixAlgebra
open RationalSupMetric (denominatorOf subst_denominatorOf)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {V G H P Q J a b m k p M D I : PTm n}
variable {N Z U E R F F' T B C L W K d u : PTm n}

theorem JointLower.common (low : JointLower Γ V G H P Q J a b b m k p M D)
    (inv : Γ ⊢[PRAAx] matEq (matMul N V p a p) (identityMat p) p p)
    (hm : Γ ⊢[PRAAx] le one M)
    (first : Γ ⊢[PRAAx] matEq (matMul G V b a p) (scaleMat (natCode M) (matMul P Z b m p) b p) b p)
    (tr : Γ ⊢[PRAAx] transition V G H P Q E U R F F' T B C L W K a b d m k p u M I) :
    let X := basis V G P a b m p M
    Γ ⊢[PRAAx] le (D*denominatorOf (disc J X a p)) (pw I two*magnitude (disc J X a p)) := by
  have h := construct inv hm first
  dsimp only at h
  ipra_rcases h as ⟨ix,left,iz,eq⟩
  exact low.frame_cost ix left (in_span G P b m M inv) iz eq tr

variable {V' S S' p' : PTm n}

theorem JointLower.restrict (low : JointLower Γ V G H P Q J a b b m k p M D)
    (size : Γ ⊢[PRAAx] p ≐ p')
    (span : Γ ⊢[PRAAx] matEq (matMul V S a p p') V' a p') :
    JointLower Γ V' G H P Q J a b b m k p' M D := by
  intro X A Y Z R ix inv eq iz ir first second
  ipra_rw [← size] at span using [subst_matEq,subst_matMul]
  ipra_rw [← size] at ix using [subst_integerRect]
  ipra_rw [← size] at inv using [subst_matEq,subst_matMul,subst_identityMat]
  ipra_rw [← size] at eq using [subst_matEq,subst_matMul]
  ipra_rw [← size] at iz using [subst_integerRect]
  ipra_rw [← size] at ir using [subst_integerRect]
  ipra_rw [← size] at first using [subst_matEq,subst_matMul,subst_scaleMat,subst_natCode]
  ipra_rw [← size] at second using [subst_matEq,subst_matMul,subst_scaleMat,subst_natCode]
  ipra_rw [← size] using [subst_magnitude,subst_denominatorOf,subst_disc]
  have cols := matEq_trans (matEq_symm (matMul_assoc V S Y a p p p))
    (matEq_trans (matMul_congr_left Y a p p span) eq)
  exact low ix inv cols iz ir first second

def pairValue (V G H P Q J a b m k p M : PTm n) :=
  magnitude (disc J (joint V G H P Q a b b m k p M) a p)

theorem transport_back {Z' : PTm n}
    (back : Γ ⊢[PRAAx] matEq (matMul V' S' a p' p) V a p)
    (second : Γ ⊢[PRAAx] matEq (matMul H V' b a p') (scaleMat (natCode M) (matMul Q Z' b k p') b p') b p') :
    Γ ⊢[PRAAx] matEq (matMul H V b a p)
      (scaleMat (natCode M) (matMul Q (matMul Z' S' k p' p) b k p) b p) b p :=
  matEq_trans (matMul_congr_right H b a p (matEq_symm back)) (transport S' p second)

theorem pair_bounds {N' Z' U' R' T' B' C' L' W' K' u' I' : PTm n}
    (ij : Γ ⊢[PRAAx] integerMatrix J a)
    (sj : Γ ⊢[PRAAx] symmetric J a) (pj : Γ ⊢[PRAAx] positivePivots J a)
    (inv : Γ ⊢[PRAAx] matEq (matMul N V p a p) (identityMat p) p p)
    (inv' : Γ ⊢[PRAAx] matEq (matMul N' V' p' a p') (identityMat p') p' p')
    (size : Γ ⊢[PRAAx] p ≐ p')
    (span : Γ ⊢[PRAAx] matEq (matMul V S a p p') V' a p')
    (back : Γ ⊢[PRAAx] matEq (matMul V' S' a p' p) V a p)
    (hm : Γ ⊢[PRAAx] le one M)
    (first : Γ ⊢[PRAAx] matEq (matMul G V b a p) (scaleMat (natCode M) (matMul P Z b m p) b p) b p)
    (second : Γ ⊢[PRAAx] matEq (matMul H V' b a p') (scaleMat (natCode M) (matMul Q Z' b k p') b p') b p')
    (tr : Γ ⊢[PRAAx] transition V G H P Q E U R F F' T B C L W K a b d m k p u M I)
    (tr' : Γ ⊢[PRAAx] transition V' H G Q P E U' R' F' F T' B' C' L' W' K' a b d k m p' u' M I') :
    let D := pairValue V G H P Q J a b m k p M
    let X := basis V G P a b m p M
    let X' := basis V' H Q a b k p' M
    Γ ⊢[PRAAx] le one D ⋏
      le (D*denominatorOf (disc J X a p)) (pw I two*magnitude (disc J X a p)) ⋏
      le (D*denominatorOf (disc J X' a p')) (pw I' two*magnitude (disc J X' a p')) := by
  intro D X X'
  have right := transport_back back second
  have int := joint_integral ij sj pj inv hm first right
  have low : JointLower Γ V G H P Q J a b b m k p M D := by
    apply joint_lower inv hm
    exact le_congr ((congrMul (.eqRefl D) int.andE₂).eqTrans (Common.mul_one_right D)).eqSymm
      (.eqRefl D) (le_refl D)
  exact .andI int.andE₁ (.andI (low.common inv hm first tr)
    (JointLower.common (JointLower.restrict low.swap size span) inv' hm second tr'))

#print axioms pair_bounds

end LeanProofs.IPRA.Analysis.RationalCommonIndex
