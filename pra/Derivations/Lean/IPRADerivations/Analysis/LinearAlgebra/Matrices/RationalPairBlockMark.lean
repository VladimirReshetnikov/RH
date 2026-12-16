import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSeparatedPair
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSeparatedSource
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPairScanRows
import IPRADerivations.Foundations.FilteredTripleTerms

/-! # Matching block marks of retained pairs

A map separating the blocks on either side forces the pairing to
vanish. The scan retains only positive pairings, so its two flattened
term indices have the same block mark. -/

set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 10000

namespace LeanProofs.IPRA.Analysis.RationalMatrixFamilies.PairScan

open_ipra
open LeanProofs.IPRA.Foundations.FilteredTriples (data count out row col term term_at)
open GaussianRationalSyntheticBounds (natCode)
open RationalArgmin (rationalLE rationalLE_congr reflexive)
open RationalBlockTriangular (zeroMat subst_zeroMat)
open RationalMatrixAlgebra (matMul matEq subst_matEq subst_matMul)
open RationalMetricTraceInequalities (hsInner selfAdjoint subst_selfAdjoint separated_left_eq separated_right_eq)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)
open RationalPrimeValuation (nonzero subst_nonzero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {H A B s P a b : PTm n}

/-- A self-adjoint map fixes the first matrix and kills the second,
acting either on the target or on the source. -/
def separates (H A B s P : PTm n) :=
  selfAdjoint H P s ⋏
    ((matEq (matMul P A s s s) A s s ⋏ matEq (matMul P B s s s) (zeroMat s s) s s) ⋎
     (nonzero (determinant H s) ⋏ matEq (matMul A P s s s) A s s ⋏
       matEq (matMul B P s s s) (zeroMat s s) s s))

ipra_subst separates [subst_selfAdjoint,subst_nonzero,subst_determinant,subst_matEq,subst_matMul,subst_zeroMat]

theorem zero_of_separates (h : Γ ⊢[PRAAx] separates H A B s P) :
    Γ ⊢[PRAAx] hsInner H H A B s s ≐ natCode zero := by
  have adj := h.andE₁
  ipra_rcases h.andE₂ as left | right with [adj]
  · exact separated_left_eq adj left.andE₁ left.andE₂
  exact separated_right_eq right.andE₁ adj right.andE₂.andE₁ right.andE₂.andE₂

theorem marks_equal (hp : Γ ⊢[PRAAx] neg (rationalLE (hsInner H H A B s s) (natCode zero)))
    (sep : Γ ⊢[PRAAx] neg (a ≐ b) ⟶ separates H A B s P) :
    Γ ⊢[PRAAx] a ≐ b := by
  ipra_rcases eq_or_ne a b as hit | miss with [hp,sep]
  · exact hit
  have eq := zero_of_separates (sep.impE miss)
  exact .botE _ (hp.impE (rationalLE_congr eq.eqSymm (.eqRefl _) (reflexive _)))

theorem retained_mark (mark : PTm 2) {mixed : Bool} {tag X g : PTm 2} {M B z y v x w : PTm n}
    (hw : Γ ⊢[PRAAx] lt w (count (filter mixed tag X g) M B (payload H s z y v x)))
    (sep : let F := filter mixed tag X g
           let d := data M B (payload H s z y v x)
           let i := inst2 (out F) w d
           let k := inst2 (row F) w d
           let m := inst2 (col F) w d
           Γ ⊢[PRAAx] neg (inst2 mark (i*B+k) d ≐ inst2 mark (i*B+m) d) ⟶
             separates H (inst2 X k (pairT i y)) (inst2 X m (pairT i y)) s P) :
    let F := filter mixed tag X g
    let d := data M B (payload H s z y v x)
    Γ ⊢[PRAAx] inst2 mark (inst2 (term F (row F)) w d) d ≐
      inst2 mark (inst2 (term F (col F)) w d) d := by
  intro F d
  have hp := (retained hw).andE₂.andE₂.andE₂.andE₂.andE₂
  unfold d
  ipra_rw [term_at,term_at]
  exact marks_equal hp sep

#print axioms retained_mark

end LeanProofs.IPRA.Analysis.RationalMatrixFamilies.PairScan
