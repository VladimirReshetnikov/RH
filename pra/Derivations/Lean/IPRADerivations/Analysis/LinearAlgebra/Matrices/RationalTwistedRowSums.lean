import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRowCommutation
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRowSynthesis
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTwistCommutation
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTwistSupport

/-! # A common image from twisted first factors

The second factor may vary between complex coordinates. It is
shared by the two real coordinates of each pair. A complex
normalization on the first sum then passes through the remaining
row operation and the inverse metric. -/

set_option autoImplicit false
set_option maxHeartbeats 2550000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.RationalRowProducts

open_ipra

open GaussianPolynomialDeterminantTerms (subst_cell)
open RationalArgmin (subst_rationalEq)
open RationalGaussianEmbedding (subst_scalarZero)
open RationalLiftCompression (adjointImage)
open RationalMatrixAlgebra
open RationalPositiveDefiniteInverse (ratInv)
open RationalPrimeValuation (nonzero)
open RationalRealification (realify scalarAction subst_scalarAction repeatRows repeated_at
  scalarAction_ratInv_realify)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {h w E Q S F : PTm 2}
  {a b s r d x z P X Y G V m k L : PTm n}

theorem respects_pairs (a b s r d z : PTm n) (S : PTm 2) :
    Γ ⊢[PRAAx] respects (scalarAction a b s) (repeatRows S) (s*two) r d z := by
  unfold respects respectsAt
  ipra_enter [hi,hj] using [subst_scalarAction,subst_inst2,subst_matEq,subst_cell,
    subst_scalarZero,subst_rationalEq,PTm.subst_mul,InductTactics.subst_two]
  exact repeated_at _ _ _ _ _ S hi hj

def coefficients (X Y P : PTm n) (S : PTm 2) (s r d z : PTm n) :=
  matMul (ratInv (realify X Y s s) (s*two))
    (actRows (repeatRows S) P (s*two) r d z) (s*two) (s*two) d

theorem twisted_coefficients
    (hn : Γ ⊢[PRAAx] nonzero (determinant (realify X Y s s) (s*two)))
    (split : Γ ⊢[PRAAx] splitTables h Q (repeatRows S) F (s*two) r d x z)
    (first : Γ ⊢[PRAAx] matEq (matMul (scalarAction a b s) (combine h w Q (s*two) r x)
      (s*two) (s*two) r) P (s*two) r) :
    let t := s*two
    Γ ⊢[PRAAx] matEq (matMul (scalarAction a b s)
      (matMul (ratInv (realify X Y s s) t) (combine h w F t d x) t t d) t t d)
      (coefficients X Y P S s r d z) t d := by
  intro t
  have reduced := matEq_trans (matMul_congr_right _ _ _ _ (combine_split w split))
    (actRows_left (respects_pairs a b s r d z S) first)
  unfold coefficients
  ipra_mat_mul [scalarAction_ratInv_realify a b hn, reduced]

theorem twisted_image
    (hn : Γ ⊢[PRAAx] nonzero (determinant (realify X Y s s) (s*two)))
    (evals : Γ ⊢[PRAAx] factors h E F (s*two) m x (matMul G V m m k) k d L)
    (split : Γ ⊢[PRAAx] splitTables h Q (repeatRows S) F (s*two) r d x z)
    (first : Γ ⊢[PRAAx] matEq (matMul (scalarAction a b s) (combine h w Q (s*two) r x)
      (s*two) (s*two) r) P (s*two) r) :
    let t := s*two
    let B := synthesis h w E t m x
    Γ ⊢[PRAAx] matEq (matMul (scalarAction a b s)
      (adjointImage G (realify X Y s s) B V m t k) t t k)
      (matMul (coefficients X Y P S s r d z) L t d k) t k :=
  normalized_image evals (twisted_coefficients hn split first)

#print axioms respects_pairs
#print axioms twisted_coefficients
#print axioms twisted_image

end LeanProofs.IPRA.Analysis.RationalRowProducts
