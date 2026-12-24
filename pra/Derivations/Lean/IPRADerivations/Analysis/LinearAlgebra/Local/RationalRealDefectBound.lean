import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalRowBound
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCoprimeProduct
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalGaussianEvaluation
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianL1
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.RationalSignedInteger

/-! # The real part of a Gaussian multiplication error as a rational bound -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

namespace LeanProofs.IPRA.Analysis.RationalRowEvaluation

open_ipra
open ComplexLogarithmRemainder (re)
open GaussianL1 (norm1)
open GaussianRationalMetric (bounded)
open RationalArithmetic (represents multiply)
open RationalDivision (subtract)
open RationalGaussianEmbedding (embed)
open RationalIntegralBlocks (integerBasis integerRect)
open RationalIntegralRepresentation (integer_product)
open RationalRepresentations (represents_multiply represents_negative scalar_add_same scalar_congr)
open RationalSignedInteger (natCode natCode_represents)
open RationalStarAlgebraTraceForm (algMul)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem product_one {u v : PTm n} {a b : ZT n}
    (hu : Γ ⊢[PRAAx] represents u a one) (hv : Γ ⊢[PRAAx] represents v b one) :
    Γ ⊢[PRAAx] represents (multiply u v) (a*b) one :=
  scalar_congr (.eqRefl _) (ZT.derive rfl) (one_mul one)
    (represents_multiply _ _ _ _ _ _ hu hv)

private theorem difference_one {u v : PTm n} {a b : ZT n}
    (hu : Γ ⊢[PRAAx] represents u a one) (hv : Γ ⊢[PRAAx] represents v b one) :
    Γ ⊢[PRAAx] represents (subtract u v) (a + -b) one :=
  scalar_add_same _ _ _ _ one (le_refl one) hu (represents_negative _ _ _ hv)

theorem real_defect_bound {E d Q U V X Y Δ : PTm n}
    (base : Γ ⊢[PRAAx] integerBasis E d)
    (iu : Γ ⊢[PRAAx] integerRect U one d) (iv : Γ ⊢[PRAAx] integerRect V one d)
    (ix : Γ ⊢[PRAAx] integerRect X d one) (iy : Γ ⊢[PRAAx] integerRect Y d one)
    (err : Γ ⊢[PRAAx] le (norm1 (defect E d Q U V X Y)) Δ) :
    Γ ⊢[PRAAx] bounded (embed (subtract (multiply (natCode Q) (dot U d (algMul E d X Y)))
      (subtract (multiply (dot U d X) (dot U d Y)) (multiply (dot V d X) (dot V d Y))))) Δ one := by
  have h := difference_one
    (product_one (natCode_represents Q) (represents_dot iu (integer_product base ix iy)))
    (difference_one (product_one (represents_dot iu ix) (represents_dot iu iy))
      (product_one (represents_dot iv ix) (represents_dot iv iy)))
  refine (radius (scalar_congr (b := re (defect E d Q U V X Y)) (.eqRefl _)
    (ZT.derive ?_) (.eqRefl _) h) Δ).iffMpr (le_trans (le_add_right _ _) err)
  simp only [re_defect,ZT.toZ_add,ZT.toZ_neg,ZT.toZ_mul]
  ring

#print axioms real_defect_bound

end LeanProofs.IPRA.Analysis.RationalRowEvaluation
