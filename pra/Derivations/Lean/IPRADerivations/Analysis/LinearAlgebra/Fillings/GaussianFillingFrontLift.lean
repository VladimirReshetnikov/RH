import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingFrontGram
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingFrontPullback
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianIsometryLift
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianSignedGram

/-! # Inserting the common row in a flag vector

Pulling the larger vector back through the isometry recovers the
smaller one up to sign. Their equal squared norms imply that the
larger vector lies entirely in the image of the isometry. -/

set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.Analysis.GaussianFillingBranch

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open GaussianFillingAction (columns initialFilling vector vector_canonical)
open GaussianIsometryLift (lift_of_equal_gram)
open GaussianRationalRightMapRank (rightMap)
open GaussianSignedGram (gram_sign twice)
open SpreadCodedMatrixAlgebra (matScale matScale_congr rightMap_canonical rightMap_scale_right)
open SpreadMatrixTrace (same chain flip)
open TerminalFillingProductAction (fillingValid retainedFillingCount)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A D d : PTm n}

theorem front_lift (W : PTm n) (ha : Γ ⊢[PRAAx] fillingValid A d)
    (hd : Γ ⊢[PRAAx] fillingValid D d) (b : Γ ⊢[PRAAx] branches A D d)
    (r : Γ ⊢[PRAAx] room A D d) (drop : Γ ⊢[PRAAx] dropped A D d)
    (ia : Γ ⊢[PRAAx] columns A d ≐ initialFilling A d)
    (id : Γ ⊢[PRAAx] columns D d ≐ initialFilling D d) :
    let m := retainedFillingCount D d
    let k := retainedFillingCount A d
    Γ ⊢[PRAAx] same (rightMap (embedding A D d) (vector A W d) m k one)
      (matScale (frontSign A D d) (vector D (frontInputs A W d) d) m one) m one := by
  intro m k
  let s := frontSign A D d
  have cases := frontSign_cases (Γ := Γ) A D d
  have norm := (gram_sign (vector A W d) k one cases).eqTrans
    (front_gram W ha hd b r drop ia id).eqSymm
  have lifted := lift_of_equal_gram (embedding_gram ha hd b) norm
    (front_pullback W ha hd b r drop ia id) (vector_canonical _ _ _)
  have signed := chain (flip (rightMap_scale_right _ _ _ _ _ _)) lifted
  exact chain (flip (twice cases (rightMap_canonical _ _ _ _ _)))
    (matScale_congr (.eqRefl s) signed)

#print axioms front_lift

end LeanProofs.IPRA.Analysis.GaussianFillingBranch
