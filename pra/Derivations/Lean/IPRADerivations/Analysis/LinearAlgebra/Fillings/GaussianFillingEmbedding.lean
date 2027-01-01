import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingExtension
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingIdentityInputs
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingIsometry

/-! # The coordinate embedding between consecutive diagrams

Use identity matrices in the larger dimensions and the extended
source fillings as the column labels. The resulting rectangular
matrix preserves the inner product even when the enumeration of
fillings changes. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 23000

namespace LeanProofs.IPRA.Analysis.GaussianFillingExtension

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.MasterCertificate (subst_entry)
open GaussianFillingAction (extensions inclusion identityInputs subst_inclusion subst_identityInputs
  inclusion_gram identityInputs_unitary)
open GaussianMatrixEnergy (squaredGain squaredGain_right_isometry)
open GaussianRationalRightMapRank (rightMap)
open SpreadCodedMatrixAlgebra (matId)
open SpreadOrthogonalProjector (gram)
open TerminalFillingProductAction (fillingValid subst_fillingValid retainedFillingCount
  subst_retainedFillingCount)
open TerminalFillingDiagramRows (subst_diagramRowValid subst_increasingFilling
  subst_copiesColumns subst_decodedFilling)

variable {n : ℕ} {Γ : List (Fm PTm n)} {D E M W B O m R : PTm n}

def embedding (D E M W B : PTm n) :=
  let d := M*W
  inclusion D d E d (embedded D E M W B) (identityInputs E d)

ipra_subst embedding

theorem embedded_extensions (hd : Γ ⊢[PRAAx] fillingValid D (M*W))
    (fit : Γ ⊢[PRAAx] fits E (M*W)) (align : Γ ⊢[PRAAx] aligned D E M W B) :
    Γ ⊢[PRAAx] extensions offset B D (M*W) E (M*W) (embedded D E M W B) := by
  unfold extensions
  ipra_enter [hi] with [hd,fit,align] using [subst_fillingValid,subst_fits,subst_aligned,
    subst_embedded,subst_retainedFillingCount,subst_entry,subst_diagramRowValid,
    subst_increasingFilling,subst_copiesColumns,subst_decodedFilling]
  exact embedded_at hd fit align hi

theorem embedding_gram (hd : Γ ⊢[PRAAx] fillingValid D (M*W))
    (he : Γ ⊢[PRAAx] fillingValid E (M*W))
    (fit : Γ ⊢[PRAAx] fits E (M*W)) (align : Γ ⊢[PRAAx] aligned D E M W B) :
    let m := retainedFillingCount E (M*W)
    let s := retainedFillingCount D (M*W)
    Γ ⊢[PRAAx] gram (embedding D E M W B) m s ≐ matId s :=
  inclusion_gram he (embedded_extensions hd fit align) (identityInputs_unitary _ _)

theorem embedding_gain (hd : Γ ⊢[PRAAx] fillingValid D (M*W))
    (he : Γ ⊢[PRAAx] fillingValid E (M*W))
    (fit : Γ ⊢[PRAAx] fits E (M*W)) (align : Γ ⊢[PRAAx] aligned D E M W B)
    (h : Γ ⊢[PRAAx] squaredGain O m (retainedFillingCount E (M*W)) R) :
    let b := retainedFillingCount E (M*W)
    let s := retainedFillingCount D (M*W)
    Γ ⊢[PRAAx] squaredGain (rightMap O (embedding D E M W B) m b s) m s R :=
  squaredGain_right_isometry (embedding_gram hd he fit align) h

#print axioms subst_embedding
#print axioms embedded_extensions
#print axioms embedding_gram
#print axioms embedding_gain

end LeanProofs.IPRA.Analysis.GaussianFillingExtension
