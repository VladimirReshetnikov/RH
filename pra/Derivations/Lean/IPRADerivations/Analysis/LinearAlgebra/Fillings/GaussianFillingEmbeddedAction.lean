import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingEmbedding
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingRestriction

/-! Acting on the embedded diagram amounts to taking the extended
source fillings as column labels of the target matrix. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianFillingExtension

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.MasterCertificate (subst_entry)
open GaussianFillingAction (operator matrix operator_restriction)
open GaussianRationalRightMapRank (rightMap)
open TerminalFillingDiagramGrid (markedRowsValid)
open TerminalFillingDiagramRows (increasingFillings subst_diagramRowValid)
open TerminalFillingProductAction (fillingValid subst_fillingValid retainedFillingCount
  subst_retainedFillingCount)

variable {n : ℕ} {Γ : List (Fm PTm n)} {D E M W B : PTm n}

theorem embedded_marked (hd : Γ ⊢[PRAAx] fillingValid D (M*W))
    (fit : Γ ⊢[PRAAx] fits E (M*W)) (align : Γ ⊢[PRAAx] aligned D E M W B) :
    Γ ⊢[PRAAx] markedRowsValid E (embedded D E M W B) (M*W) (retainedFillingCount D (M*W)) := by
  unfold markedRowsValid
  ipra_enter [hi] with [hd,fit,align] using [subst_fillingValid,subst_fits,subst_aligned,
    subst_embedded,subst_retainedFillingCount,subst_entry,subst_diagramRowValid]
  exact (embedded_at hd fit align hi).andE₁

theorem operator_embedding (A : PTm n) (hd : Γ ⊢[PRAAx] fillingValid D (M*W))
    (he : Γ ⊢[PRAAx] fillingValid E (M*W))
    (fit : Γ ⊢[PRAAx] fits E (M*W)) (align : Γ ⊢[PRAAx] aligned D E M W B) :
    let d := M*W
    let m := retainedFillingCount E d
    let s := retainedFillingCount D d
    Γ ⊢[PRAAx] rightMap (operator E A d) (embedding D E M W B) m m s ≐
      matrix E A d (increasingFillings E d) (embedded D E M W B) m s :=
  operator_restriction A he (embedded_marked hd fit align)

#print axioms embedded_marked
#print axioms operator_embedding

end LeanProofs.IPRA.Analysis.GaussianFillingExtension
