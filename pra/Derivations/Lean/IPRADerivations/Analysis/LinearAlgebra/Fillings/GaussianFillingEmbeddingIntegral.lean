import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingEmbedding
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingRowDenominator

/-! # The integral embedding between aligned diagrams

The coordinate inclusion uses identity inputs. Every column arising
from an extended filling therefore has integral entries. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianFillingExtension

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open GaussianFillingAction (inclusion_integer identityInputs_integer)
open GaussianIntegerCells (integerRect)
open TerminalFillingProductAction (fillingValid retainedFillingCount)

variable {n : ℕ} {Γ : List (Fm PTm n)} {D E M W B : PTm n}

theorem embedding_integer (hd : Γ ⊢[PRAAx] fillingValid D (M*W))
    (he : Γ ⊢[PRAAx] fillingValid E (M*W))
    (fit : Γ ⊢[PRAAx] fits E (M*W)) (align : Γ ⊢[PRAAx] aligned D E M W B) :
    Γ ⊢[PRAAx] integerRect (embedding D E M W B)
      (retainedFillingCount E (M*W)) (retainedFillingCount D (M*W)) :=
  inclusion_integer he (embedded_extensions hd fit align) (identityInputs_integer _ _)

#print axioms embedding_integer

end LeanProofs.IPRA.Analysis.GaussianFillingExtension
