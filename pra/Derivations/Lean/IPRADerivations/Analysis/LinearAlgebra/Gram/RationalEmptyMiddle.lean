import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFullTestBound
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalEmptyTail

/-! # The middle determinant bound for a cut with no extra columns -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants

open_ipra
open LeanProofs.IPRA.Foundations.DemandClosure (maximum_right)
open RationalGramFactors (disc)
open RationalSupMetric (denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N f d : PTm n}

theorem Cut.empty_middle (x : Cut n) (H b c Δ : PTm n) (hn : Γ ⊢[PRAAx] le one N)
    (eq : Γ ⊢[PRAAx] x.q ≐ zero) :
    Γ ⊢[PRAAx] x.middleBound H b N f c d one Δ zero := by
  let D := disc H (x.middle H b) b x.q
  have unit : Γ ⊢[PRAAx] magnitude D ≐ denominatorOf D := empty_magnitude _ eq
  have price := le_trans (le_congr (one_mul d) (.eqRefl _) (mul_le_mul_right d (pw_one_le hn f)))
    (maximum_right c (pw N f*d))
  unfold middleBound
  dsimp only
  ipra_rw [pw_zero Δ,one_mul d,one_mul]
  exact le_congr (mul_comm _ _) (congrMul unit.eqSymm (.eqRefl _))
    (mul_le_mul_left (denominatorOf D) (pw_le_pw two price))

#print axioms Cut.empty_middle

end LeanProofs.IPRA.Analysis.PairedDiscriminants
