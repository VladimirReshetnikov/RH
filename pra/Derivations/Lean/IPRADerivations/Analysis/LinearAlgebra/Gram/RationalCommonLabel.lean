import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalCommonSpan

/-! # Bounding the loss of common columns by two blocks

An invertible test minor bounds the exceptional width by the number
of test rows. When this is twice the block size, at least i − 2 full
blocks remain among the common columns. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.Cut

open_ipra
open RationalExceptionalImage (certificate)
open RationalIndependentColumns (nullity split_width_le)
open RationalMatrixAlgebra (matMul)
open RationalMatrixTraceAndProjectors (matSub)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem block_count {w p q i : PTm n}
    (hw : Γ ⊢[PRAAx] le one w) (size : Γ ⊢[PRAAx] p+q ≐ w*i)
    (cap : Γ ⊢[PRAAx] le q (two*w)) :
    Γ ⊢[PRAAx] le i (quo p w+two) := by
  have div := Division.lt_mul_succ_quo (x := p) (Common.pos_of_one_le hw)
  have full : Γ ⊢[PRAAx] lt (w*i) (w*succ (quo p w+two)) := by
    ipra_le! with [div,size,cap]
  have strict := AlgebraTactics.mul_cancel_lt full
  ipra_le! with [strict]

theorem label_bound (x : Cut n) (k : PTm n) {P H U V G b e m τ M f R i : PTm n}
    (hf : Γ ⊢[PRAAx] le one f)
    (data : Γ ⊢[PRAAx] x.prepared P H U V G b e m τ M f)
    (h : Γ ⊢[PRAAx] certificate (matMul G x.extra e b x.q) R e x.q)
    (rows : Γ ⊢[PRAAx] e ≐ two*(two*f))
    (ker : Γ ⊢[PRAAx] nullity P (matSub U V b b) b b ≐ two*f*i) :
    Γ ⊢[PRAAx] le (monus k one) (quo x.p (two*f)+monus k i+one) := by
  have cap := le_congr (.eqRefl x.q) rows (split_width_le (test_inverse h))
  have blocks := block_count (p := x.p) (Common.one_le_mul _ _ Common.one_le_two hf)
    (data.andE₂.andE₁.eqSymm.eqTrans ker) cap
  apply Order.monus_le_of_le_add
  ipra_le sl (Common.le_add_monus k i) + sl blocks

#print axioms label_bound

end LeanProofs.IPRA.Analysis.PairedDiscriminants.Cut
