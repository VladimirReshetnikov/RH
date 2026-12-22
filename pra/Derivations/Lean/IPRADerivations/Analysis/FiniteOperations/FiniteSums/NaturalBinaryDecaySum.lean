import IPRADerivations.Core.SumOrder
import IPRADerivations.Core.Powers
import IPRADerivations.Core.CommonLemmas

/-! # A bounded finite sum with binary decay in iPRA -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.NaturalBinaryDecaySum

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem step (D S a L : PTm n)
    (h : Γ ⊢[PRAAx] le (D*S+two*L) (D*(two*L)))
    (hL : Γ ⊢[PRAAx] le (D*a) L) :
    Γ ⊢[PRAAx] le ((D*two)*(S+a)+two*L) ((D*two)*(two*L)) := by
  have pays := mul_le_mul_left two hL
  have before : Γ ⊢[PRAAx] le ((D*two)*(S+a)+two*L) (two*(D*S+two*L)) :=
    le_congr (by ipra_ring) (by ipra_ring) (add_le_add_left (two*(D*S)+two*L) pays)
  exact le_trans before (le_congr (.eqRefl _) (by ipra_ring) (mul_le_mul_left two h))

/-- From `2^j a(j) ≤ L` for every included index, derive
`∑ a(j) ≤ 2L` with all comparisons in iPRA. -/
theorem sum_le_of_binary_decay (a : PTm 2) (M x L : PTm n)
    (h : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift M) ⟶
      le (pw two (var 0)*inst2 a (var 0) (Syn.shift x)) (Syn.shift L))) :
    Γ ⊢[PRAAx] le (ap2 (sumF a) M x) (two*L) := by
  let A : PTm (n+1) := two*Syn.shift L
  let S : PTm (n+1) := ap2 (sumF a) (var 0) (Syn.shift x)
  let D : PTm (n+1) := pw two (var 0)
  have bound : Γ ⊢[PRAAx] le (pw two M*ap2 (sumF a) M x+two*L) (pw two M*(two*L)) := by
    ipra_qfind_upto M with (le (D*S+A) (D*A)) (le_QF _ _) [A, S, D, pw, two, one]
    · exact le_congr
        ((congrAdd ((congrMul (pw_zero two) (sum_zero a x)).eqTrans (mul_zero one))
          (.eqRefl _)).eqTrans (zero_add _)).eqSymm
        ((congrMul (pw_zero two) (.eqRefl _)).eqTrans (one_mul _)).eqSymm (le_refl _)
    · refine le_congr
        (congrAdd (congrMul (pw_succ two (var 0)).eqSymm (sum_succ' a (var 0) (Syn.shift x)).eqSymm) (.eqRefl _))
        (congrMul (pw_succ two (var 0)).eqSymm (.eqRefl _)) ?_
      exact step D S (inst2 a (var 0) (Syn.shift x)) (Syn.shift L)
        Prf.hyp1 h.atBoundedStep
  exact Common.mul_cancel_le (pw_one_le Common.one_le_two M) (le_trans (le_add_right _ _) bound)

end LeanProofs.IPRA.Analysis.NaturalBinaryDecaySum
