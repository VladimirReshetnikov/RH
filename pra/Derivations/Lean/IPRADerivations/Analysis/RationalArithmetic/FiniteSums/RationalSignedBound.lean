import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalSignedSize
import IPRADerivations.Analysis.RationalArithmetic.RationalArithmetic

/-! # Clearing the denominator of a rational represented by a signed sum -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalEnergyComparison

open_ipra
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_congr zabs_scale)
open RationalArithmetic (represents)
open RationalSupMetric (numeratorOf denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)} {c q : PTm n}

theorem absolute_cross {w : ZT n} (rep : Γ ⊢[PRAAx] represents c w q) :
    Γ ⊢[PRAAx] q*zabs (numeratorOf c) ≐ denominatorOf c*zabs w := by
  refine (zabs_scale _ _).eqSymm.eqTrans ((zabs_congr ?_).eqTrans (zabs_scale _ _))
  have eq := ZT.toZ_eq rep
  rw [ZT.toZ_mul,ZT.toZ_mul] at eq ⊢
  exact (_root_.mul_comm _ _).trans (eq.symm.trans (_root_.mul_comm _ _))

theorem signed_bound {f : ZB} {A : PTm 2} {N x y : PTm n}
    (rep : Γ ⊢[PRAAx] represents c (f.sum N x) q)
    (h : Γ ⊢[PRAAx] majorizes f A N x y) :
    Γ ⊢[PRAAx] le (q*zabs (numeratorOf c)) (denominatorOf c*ap2 (sumF A) N y) :=
  le_congr (absolute_cross rep).eqSymm (.eqRefl _) (mul_le_mul_left _ (signed_size h))

#print axioms signed_bound

end LeanProofs.IPRA.Analysis.RationalEnergyComparison
