import IPRADerivations.Analysis.Polynomials.RootFinding.Adequacy.GaussianRootSchedule
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Mangoldt.WeightedMangoldt
import IPRADerivations.Core.BinderTactics

/-!
# Positive powers in the support of the weighted von Mangoldt function

For every base `p ≥ 2`, the only possible exponent of a positive power
`j = p^e` is `val p j`. The factor `sg e` excludes the zeroth power.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.PrimePowerAddress

open_ipra
open LeanProofs.IPRA.Signum (sg)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val)
open LeanProofs.IPRA.AnalyticNumberTheory.Mobius (congrVal)
open LeanProofs.IPRA.AnalyticNumberTheory.WeightedMangoldt (ppI val_pw)
open LeanProofs.IPRA.Analysis.GaussianRootSchedule (binaryLength binary_length_correct)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- A positive exponent contributes exactly when it is the valuation and the power test succeeds. -/
theorem delta (p j e : PTm n) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] sg e*eqb (pw p e) j ≐ ppI p j*eqb e (val p j) := by
  refine .orE (eq_or_ne e (val p j)) ?_ ?_
  · ipra_branch index
    have power := congrAp2 powF index (.eqRefl p)
    exact (congrMul (Common.congrSg index) (Common.congrEqb power (.eqRefl j))).eqTrans
      ((congrMul (.eqRefl (ppI p j)) (eqb_of_eq index)).eqTrans (Common.mul_one_right _)).eqSymm
  · ipra_branch wrong with [hp]
    refine (mul_eq_zero_of_right (eqb_of_ne ?_)).eqTrans (mul_eq_zero_of_right (eqb_of_ne wrong)).eqSymm
    ipra_enter [hit] with [wrong,hp]
    exact wrong.impE ((val_pw e hp).eqSymm.eqTrans (congrVal (.eqRefl p) hit))

/-- Every power below the cutoff has exponent below its binary length. -/
theorem exponent_lt (p e N : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (inside : Γ ⊢[PRAAx] lt (pw p e) N) :
    Γ ⊢[PRAAx] lt e (binaryLength N) := by
  refine .orE (lt_or_le e (binaryLength N)) Prf.hyp0 ?_
  ipra_branch outside with [hp,inside]
  have reach := le_trans (binary_length_correct N).andE₁
    (le_trans (pw_le_pw_exp Common.one_le_two outside) (pw_le_pw e hp))
  exact le_lt_absurd _ reach inside

#print axioms delta
#print axioms exponent_lt

end LeanProofs.IPRA.AnalyticNumberTheory.PrimePowerAddress

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainPrimePowerAddress
export LeanProofs.IPRA.AnalyticNumberTheory.PrimePowerAddress
  (delta exponent_lt)
end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainPrimePowerAddress
