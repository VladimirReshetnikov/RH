import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalGainClassNumerator
import IPRADerivations.Core.LinearCombination

/-! The centered combination keeps the original positive near term,
negative left far term, and positive unrestricted far term. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainClassCentered

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Clear the actual far place weight using its checked product with
the far cutoff. The smoothed numerators use X·X! and N·N!. -/
theorem normalize (X N b W u c A E F G : PTm n)
    (weight : Γ ⊢[PRAAx] N*W ≐ X*b)
    (balance : Γ ⊢[PRAAx] fact X*(A+u*(W*F)) ≐ c*(fact X*(W*G))+u*((fact N*b)*E)) :
    Γ ⊢[PRAAx] (N*fact X)*A+b*(u*(X*fact X)*F) ≐
      b*(u*(N*fact N)*E+c*(X*fact X)*G) := by
  ipra_lc 𝔞 N*natEq balance - 𝔞 (u*fact X*F)*natEq weight + 𝔞 (c*fact X*G)*natEq weight

/-- The two left center terms share their observation and cancel. The
unrestricted far log and center contribute the remaining correction. -/
theorem priced (H K q u c b A e f g Xlog Nlog Rlog Hpos Hneg Cpos Cneg S : PTm n)
    (balance : Γ ⊢[PRAAx] S*A+b*(u*H*f) ≐ b*(u*K*e+c*H*g)) :
    let nearPos := q*(e+H*Hneg)
    let nearNeg := H*(Xlog+q*Hpos)
    let farPos := q*(f+K*Hneg)
    let farNeg := K*(Nlog+q*Hpos)
    let fullPos := g+K*Cneg
    let fullNeg := K*(Rlog+Cpos)
    let positive := u*K*nearPos+H*(u*farNeg+c*q*fullPos)
    let negative := u*K*nearNeg+H*(u*farPos+c*q*fullNeg)
    let logPos := H*K*(u*Xlog+c*q*(Rlog+Cpos))
    let logNeg := H*K*(u*Nlog+c*q*Cneg)
    Γ ⊢[PRAAx] q*S*A+b*(negative+logNeg) ≐ b*(positive+logPos) := by
  intro nearPos nearNeg farPos farNeg fullPos fullNeg positive negative logPos logNeg
  ipra_lc [positive,negative,logPos,logNeg,nearPos,nearNeg,farPos,farNeg,fullPos,fullNeg] 𝔞 q*natEq balance

#print axioms normalize
#print axioms priced

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainClassCentered
