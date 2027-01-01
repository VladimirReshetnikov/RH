import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicUnitNonzero
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalTraceOneRecovery

/-! The recovered unit correction has a nonzero constant coefficient.
Its exact action on the first basis vector suffices at any mesh. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalTraceOne

open_ipra
open LeanProofs.IPRA.Analysis
open IntegerHankelRecovery (constantCode)
open RationalIntegerNormalization (integerCode)
open RationalMonicKernel (zeroAt subst_zeroAt nonzero_of_first_unit)
open TerminalCrossScalar (rows subst_rows)
open TerminalLatticeCyclic (moments)
open TerminalLatticeSource (integers observed observed_model)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem unit_live (F m : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (int : Γ ⊢[PRAAx] integers F m) (rank : Γ ⊢[PRAAx] TerminalEulerRank.test F m) :
    Γ ⊢[PRAAx] neg (zeroAt (rows
      (constantCode (moments F m) m (integerCode (ZT.ofNat one))) m) m) := by
  have h := acts_as_one F (observed F m zero) m hm (observed_model F m zero hm int rank).andE₁
  ipra_rw [← observed_packet F m zero hm int rank] using [subst_zeroAt,subst_rows]
  exact nonzero_of_first_unit hm (RationalColumnComposition.restrict h)

#print axioms unit_live

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalTraceOne
