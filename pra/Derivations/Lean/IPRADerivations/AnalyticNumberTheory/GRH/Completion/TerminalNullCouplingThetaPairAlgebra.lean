import IPRADerivations.Algebra.FiniteSeries.MapMatrixRows
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaRoutedPairs
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaProjectUnit

/-! Packed variables have the same constant coefficient in every monic
algebra of the given width. Their pair products may therefore be computed
before or after choosing the defining polynomial. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra
open MonicBasis (unit_basis)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem monic_same_unit (p I R S : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hI : Γ ⊢[PRAAx] le one I) (hR : Γ ⊢[PRAAx] lt R (pw p I)) :
    Γ ⊢[PRAAx] unit (monicPacket p I zero zero) ≐ unit (monicPacket p I R S) :=
  (unit_basis p I zero zero hp hI (pw_one_le (le_trans Common.one_le_two hp) I)).eqTrans
    (unit_basis p I R S hp hI hR).eqSymm

theorem packed_variable_unit (p I R S d L u : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hI : Γ ⊢[PRAAx] le one I) (hR : Γ ⊢[PRAAx] lt R (pw p I)) :
    Γ ⊢[PRAAx] packedVariable p I d L u ≐ jetMonomial p I (wordLength d L)
      (FiniteSeries.wordIndex d L (pw (succ d) u) one) (unit (monicPacket p I R S)) :=
  packed_variable_of_unit p I R S d L u (monic_same_unit _ _ _ _ hp hI hR)

theorem packed_pair_independent (p I R S d L u v k : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hI : Γ ⊢[PRAAx] le one I) (hR : Γ ⊢[PRAAx] lt R (pw p I)) :
    let N := wordLength d L
    Γ ⊢[PRAAx] jetMul p I R S N (jetPower p I R S N (packedVariable p I d L u) k)
      (packedVariable p I d L v) ≐ jetMul p I zero zero N
      (jetPower p I zero zero N (packedVariable p I d L u) k) (packedVariable p I d L v) :=
  packed_pair_of_unit _ _ _ _ _ _ _ _ _ hp hI hR (monic_same_unit _ _ _ _ hp hI hR)

#print axioms monic_same_unit
#print axioms packed_variable_unit
#print axioms packed_pair_independent

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
