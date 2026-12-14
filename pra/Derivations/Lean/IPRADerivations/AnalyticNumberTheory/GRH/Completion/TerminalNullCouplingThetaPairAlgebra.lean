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
open HeckeColengthResidueAlgebra (product_congr)
open HeckeColengthResidueProductUnits (monic_residue_unit_square)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem same_unit (p I R S : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hI : Γ ⊢[PRAAx] le one I) (hR : Γ ⊢[PRAAx] lt R (pw p I)) :
    Γ ⊢[PRAAx] unit (monicPacket p I zero zero) ≐ unit (monicPacket p I R S) :=
  (unit_basis p I zero zero hp hI (pw_one_le (le_trans Common.one_le_two hp) I)).eqTrans
    (unit_basis p I R S hp hI hR).eqSymm

theorem packed_variable_unit (p I R S d L u : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hI : Γ ⊢[PRAAx] le one I) (hR : Γ ⊢[PRAAx] lt R (pw p I)) :
    Γ ⊢[PRAAx] packedVariable p I d L u ≐ jetMonomial p I (wordLength d L)
      (FiniteSeries.wordIndex d L (pw (succ d) u) one) (unit (monicPacket p I R S)) :=
  jet_monomial_congr _ _ _ (.eqRefl _) (same_unit _ _ _ _ hp hI hR)

theorem packed_pair_independent (p I R S d L u v k : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hI : Γ ⊢[PRAAx] le one I) (hR : Γ ⊢[PRAAx] lt R (pw p I)) :
    let N := wordLength d L
    Γ ⊢[PRAAx] jetMul p I R S N (jetPower p I R S N (packedVariable p I d L u) k)
      (packedVariable p I d L v) ≐ jetMul p I zero zero N
      (jetPower p I zero zero N (packedVariable p I d L u) k) (packedVariable p I d L v) := by
  have pos := le_trans Common.one_le_two hp
  refine Prf.eqTrans ?_ (packed_variable_pair p I d L u v k hp hI).eqSymm
  ipra_rw [packed_variable_unit p I R S d L u hp hI hR,packed_variable_unit p I R S d L v hp hI hR]
    using [subst_jetPower,subst_jetMul]
  refine (jet_mul_congr _ _ _ _ _ (jet_monomial_power _ _ _ _ _ _ _ _ pos) (.eqRefl _)).eqTrans ?_
  refine (jet_monomial_mul _ _ _ _ _ _ _ _ _ pos).eqTrans (jet_monomial_congr _ _ _ ?_ ?_)
  · unfold FiniteSeries.wordIndex letterIndex
    ipra_ring
  · exact (product_congr _ _ _ (monic_unit_power p I R S k hp hI hR) (.eqRefl _)).eqTrans
      ((monic_residue_unit_square p I R S hp hI hR).eqTrans (same_unit _ _ _ _ hp hI hR).eqSymm)

#print axioms packed_variable_unit
#print axioms packed_pair_independent

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
