import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaSignedPacket
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaCurveSums
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaProjectEquations

/-! Compare an independent high precision exponent with the explicit gap sum after projection. -/

set_option autoImplicit false
set_option maxHeartbeats 2250000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open MonicProjection (lowZero subst_lowZero)
open HeckeColengthResidueSums (scalarVector subst_scalarVector)
open Primes (prime)
open ModularArithmetic (halfUnit subst_halfUnit odd_power)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem inert_projection (p Q D I R S U V d Y L A Z W : PTm n)
    (packet : Γ ⊢[PRAAx] parameterPacket Q p D I R S U V)
    (primeP : Γ ⊢[PRAAx] prime p) (ord : Γ ⊢[PRAAx] jetVanish Q D (succ d) Y one)
    (param : Γ ⊢[PRAAx] Y ≐ jetAdd Q D (succ d)
      (jetAdd Q D (succ d) (indeterminateJet Q D R S (succ d)) (jetPower Q D R S (succ d) Y (pw p two)))
      (jetAct Q D R S (succ d) (generatorPower Q D R S I) Z))
    (factor : Γ ⊢[PRAAx] A ≐ jetAdd Q D (succ d) (jetAct Q D R S (succ d) L (jetPower Q D R S (succ d) Y (succ p)))
      (jetAct Q D R S (succ d) (generatorPower Q D R S I) W)) :
    Γ ⊢[PRAAx] projectJet p I (succ d) A ≐ projectJet p I (succ d) (inertMain p Q D R S d L) := by
  unfold parameterPacket at packet
  ipra_rcases packet as ⟨hp,hQ,hd,hi,hD,big,hR,low,root,_⟩
  have h := projection_hom p Q D I R S zero hp hQ hd hi hD hR low
  have pos := le_trans Common.one_le_two hp
  have start := jet_map_vanish _ _ _ _ _ _ _ _ _ _ _ _ _ h ord
  have step := project_parameter _ _ _ _ _ _ zero _ _ _ _ _ hp hQ hd hi hD big hR low root param
  have read := project_inert_equation _ _ _ _ _ _ zero _ _ _ _ _ _ hp hQ hd hi hD big hR low root factor
  refine (inert_one_curve _ _ _ _ _ _ _ _ primeP hi (pw_one_le pos I) start step read).eqTrans ?_
  exact (project_inert_main _ _ _ _ _ _ _ _ _ h).eqSymm

theorem ramified_projection (p Q D I R S U V d Y L A Z W : PTm n)
    (packet : Γ ⊢[PRAAx] parameterPacket Q p D I R S U V)
    (primeP : Γ ⊢[PRAAx] prime p) (ord : Γ ⊢[PRAAx] jetVanish Q D (succ d) Y one)
    (op : Γ ⊢[PRAAx] rem p two ≐ one) (oQ : Γ ⊢[PRAAx] rem Q two ≐ one)
    (param : Γ ⊢[PRAAx] Y ≐ jetAdd Q D (succ d)
      (jetAdd Q D (succ d) (indeterminateJet Q D R S (succ d)) (jetPower Q D R S (succ d) Y p))
      (jetAct Q D R S (succ d) (generatorPower Q D R S I) Z))
    (factor : Γ ⊢[PRAAx] doubleAt Q D (succ d) A
      (jetAdd Q D (succ d) (jetAct Q D R S (succ d) L (jetMul Q D R S (succ d) Y Y))
        (jetAct Q D R S (succ d) (generatorPower Q D R S I) W)) two) :
    Γ ⊢[PRAAx] projectJet p I (succ d) A ≐ projectJet p I (succ d) (ramifiedMain p Q D R S d L) := by
  unfold parameterPacket at packet
  ipra_rcases packet as ⟨hp,hQ,hd,hi,hD,big,hR,low,root,_⟩
  have h := projection_hom p Q D I R S zero hp hQ hd hi hD hR low
  have pos := le_trans Common.one_le_two hp
  have start := jet_map_vanish _ _ _ _ _ _ _ _ _ _ _ _ _ h ord
  have step := project_parameter _ _ _ _ _ _ zero _ _ _ _ _ hp hQ hd hi hD big hR low root param
  have read := project_ramified_equation _ _ _ _ _ _ zero _ _ _ _ _ _ hp hQ hd hi hD big hR low root factor
  have hh := half_projection _ _ _ _ pos (le_trans Common.one_le_two hQ) hd hD op oQ
  have norm := project_normalized p I (succ d) A pos
  refine (ramified_one_curve _ _ _ _ _ _ _ _ primeP hi (pw_one_le pos I) start step op read norm).eqTrans ?_
  exact (project_ramified_main _ _ _ _ _ _ _ _ _ h hh).eqSymm

#print axioms inert_projection
#print axioms ramified_projection

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
