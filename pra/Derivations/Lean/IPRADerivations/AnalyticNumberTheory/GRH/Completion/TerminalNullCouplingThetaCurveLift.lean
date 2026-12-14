import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaCurveProjection

/-! A one-curve expansion with a computed residual in the original high precision packet.

The parameter and projected logarithm equations may each have their
own error divisible by the parameter. The corrected exponent uses
one residual with zero constant and linear terms. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open MonicProjection (lowZero subst_lowZero)
open HeckeColengthResidueSums (scalarVector subst_scalarVector)
open Primes (prime)
open ModularArithmetic (halfUnit subst_halfUnit odd_power)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem packet_residual (Q p D I R S U V N A B a : PTm n)
    (packet : Γ ⊢[PRAAx] parameterPacket Q p D I R S U V)
    (same : Γ ⊢[PRAAx] projectJet p I N A ≐ projectJet p I N B)
    (norm : Γ ⊢[PRAAx] jetAdd Q D N (jetZero Q D N) A ≐ A)
    (hA : Γ ⊢[PRAAx] jetVanish Q D N A a) (hB : Γ ⊢[PRAAx] jetVanish Q D N B a) :
    let E := residualJet Q p D I R S V N A B a
    Γ ⊢[PRAAx] jetVanish Q D N E a ⋏
      (A ≐ jetAdd Q D N B (jetAct Q D R S N (generatorPower Q D R S I) E)) := by
  unfold parameterPacket at packet
  ipra_rcases packet as ⟨hp,hQ,hd,_,hD,big,hR,_,root,inv⟩
  exact residual_jet _ _ _ _ _ _ _ _ _ _ _ _ hQ (le_trans Common.one_le_two hp)
    hd big hD hR root inv same norm hA hB

theorem inert_curve_lift (p Q D I R S U V d Y L A Z W : PTm n)
    (packet : Γ ⊢[PRAAx] parameterPacket Q p D I R S U V)
    (primeP : Γ ⊢[PRAAx] prime p) (ord : Γ ⊢[PRAAx] jetVanish Q D (succ d) Y one)
    (param : Γ ⊢[PRAAx] Y ≐ jetAdd Q D (succ d)
      (jetAdd Q D (succ d) (indeterminateJet Q D R S (succ d)) (jetPower Q D R S (succ d) Y (pw p two)))
      (jetAct Q D R S (succ d) (generatorPower Q D R S I) Z))
    (factor : Γ ⊢[PRAAx] A ≐ jetAdd Q D (succ d) (jetAct Q D R S (succ d) L (jetPower Q D R S (succ d) Y (succ p)))
      (jetAct Q D R S (succ d) (generatorPower Q D R S I) W))
    (norm : Γ ⊢[PRAAx] jetAdd Q D (succ d) (jetZero Q D (succ d)) A ≐ A)
    (hA : Γ ⊢[PRAAx] jetVanish Q D (succ d) A two) :
    let N := succ d
    let B := inertMain p Q D R S d L
    let E := residualJet Q p D I R S V N A B two
    Γ ⊢[PRAAx] jetVanish Q D N E two ⋏
      (A ≐ jetAdd Q D N B (jetAct Q D R S N (generatorPower Q D R S I) E)) := by
  have same := inert_projection _ _ _ _ _ _ _ _ _ _ _ _ _ _ packet primeP ord param factor
  have pos := le_trans Common.one_le_two primeP.andE₁
  exact packet_residual _ _ _ _ _ _ _ _ _ _ _ _ packet same norm hA
    (inert_main_order _ _ _ _ _ _ _ pos)

theorem ramified_curve_lift (p Q D I R S U V d Y L A Z W : PTm n)
    (packet : Γ ⊢[PRAAx] parameterPacket Q p D I R S U V)
    (primeP : Γ ⊢[PRAAx] prime p) (ord : Γ ⊢[PRAAx] jetVanish Q D (succ d) Y one)
    (op : Γ ⊢[PRAAx] rem p two ≐ one) (oQ : Γ ⊢[PRAAx] rem Q two ≐ one)
    (param : Γ ⊢[PRAAx] Y ≐ jetAdd Q D (succ d)
      (jetAdd Q D (succ d) (indeterminateJet Q D R S (succ d)) (jetPower Q D R S (succ d) Y p))
      (jetAct Q D R S (succ d) (generatorPower Q D R S I) Z))
    (factor : Γ ⊢[PRAAx] doubleAt Q D (succ d) A
      (jetAdd Q D (succ d) (jetAct Q D R S (succ d) L (jetMul Q D R S (succ d) Y Y))
        (jetAct Q D R S (succ d) (generatorPower Q D R S I) W)) two)
    (norm : Γ ⊢[PRAAx] jetAdd Q D (succ d) (jetZero Q D (succ d)) A ≐ A)
    (hA : Γ ⊢[PRAAx] jetVanish Q D (succ d) A two) :
    let N := succ d
    let B := ramifiedMain p Q D R S d L
    let E := residualJet Q p D I R S V N A B two
    Γ ⊢[PRAAx] jetVanish Q D N E two ⋏
      (A ≐ jetAdd Q D N B (jetAct Q D R S N (generatorPower Q D R S I) E)) := by
  have same := ramified_projection _ _ _ _ _ _ _ _ _ _ _ _ _ _ packet primeP ord op oQ param factor
  have pos := le_trans Common.one_le_two primeP.andE₁
  exact packet_residual _ _ _ _ _ _ _ _ _ _ _ _ packet same norm hA
    (ramified_main_order _ _ _ _ _ _ _ pos)

#print axioms packet_residual
#print axioms inert_curve_lift
#print axioms ramified_curve_lift

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
