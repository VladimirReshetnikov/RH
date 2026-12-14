import IPRADerivations.Algebra.FiniteSeries.DiagonalHead
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaJetHalf

/-! The ramified correction in the one-curve expansion.

Retain one half of the initial square, both copies of each positive
gap and the remaining diagonal rows. The other half is written on the
same side as the correction so that no subtraction of codes is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Analysis
open ModularArithmetic (halfUnit subst_halfUnit)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def headHalf (q F R S N A : PTm n) :=
  jetScale q F N (halfUnit q) (jetPower q F R S N A two)
ipra_subst headHalf [subst_jetScale,subst_jetPower,subst_halfUnit]

def ramifiedSeries (q F R S N A p t : PTm n) :=
  let G := gapRow q F R S N A p one (succ t) zero
  let add := jetAdd q F N
  add (headHalf q F R S N A) (add (add G G) (diagonalTail q F R S N A p t))
ipra_subst ramifiedSeries [subst_jetAdd,subst_headHalf,subst_gapRow,subst_diagonalTail]

theorem ramified_square (q F R S N A p t a : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hp : Γ ⊢[PRAAx] le one p) (hA : Γ ⊢[PRAAx] jetVanish q F N A a)
    (endAt : Γ ⊢[PRAAx] le N (a*pw p (succ t)))
    (odd : Γ ⊢[PRAAx] rem q two ≐ one) :
    let Y := lacunary q F R S N A p one (succ t) zero
    Γ ⊢[PRAAx] jetMul q F R S N Y Y ≐
      jetAdd q F N (headHalf q F R S N A) (ramifiedSeries q F R S N A p t) := by
  intro Y
  have half := jet_add_halves_power q F R S N A two hq odd hF hR
  refine (lacunary_square _ _ _ _ _ _ _ _ _ hq hF hR hp hA endAt).eqTrans ?_
  refine (diagonal_head _ _ _ _ _ _ _ _ hq hF hR).eqTrans ?_
  exact (jet_add_congr _ _ _ half.eqSymm (.eqRefl _)).eqTrans
    (jet_add_assoc _ _ _ _ _ _ (le_trans Common.one_le_two hq))

#print axioms ramified_square

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
