import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaRamifiedOrder
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaProjectRamified
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaOneCurve

/-! High precision representatives of the two finite gap sums. Both start in degree at least two. -/

set_option autoImplicit false
set_option maxHeartbeats 2050000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open MonicProjection (lowZero subst_lowZero)
open HeckeColengthResidueSums (scalarVector subst_scalarVector)
open Primes (prime)
open ModularArithmetic (halfUnit subst_halfUnit odd_power)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def inertMain (p Q D R S d L : PTm n) :=
  let z := indeterminateJet Q D R S (succ d)
  jetAct Q D R S (succ d) L (gapRows Q D R S (succ d) z p two (succ d))
ipra_subst inertMain [subst_jetAct,subst_gapRows,subst_indeterminateJet]

def ramifiedMain (p Q D R S d L : PTm n) :=
  let z := indeterminateJet Q D R S (succ d)
  jetAct Q D R S (succ d) L (ramifiedSeries Q D R S (succ d) z p d)
ipra_subst ramifiedMain [subst_jetAct,subst_ramifiedSeries,subst_indeterminateJet]

theorem inert_main_order (p Q D R S d L : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] jetVanish Q D (succ d) (inertMain p Q D R S d L) two := by
  have z := jet_monomial_vanish Q D (succ d) one (unit (monicPacket Q D R S)) (Γ := Γ)
  have e : Γ ⊢[PRAAx] two ≐ one+one := by ipra_ring
  ipra_rw [e] using [subst_jetVanish]
  exact jet_vanish_act _ _ _ _ _ _ _ _ (gap_rows_order _ _ _ _ _ _ _ _ _ _ hp z)

theorem ramified_main_order (p Q D R S d L : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] jetVanish Q D (succ d) (ramifiedMain p Q D R S d L) two := by
  have z := jet_monomial_vanish Q D (succ d) one (unit (monicPacket Q D R S)) (Γ := Γ)
  have e : Γ ⊢[PRAAx] two ≐ one+one := by ipra_ring
  ipra_rw [e] using [subst_jetVanish]
  exact jet_vanish_act _ _ _ _ _ _ _ _ (ramified_order _ _ _ _ _ _ _ _ _ hp z)

theorem project_inert_main (p Q D I R S s d L : PTm n)
    (h : Γ ⊢[PRAAx] coeffHom projectBody Q D R S p I zero s (pairT p I)) :
    let N := succ d
    let z := indeterminateJet p I zero s N
    Γ ⊢[PRAAx] projectJet p I N (inertMain p Q D R S d L) ≐
      jetAct p I zero s N (scalarVector p I one L) (gapRows p I zero s N z p two N) := by
  intro N z
  refine (jet_map_act _ _ _ _ _ _ _ _ _ _ _ _ _ h).eqTrans ?_
  refine jet_act_congr _ _ _ _ _ (project_body _ _ _) ?_
  refine (jet_map_gap_rows _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h).eqTrans ?_
  have e := jet_map_indeterminate _ _ _ _ _ _ _ _ _ _ N h
  ipra_rw [e] using [subst_gapRows]

theorem project_ramified_main (p Q D I R S s d L : PTm n)
    (h : Γ ⊢[PRAAx] coeffHom projectBody Q D R S p I zero s (pairT p I))
    (hh : Γ ⊢[PRAAx] homScale projectBody Q D p I (pairT p I) (halfUnit Q) (halfUnit p)) :
    let N := succ d
    let z := indeterminateJet p I zero s N
    Γ ⊢[PRAAx] projectJet p I N (ramifiedMain p Q D R S d L) ≐
      jetAct p I zero s N (scalarVector p I one L) (ramifiedSeries p I zero s N z p d) := by
  intro N z
  refine (jet_map_act _ _ _ _ _ _ _ _ _ _ _ _ _ h).eqTrans ?_
  refine jet_act_congr _ _ _ _ _ (project_body _ _ _) ?_
  refine (project_ramified_series _ _ _ _ _ _ _ _ _ _ h hh).eqTrans ?_
  have e := jet_map_indeterminate _ _ _ _ _ _ _ _ _ _ N h
  unfold projectJet
  ipra_rw [e] using [subst_ramifiedSeries]

#print axioms inert_main_order
#print axioms ramified_main_order
#print axioms project_inert_main
#print axioms project_ramified_main

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
