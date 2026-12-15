import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaNetworkLift
import IPRADerivations.Algebra.FiniteSeries.RetractProduct
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaJetTotal
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaEvaluateQuadratic
import IPRADerivations.Algebra.FiniteSeries.QuadraticMap

/-! # Evaluate the full source series in a coefficient extension

The input B can be computed by summing in the larger algebra.
Only its total is compared with the exponent A. Use the image
of the base parameter even when it differs from the generator
of the extension. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open Coefficients
open MinorSubst (volume)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def extendedSource (p d L J r s X P B : PTm n) :=
  let q := pw p (d+d)
  let N := wordLength d L
  jetMul q J r s N P (jetExponential p (d+d) J r s X d N B (quo d two))

theorem jet_map_source (f : PTm 2) (a : FamilyNetwork n)
    (b d D R S J r s x W A B : PTm n)
    (hq : Γ ⊢[PRAAx] le one (pw a.p (d+d)))
    (hom : Γ ⊢[PRAAx] coeffHom f (pw a.p (d+d)) D R S (pw a.p (d+d)) J r s x)
    (sum : Γ ⊢[PRAAx] jetMap f (wordLength d (volume a.Q b a.m)) x A ≐ B) :
    let q := pw a.p (d+d)
    let L := volume a.Q b a.m
    let N := wordLength d L
    let X := MonicBasis.basis q D one
    let P := jetMap f N x (wordTable d L q D W)
    Γ ⊢[PRAAx] jetMap f N x (sourceJet a b d D R S W A) ≐
      extendedSource a.p d L J r s (inst2 f X x) P B := by
  intro q L N X P
  refine (jet_map_mul f _ _ _ _ _ _ _ _ _ _ _ _ hom).eqTrans ?_
  refine jet_mul_congr _ _ _ _ _ (.eqRefl _) ?_
  refine (jet_map_exponential f _ _ _ _ _ _ _ _ _ _ _ _ _ _ hq hom).eqTrans ?_
  ipra_rw [sum] using [subst_jetExponential]

theorem map_degree_factor (f : PTm 2) (q F R S J r s x X V D d : PTm n)
    (hom : Γ ⊢[PRAAx] coeffHom f q F R S q J r s x) :
    Γ ⊢[PRAAx] inst2 f (degreeFactor q F R S X V D d) x ≐
      degreeFactor q J r s (inst2 f X x) (inst2 f V x) D d :=
  (coeff_map_mul f _ _ _ _ _ _ _ _ _ _ _ hom).eqTrans
    (mul_pair_congr _ _ _ _ (coeff_map_power f _ _ _ _ _ _ _ _ _ X _ hom)
      (coeff_map_power f _ _ _ _ _ _ _ _ _ V d hom))

#print axioms jet_map_source
#print axioms map_degree_factor

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
