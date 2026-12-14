import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaFunctionalBranches
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaParameterReduction

/-! # Project the right side of the formal group equation

The first error term is in the equation for the parameter Y.
The second records the tail after the initial power of Y. Both
are multiplied by X^I before projection. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra
open Primes (prime)
open Fermat (subst_prime)
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded sequence_eq_of_entries)
open HeckeColengthResidueSums (scalarVector subst_scalarVector)
open HeckeColengthResidueScalar (scalar_vector_multiply)
open TerminalRowMultiplicity (digitRows subst_digitRows)
open HeckeColengthResidueAdd (sumVector subst_sumVector)
open ModularArithmetic (halfUnit subst_halfUnit odd_power)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def parameterEquation (q D I R S d Y W m : PTm n) :=
  let n := succ d
  jetVanish q D n Y one ⋏
    Y ≐ jetAdd q D n (jetAdd q D n (indeterminateJet q D R S n) (jetPower q D R S n Y m))
      (jetAct q D R S n (generatorPower q D R S I) W)
ipra_subst parameterEquation [subst_jetVanish,subst_jetAdd,subst_indeterminateJet,subst_jetPower,
  subst_jetAct,subst_generatorPower]

def functionalSource (s : CurveBranch) (q p D I R S d C Y T : PTm n) :=
  jetAdd q D (succ d) (s.parameterTerm q D R S d C Y p)
    (jetAct q D R S (succ d) (generatorPower q D R S I) T)
ipra_subst functionalSource [subst_jetAdd,CurveBranch.subst_parameterTerm,subst_jetAct,subst_generatorPower]

theorem functional_source_projection (s : CurveBranch) (q p D I R S U V d C Y W T : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (packet : Γ ⊢[PRAAx] parameterPacket q p D I R S U V)
    (eq : Γ ⊢[PRAAx] parameterEquation q D I R S d Y W (pw p s.step)) :
    Γ ⊢[PRAAx] projectJet p I (succ d) (functionalSource s q p D I R S d C Y T) ≐
      s.rawSeries p I d (scalarVector p I one C) (unit (monicPacket p I zero zero)) := by
  have he : Γ ⊢[PRAAx] le one s.step := by
    cases s
    · exact Common.one_le_two
    · exact le_refl _
  have read := parameter_reduction p q D I R S U V d s.step Y W hp packet he eq.andE₁ eq.andE₂
  unfold parameterPacket at packet
  ipra_rcases packet as ⟨pos,hq,div,lo,hi,dim,hR,low,root,inv⟩
  have hom := projection_hom p q D I R S zero pos hq div lo hi hR low
  have proj := project_kernel_jet p q D I R S U (succ d) (functionalSource s q p D I R S d C Y T)
    (s.parameterTerm q D R S d C Y p) T pos hq div lo hi dim hR low root (.eqRefl _)
  unfold CurveBranch.rawSeries
  cases s with
  | inert =>
    refine proj.eqTrans ((jet_map_act _ _ _ _ _ _ _ _ _ _ _ _ _ hom).eqTrans ?_)
    refine jet_act_congr _ _ _ _ _ (project_body _ _ _) ?_
    refine (jet_map_power _ _ _ _ _ _ _ _ _ _ _ _ _ hom).eqTrans ?_
    exact jet_power_congr _ _ _ _ _ read (.eqRefl _)
  | ramified =>
    refine proj.eqTrans ((jet_map_act _ _ _ _ _ _ _ _ _ _ _ _ _ hom).eqTrans ?_)
    refine jet_act_congr _ _ _ _ _ (project_body _ _ _) ?_
    exact (jet_map_mul _ _ _ _ _ _ _ _ _ _ _ _ _ hom).eqTrans (jet_mul_congr _ _ _ _ _ read read)

#print axioms functional_source_projection

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
