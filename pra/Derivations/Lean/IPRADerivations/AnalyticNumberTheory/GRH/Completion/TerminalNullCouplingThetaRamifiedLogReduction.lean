import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaRamifiedLogData
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaRamifiedProjectionSquare

/-! # The ramified correction from the two higher powers

Project 2A times the quadratic monomial from the full modulus.
The projected high terms then complete the Frobenius square. The
second derivative comparison is needed only on the original table. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open Primes (prime)
open Coefficients
open HeckeColengthResidueSums (scalarVector subst_scalarVector)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def ramifiedHighProjection (p I d A Y : PTm n) :=
  let γ := scalarVector p I two A
  let act := jetAct p I zero zero (succ d)
  let power := jetPower p I zero zero (succ d) Y
  jetAdd p I (succ d) (act (scalarVector p I two γ) (power (p+one)))
    (act (scalarVector p I (pred p) γ) (power (two*p)))
ipra_subst ramifiedHighProjection [subst_scalarVector,subst_jetAct,subst_jetPower,subst_jetAdd]

theorem ramified_log_projection_of_reduction (q p D I R S U V d A H Y : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (packet : Γ ⊢[PRAAx] parameterPacket q p D I R S U V)
    (lin : Γ ⊢[PRAAx] Y ≐ linearFrobeniusSeries p I zero zero d (unit (monicPacket p I zero zero)) one)
    (read : Γ ⊢[PRAAx] projectJet p I (succ d) H ≐ ramifiedHighProjection p I d A Y) :
    let γ := coeffScale q D two A
    let J := jetAdd q D (succ d) H (jetMonomial q D (succ d) two γ)
    Γ ⊢[PRAAx] projectJet p I (succ d) J ≐
      CurveBranch.ramified.rawSeries p I d (scalarVector p I two A) (unit (monicPacket p I zero zero)) := by
  intro γ J
  unfold parameterPacket at packet
  ipra_rcases packet as ⟨pos,hq,div,hi,hI,_,hR,low,_⟩
  have hom := projection_hom p q D I R S zero pos hq div hi hI hR low
  have h₁ := le_trans Common.one_le_two pos
  have image : Γ ⊢[PRAAx] scalarVector p I one γ ≐ scalarVector p I two A := by
    refine (project_scale p q D I two A h₁ (le_trans Common.one_le_two hq) div hI).eqTrans ?_
    refine (scale_mul p I two one A h₁).eqTrans ?_
    ipra_rw [Common.mul_one_right] using [subst_scalarVector]
  refine (jet_map_add _ _ _ _ _ _ _ _ _ _ _ _ _ hom).eqTrans ?_
  refine Prf.eqTrans ?_ (ramified_raw_series_of_reduction p I d A Y hp hi lin)
  refine jet_add_congr _ _ _ read ((jet_map_monomial _ _ _ _ _ _ _ _ _ _ _ _ _ hom).eqTrans ?_)
  exact jet_monomial_congr _ _ _ (.eqRefl _) ((project_body _ _ _).eqTrans image)

theorem ramified_log_data_of_reduction (p d D I R S U V a h A H Y : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (wide : Γ ⊢[PRAAx] le (p+one) D)
    (packet : Γ ⊢[PRAAx] parameterPacket (pw p (d+d)) p D I R S U V)
    (h₃ : Γ ⊢[PRAAx] le (succ two) p) (odd : Γ ⊢[PRAAx] rem p two ≐ one)
    (hh : let q := pw p (d+d)
      Γ ⊢[PRAAx] h ≐ monicMul q D R S (generatorPower q D R S (pred p)) A)
    (lin : Γ ⊢[PRAAx] Y ≐ linearFrobeniusSeries p I zero zero d (unit (monicPacket p I zero zero)) one)
    (read : Γ ⊢[PRAAx] projectJet p I (succ d) H ≐ ramifiedHighProjection p I d A Y)
    (second : Γ ⊢[PRAAx] ramifiedLogSecondEquation p (d+d) D R S d a H) :
    let s := CurveBranch.ramified
    Γ ⊢[PRAAx] slopeTests p d D R S a h (s.period p) ⋏
      projectedTable slopeProgram p I d (correctionData p d D R S V a h (s.period p))
        (s.reducedSeries p I zero zero d (scalarVector p I two A) (unit (monicPacket p I zero zero))) := by
  have proj := ramified_log_projection_of_reduction _ _ _ _ _ _ _ _ _ _ _ _ hp packet lin read
  have dim := packet.andE₂.andE₂.andE₂.andE₂.andE₂
  have rows := ramified_log_rows_add_quadratic p (d+d) D R S d a h H (coeffScale (pw p (d+d)) D two A)
    hp packet.andE₂.andE₁ (le_trans Common.one_le_two dim.andE₁) dim.andE₂.andE₁ second
  exact ramified_log_data_of_quadratic p d D I R S U V a h A _ hp wide packet h₃ odd hh proj rows

#print axioms subst_ramifiedHighProjection
#print axioms ramified_log_projection_of_reduction
#print axioms ramified_log_data_of_reduction

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
