import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaKernelJet
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaKernelPower

/-! The quotient map annihilates every parameter multiple. This is the converse of the explicit lift. -/

set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded)
open HeckeColengthResidueSums (scalarVector subst_scalarVector)
open HeckeColengthResidueAdd (sumVector subst_sumVector)
open MonicProjection (lowZero subst_lowZero)
open TerminalRowMultiplicity (digitRows)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem project_multiple (p Q D I R S U H : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hQ : Γ ⊢[PRAAx] le two Q) (hd : Γ ⊢[PRAAx] dvd p Q)
    (hi : Γ ⊢[PRAAx] le one I) (hD : Γ ⊢[PRAAx] le I D) (big : Γ ⊢[PRAAx] le two D)
    (hR : Γ ⊢[PRAAx] lt R (pw Q D)) (low : Γ ⊢[PRAAx] lowZero p Q I R)
    (root : Γ ⊢[PRAAx] generatorPower Q D R S D ≐ scalarVector Q D p U) :
    Γ ⊢[PRAAx] scalarVector p I one (monicMul Q D R S (generatorPower Q D R S I) H) ≐
      digitRows p I zero := by
  have z := project_generator_power _ _ _ _ _ _ _ hp hQ hd hD big hR root
  refine (project_monic_mul _ _ _ _ _ _ zero _ _ hp hQ hd hi hD hR low).eqTrans ?_
  exact (mul_pair_congr _ _ _ _ z (.eqRefl _)).eqTrans (empty_left_product _ _ _ _ _)

theorem project_difference (p Q D I R S U A B E : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hQ : Γ ⊢[PRAAx] le two Q) (hd : Γ ⊢[PRAAx] dvd p Q)
    (hi : Γ ⊢[PRAAx] le one I) (hD : Γ ⊢[PRAAx] le I D) (big : Γ ⊢[PRAAx] le two D)
    (hR : Γ ⊢[PRAAx] lt R (pw Q D)) (low : Γ ⊢[PRAAx] lowZero p Q I R)
    (root : Γ ⊢[PRAAx] generatorPower Q D R S D ≐ scalarVector Q D p U)
    (eq : Γ ⊢[PRAAx] A ≐ sumVector Q D B (monicMul Q D R S (generatorPower Q D R S I) E)) :
    Γ ⊢[PRAAx] scalarVector p I one A ≐ scalarVector p I one B := by
  have pos := le_trans Common.one_le_two hp
  refine (scalar_right_congr _ _ _ eq).eqTrans ?_
  refine (project_sum _ _ _ _ _ _ pos (le_trans Common.one_le_two hQ) hd hD).eqTrans ?_
  refine (sum_congr _ _ (.eqRefl _) (project_multiple _ _ _ _ _ _ _ _ hp hQ hd hi hD big hR low root)).eqTrans ?_
  exact (add_comm_vec _ _ _ _).eqTrans (zero_scalar _ _ _ _ pos)

theorem project_kernel_jet (p Q D I R S U N A B E : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hQ : Γ ⊢[PRAAx] le two Q) (hd : Γ ⊢[PRAAx] dvd p Q)
    (hi : Γ ⊢[PRAAx] le one I) (hD : Γ ⊢[PRAAx] le I D) (big : Γ ⊢[PRAAx] le two D)
    (hR : Γ ⊢[PRAAx] lt R (pw Q D)) (low : Γ ⊢[PRAAx] lowZero p Q I R)
    (root : Γ ⊢[PRAAx] generatorPower Q D R S D ≐ scalarVector Q D p U)
    (eq : Γ ⊢[PRAAx] A ≐ jetAdd Q D N B (jetAct Q D R S N (generatorPower Q D R S I) E)) :
    Γ ⊢[PRAAx] projectJet p I N A ≐ projectJet p I N B := by
  apply sequence_congr_bounded (jetMapBody projectBody) (jetMapBody projectBody)
  ipra_enter [hj] with [hp,hQ,hd,hi,hD,big,hR,low,root,eq] using
    [subst_lowZero,subst_generatorPower,subst_scalarVector,subst_jetAdd,subst_jetAct,dvd]
  ipra_scope j sh Δ shifting [p,I,N,A,B,E]
  refine (sequence_decode _ hj).eqSymm.eqTrans (Prf.eqTrans ?_ (sequence_decode _ hj))
  refine (project_jet_at p' I' N' A' j hj).eqTrans
    (Prf.eqTrans ?_ (project_jet_at p' I' N' B' j hj).eqSymm)
  refine project_difference _ _ _ _ _ _ _ _ _ (entry E' j) hp hQ hd hi hD big hR low root ?_
  exact (entry_congr eq (.eqRefl j)).eqTrans ((jet_add_at _ _ _ _ _ _ hj).eqTrans
    (sum_congr _ _ (.eqRefl _) (jet_act_at _ _ _ _ _ _ _ _ hj)))

#print axioms project_multiple
#print axioms project_difference
#print axioms project_kernel_jet

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
