import IPRADerivations.Algebra.FiniteSeries.RightProduct
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaFrequencyPower
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaKernelScalar

/-! The coefficient of a coupling atom acts once, after the power of its
unweighted occurrence list. The coefficient vector need not be reduced. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Analysis
open MinorSubst (volume)
open Primes (prime)
open HeckeColengthResidueAlgebra (product_congr)
open HeckeColengthResidueProductUnits (monic_residue_unit_square)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem degree_list_act (d U q F R S P V a : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] jetAct q F R S (wordLength d U) V
      (degreeList d U q F P (unit (monicPacket q F R S)) a) ≐ degreeList d U q F P V a := by
  have pos := le_trans Common.one_le_two hq
  refine (jet_const_mul _ _ _ _ _ _ _ pos).eqSymm.eqTrans ?_
  refine (jet_mul_comm _ _ _ _ _ _ _ pos hF).eqTrans ?_
  unfold degreeList evalOccurrences
  refine jet_sum_mul_right _ _ _ _ _ _ _ _ _ _ _ pos ?_
  ipra_enter [_hi] with [hq,hF,hR,pos] using [subst_wordLength,subst_jetConst,subst_occurrenceData,
    subst_listData,subst_unit,subst_monicPacket]
  ipra_scope i sh Δ shifting [q,F,R,S,V]
  refine (jet_mul_congr _ _ _ _ _ (occurrence_at _ _ _ _ _ _ _)
    (jet_monomial_const _ _ _ _).eqSymm).eqTrans ?_
  refine (jet_monomial_mul _ _ _ _ _ _ _ _ _ pos).eqTrans (Prf.eqTrans ?_ (occurrence_at _ _ _ _ _ _ _).eqSymm)
  refine jet_monomial_congr _ _ _ ?_ ?_
  · exact (add_zero _).eqTrans ((degree_address_at _ _ _ _ _ _ _ _).eqTrans
      (degree_address_at _ _ _ _ _ _ _ _).eqSymm)
  · have norm := (monic_unit_action q' F' R' S' (unit (monicPacket q' F' R' S')) hq hF hR).eqSymm.eqTrans
      (monic_residue_unit_square _ _ _ _ hq hF hR)
    refine Prf.eqTrans ?_ (list_vector_at _ _ _ _ _ _ _ _).eqSymm
    refine Prf.eqTrans ?_ (monic_unit_action q' F' R' S' V' hq hF hR)
    exact product_congr _ _ _ ((list_vector_at _ _ _ _ _ _ _ _).eqTrans norm) (.eqRefl _)

theorem coupling_atom_power (p d Q b m T B e j q F R S V : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (perm : Γ ⊢[PRAAx] siteMap T B Q)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    let U := volume Q b m
    let N := wordLength d U
    let G := degreeList d U q F (gammaWords d Q b m T (pw p e)) (unit (monicPacket q F R S)) (pw p e + one)
    Γ ⊢[PRAAx] wordTable d U q F (couplingAtom p d Q b m T e j q F V) ≐
      jetAct q F R S N V (jetPower q F R S N G (pw p j)) := by
  dsimp only
  refine (degree_list_atom _ _ _ _ _ _ _ _ _ _ _ _ hp perm (le_trans Common.one_le_two hq)).eqTrans ?_
  refine (degree_list_act _ _ _ _ _ S _ _ _ hq hF hR).eqSymm.eqTrans ?_
  exact jet_act_congr _ _ _ _ _ (.eqRefl _) (degree_list_power_unit p d (volume Q b m) q F R S
    (gammaWords d Q b m T (pw p e)) (pw p e + one) (pw p j) hq hF hR).eqSymm

#print axioms degree_list_act
#print axioms coupling_atom_power

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
