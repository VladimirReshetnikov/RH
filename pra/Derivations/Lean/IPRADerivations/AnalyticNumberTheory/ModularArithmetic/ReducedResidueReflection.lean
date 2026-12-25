import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.ReducedResidueRank
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.UnitReflection

/-! Reading the increasing list of reduced residues backwards sends a to P − a. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ReducedResidues

open_ipra
open Totient (phi)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)} {P i : PTm n}

theorem label_reflection (hP : Γ ⊢[PRAAx] le two P) (hi : Γ ⊢[PRAAx] lt i (phi P)) :
    Γ ⊢[PRAAx] label P (monus (phi P) (succ i)) ≐ monus P (label P i) := by
  have pos := le_trans Common.one_le_two hP
  have ha := below P i hi
  have ua := Gcd.coprime_symm (unit_label P i pos hi)
  have hb := UnitReflection.reflected hP ha ua
  have eqn := (rank_reflection hP ha ua).eqTrans
    (congrAdd (.eqRefl _) (congrSucc (rank_label P i pos hi)))
  have rank := (congrMonus eqn (.eqRefl (succ i))).eqTrans (add_monus _ _)
  exact (entry_congr (.eqRefl (labels P)) rank).eqTrans
    (unit_rank P _ pos hb.andE₁ (Gcd.coprime_symm hb.andE₂)).andE₂

#print axioms label_reflection

end LeanProofs.IPRA.AnalyticNumberTheory.ReducedResidues
