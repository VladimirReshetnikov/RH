import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaRamifiedDigits
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaMonicProjection
import IPRADerivations.Algebra.FiniteSeries.InverseScalarAction
import IPRADerivations.Algebra.FiniteSeries.RamifiedOuterInitial

/-! # Reading the two exceptional coefficients of the ramified primitive

The projected χ coefficient gives the first term. The exceptional
inverse-velocity quotient contributes a minus sign in the second.
Its scalar cofactor halves the first coefficient. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open Primes (prime)
open Coefficients
open HeckeColengthResidueSums (scalarVector subst_scalarVector)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LogWeight

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem ramified_outer_leading (p h D I R S U V ρ χ ω B Ω A : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (h₃ : Γ ⊢[PRAAx] le (succ two) p)
    (hh : Γ ⊢[PRAAx] le one h)
    (packet : Γ ⊢[PRAAx] parameterPacket (pw p h) p D I R S U V)
    (initial : Γ ⊢[PRAAx] ω ≐ coeffUnit (pw p h) D R S)
    (hit : Γ ⊢[PRAAx] coeffMul (pw p h) D R S U B ≐ coeffScale (pw p h) D one Ω)
    (quot : Γ ⊢[PRAAx] scalarVector p I one Ω ≐ scalarVector p I (pred p) (unit (monicPacket p I zero zero)))
    (read : Γ ⊢[PRAAx] scalarVector p I one χ ≐ scalarVector p I two (scalarVector p I two A)) :
    let γ := scalarVector p I two A
    let project := scalarVector p I one
    let C := ramifiedOuter p h D R S ρ U V one
    Γ ⊢[PRAAx] project (C zero χ ω) ≐ scalarVector p I two γ ⋏
      project (C one χ B) ≐ scalarVector p I (pred p) γ := by
  let q := pw p h
  let γ := scalarVector p I two A
  unfold parameterPacket at packet
  ipra_rcases packet as ⟨pos,hq,div,hi,hI,dim,hR,low,_,inv⟩
  have hD := le_trans Common.one_le_two dim
  have small := le_trans Common.one_le_two pos
  have big := le_trans Common.one_le_two hq
  have norm := fun X => monic_unit_action q D R S X hq hD hR
  refine .andI ?_ ?_
  · have first := ramified_outer_one_zero p h D R S ρ U V χ ω hp hh hD hR inv norm initial
    refine (scalar_right_congr p I one first).eqTrans ?_
    refine (project_scale _ _ _ _ _ _ small big div hI).eqTrans ?_
    refine (scale_mul _ _ _ _ _ small).eqTrans (Prf.eqTrans ?_ read)
    ipra_rw [Common.mul_one_right,coeff_scale_rem _ _ _ _ small,ramified_inverse_next p h hp hh]
      using [subst_coeffScale]
  · have snd := ramified_outer_one_one p h D R S ρ U V χ B Ω hp h₃ hh hD hR inv norm hit
    have prod := project_monic_mul p q D I R S zero χ Ω pos hq div hi hI hR low
    have fixed : Γ ⊢[PRAAx] coeffMul p I zero zero (coeffUnit p I zero zero) γ ≐ γ := by
      refine (monic_unit_action _ _ _ _ _ pos hi (pw_one_le small I)).eqTrans ?_
      refine (scale_mul _ _ _ _ _ small).eqTrans ?_
      ipra_rw [one_mul] using [subst_scalarVector]
    refine (scalar_right_congr p I one snd).eqTrans ?_
    refine (project_scale _ _ _ _ _ _ small big div hI).eqTrans ?_
    refine (scalar_right_congr _ _ _ (prod.eqTrans (mul_pair_congr _ _ _ _ read quot))).eqTrans ?_
    exact coeff_inverse_unit_product _ _ _ _ _ _ _ _ small hi
      (ramified_inverse_double_mod p h hp h₃ hh) fixed

#print axioms ramified_outer_leading

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
