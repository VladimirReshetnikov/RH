import IPRADerivations.Algebra.DividedPowers.CurveThetaWeightsMap
import IPRADerivations.Algebra.DividedPowers.SignedTaylorRows
import IPRADerivations.Algebra.DividedPowers.TableQuotient
import IPRADerivations.Algebra.FiniteSeries.ScalarUnits
import IPRADerivations.Algebra.FiniteSeries.UnitReduction

/-! # Recover signed raw derivatives from equality of reduced tables

Both the stored curve derivatives and scalar multiples of the unit
are fixed by reduction, so the equality holds in every raw row. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.Cleared

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open Coefficients TableRing
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)

variable [Coefficients] [UnitReduction] {n : ℕ} {Γ : List (Fm PTm n)}

theorem raw_taylor_of_reduction (p k F R S d a A : PTm n)
    (hq : Γ ⊢[PRAAx] le two (pw p k)) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F)) :
    let q := pw p k
    let H := curveHistory q F R S a (coeffZero q F) d
    let c : TableContext Γ := ⟨q,F,R,S,succ d,hq,hF,hR⟩
    ofTable c (sequence readT (succ d) H) = ofTable c (signedTable p k F R S d A) →
    (Γ ⊢[PRAAx] rawTaylorRows p k F R S H A d) := by
  intro q H c eq
  have e := (of_table_eq c).mp eq
  dsimp only [reduceTable,c,H,q] at e ⊢
  unfold rawTaylorRows
  ipra_enter [hi] with [hq,hF,hR,e] using [pw,subst_jetAct,subst_coeffUnit,subst_sequence,
    subst_curveHistory,subst_coeffZero,subst_signedTable]
  ipra_scope i sh Δ shifting [p,k,F,R,S,d,a]
  let Q := pw p' k'
  have live := Common.lt_succ_of_le hi
  have row := (jet_act_at _ _ _ _ _ _ _ _ live).eqSymm.eqTrans
    ((entry_congr e (.eqRefl _)).eqTrans (jet_act_at _ _ _ _ _ _ _ _ live))
  have norm := curve_t_normal hq hF hR (curve_history_equations Q F' R' S' a' (coeffZero Q F') d') hi
  refine norm.eqSymm.eqTrans ((UnitReduction.unit_action Q F' R' S' _ hq hF hR).eqSymm.eqTrans ?_)
  refine (mul_pair_congr Q F' R' S' (.eqRefl _) (sequence_decode readT live).eqSymm).eqTrans ?_
  refine row.eqTrans ?_
  exact (mul_pair_congr Q F' R' S' (.eqRefl _) (signed_table_at _ _ _ _ _ _ _ _ hi)).eqTrans
    (scalar_unit_fixed _ _ _ _ _ hq hF hR)

#print axioms raw_taylor_of_reduction

end LeanProofs.IPRA.Algebra.DividedPowers.Cleared
