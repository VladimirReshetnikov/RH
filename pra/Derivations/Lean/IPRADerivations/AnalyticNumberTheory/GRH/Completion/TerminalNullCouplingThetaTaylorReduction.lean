import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaTaylorCurve
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaKernelScalar
import IPRADerivations.Algebra.DividedPowers.CurveSecondOrder
import IPRADerivations.Algebra.DividedPowers.CurveThetaWeightsMap

/-! # Compare the raw curve derivatives in the divided-power ring

The signed table is represented entrywise by multiples of the
coefficient unit. Its equality in the table ring gives literal
equality of each stored theta derivative in the monic packet. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra
open Primes (prime)
open Fermat (subst_prime)
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Algebra.DividedPowers
open TableRing

variable {n : ℕ} {Γ : List (Fm PTm n)}

def signedTableBody : PTm 2 :=
  let t := fstT (var 1)
  let u := sndT (var 1)
  let p := fstT (fstT t)
  let k := sndT (fstT t)
  let F := sndT t
  actionScalar (pw p k) F (fstT (fstT u)) (sndT (fstT u))
    (signedResidue p k (entry (sndT u) (var 0)))

def signedTable (p k F R S d A : PTm n) :=
  sequence signedTableBody (succ d) (pairT (pairT (pairT p k) F) (pairT (pairT R S) A))
ipra_subst signedTable [subst_sequence]

theorem signed_table_at (p k F R S d A i : PTm n) (hi : Γ ⊢[PRAAx] le i d) :
    Γ ⊢[PRAAx] entry (signedTable p k F R S d A) i ≐
      actionScalar (pw p k) F R S (signedResidue p k (entry A i)) := by
  refine (sequence_decode signedTableBody (Common.lt_succ_of_le hi)).eqTrans ?_
  ipra_eval [signedTableBody,subst_actionScalar,pw,subst_signedResidue,subst_entry]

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
  refine norm.eqSymm.eqTrans ((monic_unit_action Q F' R' S' _ hq hF hR).eqSymm.eqTrans ?_)
  refine (mul_pair_congr Q F' R' S' (.eqRefl _) (sequence_decode readT live).eqSymm).eqTrans ?_
  refine row.eqTrans ?_
  exact (mul_pair_congr Q F' R' S' (.eqRefl _) (signed_table_at _ _ _ _ _ _ _ _ hi)).eqTrans
    (scalar_unit_fixed _ _ _ _ _ hq hF hR)

#print axioms signed_table_at
#print axioms raw_taylor_of_reduction

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
