import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorMomentNetwork

/-! Insert natural coefficients at distinct multiples of the common
stride. Every input coordinate reads back its original residue. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorMoment

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueSums (weightedVector weighted_vector_at weighted_coordinate_single
  coordinateBody coordinate_body_at)
open HeckeColengthResidueUnitSearch (coordinateVector coordinate_vector_at subst_coordinateVector)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def source (F d X : PTm n) := pairT F (pairT d X)
ipra_subst source

def scaleBody : PTm 2 := entry (sndT (sndT (var 1))) (var 0)

def unitBody : PTm 2 := coordinateVector (fstT (var 1)) (fstT (sndT (var 1)) * var 0)

def input (q F d X N : PTm n) := weightedVector scaleBody unitBody q F N (source F d X)
ipra_subst input [HeckeColengthResidueSums.subst_weightedVector]

theorem scale_at (F d X i : PTm n) :
    Γ ⊢[PRAAx] inst2 scaleBody i (source F d X) ≐ entry X i := by
  ipra_eval [scaleBody,source,subst_entry]

theorem unit_at (F d X i : PTm n) :
    Γ ⊢[PRAAx] inst2 unitBody i (source F d X) ≐ coordinateVector F (d * i) := by
  ipra_eval [unitBody,source,subst_coordinateVector]

theorem unit_entry (F d X i j : PTm n) (hi : Γ ⊢[PRAAx] lt (d*i) F) :
    Γ ⊢[PRAAx] entry (inst2 unitBody j (source F d X)) (d*i) ≐ eqb (d*i) (d*j) :=
  (entry_congr (unit_at _ _ _ _) (.eqRefl _)).eqTrans (coordinate_vector_at _ _ _ hi)

theorem input_at (q F d X N i : PTm n) (hd : Γ ⊢[PRAAx] le one d)
    (hi : Γ ⊢[PRAAx] lt i N) (hF : Γ ⊢[PRAAx] lt (d*i) F) :
    Γ ⊢[PRAAx] entry (input q F d X N) (d*i) ≐ rem (entry X i) q := by
  refine (weighted_vector_at _ _ _ _ _ _ _ hF).eqTrans
    ((weighted_coordinate_single _ _ _ _ _ _ i hi ?_).eqTrans ?_)
  · ipra_enter [_hj,ne] with [hd,hF] using [subst_source]
    refine (unit_entry _ _ _ _ _ hF).eqTrans (eqb_of_ne (.impI (ne.wk.impE ?_)))
    exact Common.mul_cancel_eq (Common.pos_of_one_le hd.wk) Prf.hyp0.eqSymm
  · have e := (unit_entry F d X i i hF).eqTrans (eqb_of_eq (.eqRefl _))
    exact congrAp2 remF ((congrMul (scale_at _ _ _ _) e).eqTrans (Common.mul_one_right _)) (.eqRefl _)

#print axioms scale_at
#print axioms unit_at
#print axioms unit_entry
#print axioms input_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorMoment
