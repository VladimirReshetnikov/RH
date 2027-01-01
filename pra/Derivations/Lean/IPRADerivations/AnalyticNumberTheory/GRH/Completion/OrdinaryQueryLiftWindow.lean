import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryLiftCoverage
import IPRADerivations.Foundations.GeneratedModels.BoxMaximum

/-! # One prefix for all the computed lift queries

For a prefix of length b the retained last row codes are below b.
Bound the point code over the rectangle of all raw row codes and
all group indices. This only uses b and the original input. -/

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 84000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis.RationalDoubleCoset (pointCode subst_pointCode twoPrimeExtension
  subst_twoPrimeExtension codeRows codeIndex)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory mem_and_iff boxBound le_boxBound
  subst_boxBound)
open LeanProofs.IPRA.Foundations.GeneratedModels.FirstCover (entry_spec radix_at
  representative_at)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryMovingTrace (moving_active moving_point_at_tag)
open PrimeRemainderAdmissibleRanks (nearRank auxiliaryRank)

namespace PrincipalSlots

def liftSearchBody : PTm 3 :=
  let x : PTm 1 := var 0
  let s := fun t => inst1 t (var 2 : PTm 3)
  let X := inst1 cutoffCoordinate x
  let U := auxiliaryRank X
  let p := s (inst1 second x)
  let Y : PTm 3 := var 0
  let g : PTm 3 := inst2 (groupBody x) (var 1) (var 2)
  pointCode liftRows (fstT Y+(p+p))
    (twoPrimeExtension (s U) (s (nearRank X*(num 5*U))) (s (degree x)) (fstT Y) p (sndT Y) g (s (unitRow x)))

def liftSearch : PTm 2 :=
  succ (boxBound liftSearchBody (var 0) (inst1 (groupSize (var 0)) (var 1)) (var 1))

theorem lift_search_body (b j i : PTm 1) :
    inst3 liftSearchBody (lastRow b (var 0) j) i (var 0) = liftTarget b (var 0) j i := by
  change Syn.subst ![lastRow b (var 0) j,i,var 0] liftSearchBody = _
  simp only [liftSearchBody,subst_pointCode,subst_twoPrimeExtension,subst_inst1,subst_inst2,
    subst_fstT,subst_sndT,PTm.subst_add,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,inst1_var,groupBody_at,liftTarget,
    liftCutoff,liftArgs]

theorem lift_search_at (b : PTm 1) :
    inst2 liftSearch b (var 0) = succ (boxBound liftSearchBody b (groupSize (var 0)) (var 0)) := by
  change Syn.subst ![b,var 0] liftSearch = _
  simp only [liftSearch,PTm.subst_succ,subst_boxBound,subst_inst1,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,inst1_var]

end PrincipalSlots

open PrincipalSlots (groupSize liftSearch liftSearchBody liftTarget lift_search_body lift_search_at)

variable {M : PRAModel} {z : M.V} {b i j : PTm 1}

theorem last_row_lt (hr : lt j (rowCount b (var 0)) ∈ theory M z) :
    lt (lastRow b (var 0) j) b ∈ theory M z := by
  unfold rowCount classRadix at hr
  rw [radix_at] at hr
  dsimp only [lastRow]
  ipra_derive [h := (entry_spec hr).1]
  exact lt_congr (representative_at _ _ _ _ _ _).eqSymm (.eqRefl _) h

theorem lift_target_lt (hr : lt j (rowCount b (var 0)) ∈ theory M z)
    (hi : lt i (groupSize (var 0)) ∈ theory M z) :
    lt (liftTarget b (var 0) j i) (inst2 liftSearch b (var 0)) ∈ theory M z := by
  rw [lift_search_at,← lift_search_body]
  ipra_derive [row := last_row_lt hr,hi]
  exact Order.lt_succ_of_le (le_boxBound liftSearchBody (var 0) row hi)

theorem dominatesAt.lift_window (hx : dominatesAt M z (var 0)) :
    ∃ b, le one b ∈ theory M z ∧ LiftCovered M z b (var 0) := by
  have labels := hx.rank_family.labels codeRows codeIndex
  obtain ⟨b,hb,win⟩ := labels.window liftSearch
  refine ⟨b,hb,?_⟩
  intro j hj i g
  obtain ⟨ht,rank⟩ := mem_and_iff.mp hx.lift_tag
  have v := hx.lift_point hj (hx.group_point g) (unit_point M z (var 0))
  exact labels.lookup_window win ht (moving_active (moving_point_at_tag rank v)) (lift_target_lt hj g)

#print axioms PrincipalSlots.lift_search_body
#print axioms PrincipalSlots.lift_search_at
#print axioms last_row_lt
#print axioms lift_target_lt
#print axioms dominatesAt.lift_window

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
