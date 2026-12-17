import IPRADerivations.Analysis.LinearAlgebra.Fillings.TerminalFillingProductAction
import IPRADerivations.Core.LogicTactics

/-! Filter the general filling action by the same retained word list
as the identity action. Rejected columns make the left product zero. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianRationalMatrixFiniteSums (scalarFields)
open GaussianScalarDeterminant (scalarDet)
open TerminalRowMultiplicity (digitRows)
open TerminalFillingMinorAction (minorTable)
open GaussianRationalHorner (qmul qzero)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_left)
open GaussianRationalTupleExpansion (choiceBody choiceData choiceProduct choice_body_at)
open TerminalFillingProductAction (dimension height fillingValid filling_action_mul fillingRadix subst_fillingRadix
  actionSummand leftFillingTerm rightFillingTerm separated_read retainedFillingCount
  retainedFillingWord compactActionData)
open GaussianRationalBlockSums (selectedBody selected_body_at maskBody mask_zero mask_kept filtered_sum)
open private wordMask retainedTerm word_mask_at retained_at left_at retained_bit_one from
  IPRADerivations.Analysis.LinearAlgebra.Fillings.TerminalFillingProductAction

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem rejected_action (F d m u : PTm n)
    (h : Γ ⊢[PRAAx] inst2 wordMask u (GaussianRationalTupleExpansion.tupleData m d F) ≐ zero) :
    Γ ⊢[PRAAx] inst2 actionSummand u (GaussianRationalTupleExpansion.tupleData m d F) ≐ qzero := by
  let x := choiceData m u F
  let c := Search.mu (choiceBody retainedTerm) d x
  have off := Foundations.BoundedReflection.all_fail (choiceBody retainedTerm)
    ((word_mask_at F d m u).eqSymm.eqTrans h)
  have bit := (choice_body_at (Γ := Γ) retainedTerm m u F c).eqSymm.eqTrans off.andE₂
  rw [retained_at] at bit
  have read := choice_body_at (Γ := Γ) leftFillingTerm m u F c
  rw [left_at] at read
  have z := GaussianRationalProductAlgebra.product_zero_at (choiceBody leftFillingTerm) d c x
    off.andE₁ (read.eqTrans (RationalArithmetic.select_zero _ _ _ bit))
  exact (separated_read _ _ _ _).eqTrans
    ((qmul_congr z (.eqRefl _)).eqTrans (qmul_zero_left _))

def compactBody : PTm 2 := selectedBody wordMask actionSummand

def compactSum (F d : PTm n) :=
  GaussianRationalFiniteSum.sum compactBody (retainedFillingCount F d) (compactActionData F d)
ipra_subst compactSum [GaussianRationalFiniteSum.subst_sum]

theorem compact_read (F d i : PTm n) :
    let m := fillingRadix F d
    let w := retainedFillingWord F d i
    Γ ⊢[PRAAx] inst2 compactBody i (compactActionData F d) ≐
      qmul (choiceProduct leftFillingTerm m d w F) (choiceProduct rightFillingTerm m d w F) := by
  intro m w
  let p := GaussianRationalTupleExpansion.tupleData m d F
  exact (selected_body_at wordMask actionSummand (pw m d) p p i).eqTrans (separated_read F d m w)

theorem compact_action (F d : PTm n) (valid : Γ ⊢[PRAAx] fillingValid F d) :
    Γ ⊢[PRAAx] TerminalFillingProductAction.fillingProduct F d ≐ compactSum F d := by
  let m := fillingRadix F d
  let p := GaussianRationalTupleExpansion.tupleData m d F
  refine (filling_action_mul F d valid).eqTrans (Prf.eqTrans ?_
    (filtered_sum wordMask actionSummand (pw m d) p p).eqSymm)
  unfold p m
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [_hu] using [GaussianRationalTupleExpansion.subst_tupleData,subst_pairT,subst_fillingRadix]
  rw [← GaussianRationalBlockSums.mask_entry]
  ipra_scope u sh Δ shifting [F,d]
  let x := GaussianRationalTupleExpansion.tupleData (fillingRadix F' d') d' F'
  ipra_rcases eq_or_ne (inst2 wordMask u x) zero as no | yes
  · exact (rejected_action _ _ _ _ no).eqTrans (mask_zero wordMask actionSummand x x u no).eqSymm
  · exact (mask_kept wordMask actionSummand x x u yes).eqSymm

theorem compact_left_minor_at (F d i k : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (retainedFillingCount F d)) (hk : Γ ⊢[PRAAx] lt k d) :
    let m := fillingRadix F d
    let w := retainedFillingWord F d i
    let c := entry F k
    let u := Foundations.RuntimePermutationWords.digit m w k
    Γ ⊢[PRAAx] inst2 (choiceBody leftFillingTerm) k (choiceData m w F) ≐
      scalarDet (minorTable (scalarFields (fstT c) 0) (scalarFields (fstT c) 2)
        (digitRows (dimension c) (height c) u) (dimension c) (height c)) (height c) := by
  intro m w
  have read := choice_body_at (Γ := Γ) leftFillingTerm m w F k
  rw [left_at] at read
  exact read.eqTrans (RationalArithmetic.select_one _ _ _ (retained_bit_one F d i k hi hk))

#print axioms compact_left_minor_at
#print axioms rejected_action
#print axioms compact_read
#print axioms compact_action

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
