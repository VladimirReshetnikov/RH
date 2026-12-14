import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingChoices
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullChoicesDecode
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCutoffList

/-! Unpack a word as a table of choices with one row per block. Each digit is read at the preceding block count plus its row offset. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)

def addressDigitBody : PTm 2 :=
  let w := fstT (var 1)
  digit (fstT w) (sndT w) (sndT (var 1) + var 0)

def addressRowBody : PTm 2 :=
  let x := fstT (var 1)
  let p := fstT x
  let J := sndT x
  sequence addressDigitBody (pw p (entry J (var 0)))
    (pairT (sndT (var 1)) (repeatedCount p J (var 0)))

def addressDigits (p J L W t : PTm n) :=
  sequence addressRowBody L (pairT (pairT p J) (pairT W t))
ipra_subst addressDigits

theorem address_digits_row (p J L W t i : PTm n) (hi : Γ ⊢[PRAAx] lt i L) :
    Γ ⊢[PRAAx] entry (addressDigits p J L W t) i ≐
      sequence addressDigitBody (pw p (entry J i)) (pairT (pairT W t) (repeatedCount p J i)) := by
  refine (sequence_decode addressRowBody hi).eqTrans ?_
  ipra_eval [addressRowBody,subst_sequence,subst_entry,subst_repeatedCount]

theorem address_digits_at (p J L W t i v : PTm n)
    (hi : Γ ⊢[PRAAx] lt i L) (hv : Γ ⊢[PRAAx] lt v (pw p (entry J i))) :
    Γ ⊢[PRAAx] occurrence (addressDigits p J L W t) i v ≐
      digit W t (repeatedCount p J i + v) := by
  refine (entry_congr (address_digits_row _ _ _ _ _ _ hi) (.eqRefl _)).eqTrans
    ((sequence_decode addressDigitBody hv).eqTrans ?_)
  ipra_eval [addressDigitBody,subst_digit]

theorem occurrence_position_lt (p J L i v : PTm n)
    (hi : Γ ⊢[PRAAx] lt i L) (hv : Γ ⊢[PRAAx] lt v (pw p (entry J i))) :
    Γ ⊢[PRAAx] lt (repeatedCount p J i + v) (repeatedCount p J L) := by
  have hi' := le_of_eq_add (SumTactics.sum_split_of_le repeatedBody (x := pairT p J) hi)
  have step := (sum_succ repeatedBody i (pairT p J) (Γ := Γ)).eqTrans
    (congrAdd (.eqRefl _) (repeated_body_at p J i))
  exact le_trans (le_congr (add_succ _ _) step.eqSymm
    (add_le_add_left (repeatedCount p J i) hv)) hi'

theorem address_digits_bound (p J L W t i v : PTm n)
    (ht : Γ ⊢[PRAAx] lt t (pw W (repeatedCount p J L)))
    (hi : Γ ⊢[PRAAx] lt i L) (hv : Γ ⊢[PRAAx] lt v (pw p (entry J i))) :
    Γ ⊢[PRAAx] lt (occurrence (addressDigits p J L W t) i v) W :=
  lt_congr (address_digits_at _ _ _ _ _ _ _ hi hv).eqSymm (.eqRefl _)
    (pick_digit_bound _ _ _ _ ht (occurrence_position_lt _ _ _ _ _ hi hv))

#print axioms address_digits_row
#print axioms address_digits_at
#print axioms occurrence_position_lt
#print axioms address_digits_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
