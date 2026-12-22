import IPRADerivations.Core.EvalTactics
import IPRADerivations.Core.InductTactics
import IPRADerivations.Foundations.BoundedReflection
import IPRADerivations.Foundations.SequenceComposition
import IPRADerivations.Foundations.SingleIndexSums

/-! # Membership and occurrence counts in a coded sequence

`selected xs a` takes the sign of the sum of the equality tests for `a`.
When the entries are distinct, any hit forces the sum to be one.
If the sum differs from one, every test vanishes. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.SequenceMembership

open_ipra
open BoundedReflection (exB allB)
open MasterCertificate (entry subst_entry)
open SequenceComposition (length subst_length)
open SingleIndexSums (sum_supported_at)
open LeanProofs.IPRA.Signum (sg sg_zero sg_succ)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def visit : PTm 2 :=
  eqb (entry (fstT (var 1)) (var 0)) (sndT (var 1))

theorem visit_at (xs a i : PTm n) :
    Γ ⊢[PRAAx] inst2 visit i (pairT xs a) ≐ eqb (entry xs i) a := by
  ipra_eval [visit, subst_entry]

def selected (xs a : PTm n) :=
  sg (ap2 (sumF visit) (length xs) (pairT xs a))

ipra_subst selected [sg, subst_length, subst_ap2]

/-- Bounded existential test for a matching entry. -/
def hitBit (xs a : PTm n) := exB visit (length xs) (pairT xs a)

ipra_subst hitBit [exB, allB, subst_length, subst_ap1, subst_ap2]

/-- Equal entries at valid positions have equal indices. -/
def distinct (xs : PTm n) : Fm PTm n :=
  let t := Syn.shift (Syn.shift xs)
  .all (.all (lt (var 1) (length t) ⟶ lt (var 0) (length t) ⟶
    (entry t (var 1) ≐ entry t (var 0)) ⟶ (var 1 ≐ var 0)))

ipra_subst distinct [Syn.subst_shift, Syn.shift_subst, subst_entry, subst_length]

theorem distinct_at {xs i j : PTm n}
    (inj : Γ ⊢[PRAAx] distinct xs) (hi : Γ ⊢[PRAAx] lt i (length xs))
    (hj : Γ ⊢[PRAAx] lt j (length xs)) (e : Γ ⊢[PRAAx] entry xs i ≐ entry xs j) :
    Γ ⊢[PRAAx] i ≐ j := by
  ipra_elim inj at i using [distinct, subst_entry, subst_length, Syn.subst_up_shift]
    at j with [hi, hj, e] using [subst_entry, subst_length]

/-- Any matching entry sets the membership bit, even with repeats. -/
theorem selected_at (xs a i : PTm n) (hi : Γ ⊢[PRAAx] lt i (length xs))
    (hit : Γ ⊢[PRAAx] entry xs i ≐ a) : Γ ⊢[PRAAx] selected xs a ≐ one :=
  Common.sg_of_one_le (le_congr ((visit_at xs a i).eqTrans (eqb_of_eq hit)) (.eqRefl _)
    (sum_term_le visit hi))

theorem count_zero (xs a : PTm n)
    (miss : Γ ⊢[PRAAx] .all (lt (var 0) (length (Syn.shift xs)) ⟶
      neg (entry (Syn.shift xs) (var 0) ≐ Syn.shift a))) :
    Γ ⊢[PRAAx] ap2 (sumF visit) (length xs) (pairT xs a) ≐ zero := by
  refine sum_zero_of_bounded visit _ _ ?_
  ipra_enter [hi] using [subst_length]
  exact (visit_at _ _ _).eqTrans (eqb_of_ne (miss.allOpen.wk.impE hi))

/-- In a distinct sequence the occurrence sum is supported at any matching index. -/
theorem count_one (xs a i : PTm n) (inj : Γ ⊢[PRAAx] distinct xs)
    (hi : Γ ⊢[PRAAx] lt i (length xs)) (hit : Γ ⊢[PRAAx] entry xs i ≐ a) :
    Γ ⊢[PRAAx] ap2 (sumF visit) (length xs) (pairT xs a) ≐ one := by
  refine (sum_supported_at visit hi ?_).eqTrans ((visit_at xs a i).eqTrans (eqb_of_eq hit))
  ipra_enter [hj, ne] with [inj, hi, hit] using [subst_length, subst_entry, subst_distinct]
  refine (visit_at _ _ _).eqTrans (eqb_of_ne ?_)
  ipra_enter [equal] with [inj, hi, hj, hit, ne]
  exact ne.impE (distinct_at inj hi hj (hit.eqTrans equal.eqSymm))

/-- For distinct entries the number of matches is exactly the membership bit. -/
theorem exact_count (xs a : PTm n) (inj : Γ ⊢[PRAAx] distinct xs) :
    Γ ⊢[PRAAx] ap2 (sumF visit) (length xs) (pairT xs a) ≐ selected xs a := by
  let total := ap2 (sumF visit) (length xs) (pairT xs a)
  ipra_cases eq_or_ne total one as [single, other] with [inj]
  · exact single.eqTrans ((Common.congrSg single).eqTrans (sg_succ zero)).eqSymm
  · have empty := count_zero (Γ := neg (total ≐ one) :: Γ) xs a (by
      ipra_enter [hi, hit] with [inj, other] using [total, subst_length, subst_distinct, subst_entry]
      exact other.impE (count_one _ _ _ inj hi hit))
    exact empty.eqTrans ((Common.congrSg empty).eqTrans sg_zero).eqSymm

#print axioms exact_count

end LeanProofs.IPRA.Foundations.SequenceMembership

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainPlaceMembership

export LeanProofs.IPRA.Foundations.SequenceMembership
  (visit visit_at distinct subst_distinct hitBit subst_hitBit selected_at exact_count)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainPlaceMembership
