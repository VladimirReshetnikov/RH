import IPRADerivations.Algebra.FiniteSeries.Indeterminate
import IPRADerivations.Algebra.FiniteSeries.MonomialOrder
import IPRADerivations.Algebra.FiniteSeries.ZeroSeries
import IPRADerivations.Foundations.SequenceEntries

/-! # Assembling a linear term and a tail of order two

Assume A has zero constant and unit tangent. If A agrees with B
from degree two onwards, then the normalized sum of A with zero
is z+B whenever B vanishes to order two. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_eq_of_entries)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem jet_linear_tail (q F R S N A B : PTm n)
    (low : Γ ⊢[PRAAx] jetVanish q F N A one)
    (lin : Γ ⊢[PRAAx] entry A one ≐ coeffUnit q F R S)
    (start : Γ ⊢[PRAAx] jetVanish q F N B two)
    (tail : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ le two (var 0) ⟶
      entry (Syn.shift A) (var 0) ≐ entry (Syn.shift B) (var 0))) :
    Γ ⊢[PRAAx] jetAdd q F N (jetZero q F N) A ≐ jetAdd q F N (indeterminateJet q F R S N) B := by
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hi] with [low,lin,start] using [subst_jetAdd,subst_jetZero,subst_indeterminateJet,
    subst_jetVanish,subst_entry,subst_coeffUnit]
  ipra_scope i sh Δ shifting [q,F,R,S,N,A,B]
  have read := tail.allOpen.wk.impE hi
  simp only [Syn.shift] at read
  refine (jet_add_at _ _ _ _ _ _ hi).eqTrans (Prf.eqTrans ?_ (jet_add_at _ _ _ _ _ _ hi).eqSymm)
  refine (sum_congr _ _ (jet_zero_at _ _ _ _ hi) (.eqRefl _)).eqTrans ?_
  ipra_cases (lt_or_le i two) as [early,high] with [low,lin,start,hi,read]
  · have off := jet_vanish_at _ _ _ _ _ _ start hi early
    refine (add_comm_vec _ _ _ _).eqTrans (sum_congr _ _ ?_ off.eqSymm)
    ipra_cases (lt_or_eq_of_le (Common.le_of_lt_succ early)) as [zero',one'] with [low,lin,hi]
    · exact (jet_vanish_at _ _ _ _ _ _ low hi zero').eqTrans
        (jet_vanish_at _ _ _ _ _ _ (jet_monomial_vanish _ _ _ _ _) hi zero').eqSymm
    · exact (entry_congr (.eqRefl A') one').eqTrans
        (lin.eqTrans (jet_monomial_hit _ _ _ _ _ _ hi one'.eqSymm).eqSymm)
  · exact sum_congr _ _ (jet_monomial_miss _ _ _ _ _ _ hi (Common.ne_of_lt high)).eqSymm (read.impE high)

#print axioms jet_linear_tail

end LeanProofs.IPRA.Algebra.FiniteSeries
