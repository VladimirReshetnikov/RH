import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaDegreeQuotient

/-! # Recover the cleared table from its degree quotients

Only the coordinates at valid words are packed into the result.
Off the mask both entries vanish by support. -/

set_option autoImplicit false
set_option maxHeartbeats 1880000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra
open Primes (prime)
open Fermat (subst_prime)
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded sequence_eq_of_entries)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem redilation_at (q p F d L A i : PTm n)
    (hp : Γ ⊢[PRAAx] le one p)
    (supp : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) q F (wordLength d L) A)
    (norm : Γ ⊢[PRAAx] jetScale q F (wordLength d L) one A ≐ A)
    (div : Γ ⊢[PRAAx] degreeDivisible p F d L A)
    (hi : Γ ⊢[PRAAx] lt i (wordLength d L)) :
    let W := quotientWords p F d L A
    Γ ⊢[PRAAx] entry (wordDilation q F d L p (wordTable d L q F W)) i ≐ entry A i := by
  intro W
  refine (word_dilation_at _ _ _ _ _ _ _ hi).eqTrans ?_
  ipra_cases (eq_or_ne (inst2 wordMask i (pairT d L)) zero) as [w,miss] with [hp,supp,norm,div,hi]
  · have read := (word_table_hit d L q F W i hi w).eqTrans (quotient_words_at p F d L A i hi w)
    refine (scalar_right_congr _ _ _ read).eqTrans ?_
    have fixed := (jet_scale_at _ _ _ _ _ _ hi).eqSymm.eqTrans (entry_congr norm (.eqRefl i))
    exact exact_quotient _ _ _ _ (pw_one_le hp _) fixed (degree_divisible_at div hi)
  · have off := jet_support_at _ _ _ _ _ _ _ (word_table_support d L q F W) hi miss
    exact (scalar_right_congr _ _ _ off).eqTrans
      ((scalar_zero_vec _ _ _).eqTrans (jet_support_at _ _ _ _ _ _ _ supp hi miss).eqSymm)

theorem redilation (f : PTm 2) (q p F d L x : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (supp : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) q F (wordLength d L) (sequence f (wordLength d L) x))
    (norm : Γ ⊢[PRAAx] jetScale q F (wordLength d L) one (sequence f (wordLength d L) x) ≐
      sequence f (wordLength d L) x)
    (div : Γ ⊢[PRAAx] degreeDivisible p F d L (sequence f (wordLength d L) x)) :
    let A := sequence f (wordLength d L) x
    Γ ⊢[PRAAx] wordDilation q F d L p (wordTable d L q F (quotientWords p F d L A)) ≐ A := by
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hi] with [hp,supp,norm,div] using [subst_wordDilation,subst_wordTable,
    subst_quotientWords,subst_wordLength,subst_sequence,subst_jetSupport,subst_jetScale,subst_degreeDivisible]
  exact redilation_at _ _ _ _ _ _ _ hp supp norm div hi

#print axioms redilation_at
#print axioms redilation

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
