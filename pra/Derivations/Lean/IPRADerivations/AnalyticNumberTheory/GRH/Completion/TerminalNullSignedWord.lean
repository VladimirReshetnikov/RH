import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSignedLift
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSignedPadding

/-! When a padded numerator is nonzero, every site index is valid.
Thus an arbitrary signed lift needs a residue check only on valid words. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueSums (weightedVector subst_weightedVector weighted_vector_at weightedCoordinate
  coordinateBody coordinate_body_at)
open RationalSupMetric (numeratorOf subst_numeratorOf)
open Primes (prime)
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_congr zabs_scale)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_of_eq' dvd_mul')
open RationalSupMetric (denominatorOf)
open LeanProofs.IPRA.Foundations.GapDecision (zabs_ofNat subst_zabs)
open private dvd_zabs_add from IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadCodedPAdicIntegrality
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem fits_of_nonzero_word (Q D X R i : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (pw D Q))
    (nz : Γ ⊢[PRAAx] le one (zabs (numeratorOf (entry (padded Q D X R) i)))) :
    Γ ⊢[PRAAx] tupleFits Q D X i := by
  unfold tupleFits
  ipra_enter [hs] with [hi,nz] using [subst_padded,subst_zabs,subst_numeratorOf,
    subst_tupleLocalSize,Foundations.RuntimePermutationWords.subst_digit]
  ipra_scope s sh Δ shifting [Q,D,X,R,i]
  ipra_cases (lt_or_le (digit D' i' s) (tupleLocalSize X' s)) as [good,bad] with [hi,hs,nz]
  · exact good
  have z := padded_invalid Q' D' X' R' i' s hi hs bad
  ipra_rw [z] at nz using [subst_zabs,subst_numeratorOf]
  unfold numeratorOf at nz
  ipra_rw [fst_pair,fst_pair,snd_pair,monus_zero,add_zero] at nz
  exact lt_zero_absurd _ nz

theorem row_lift_difference (f : ZB) (N L X R x i q p F S H A T l : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hi : Γ ⊢[PRAAx] lt i (pw L N))
    (read : Γ ⊢[PRAAx] tupleFits N L X i ⟶
      dvd q (zabs (ZT.ofNat (twistEntry p F S H N A T l i)-f.val i x))) :
    let U := padded N L X R
    Γ ⊢[PRAAx] dvd q (zabs (twistSummand p F S H N A U T l i - (liftedRow f).val i (pairT U x))) := by
  intro U
  let a := numeratorOf (entry U i)
  let b := ZT.ofNat (twistEntry p F S H N A T l i)-f.val i x
  have e : ZT.toZ Γ (twistSummand p F S H N A U T l i - (liftedRow f).val i (pairT U x)) =
      ZT.toZ Γ (a*b) := by
    rw [ZT.toZ_sub,ZT.toZ_eq (twist_summand_at (Γ := Γ) _ _ _ _ _ _ _ _ _ _),
      ZT.toZ_eq (lifted_row_at (Γ := Γ) _ _ _ _)]
    simp only [a,b,ZT.toZ_mul,ZT.toZ_sub]
    ring
  refine dvd_congr (zabs_congr e).eqSymm ?_
  ipra_cases (zero_or_succ (zabs a)) as [zeroNum,active] with [hi,hq,read]
  · exact dvd_congr ((Foundations.GapDecision.zabs_mul a b).eqTrans (mul_eq_zero_of_left zeroNum)).eqSymm
      (rem_zero _)
  · exact signed_dvd_mul q a b hq (read.impE (fits_of_nonzero_word N L X R i hi
      (Common.one_le_of_pos active)))

#print axioms fits_of_nonzero_word
#print axioms row_lift_difference

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
