import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSitePrecisionFold
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSiteReadSum

/-! Reduce weighted sums at a common precision by reducing the weights and vectors in each summand. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SiteRead

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueUnitSearch (coordinateVector subst_coordinateVector)
open TerminalJetResidueProducts (equalResidues subst_equalResidues)
open HeckeColengthResidueAlgebra (packed_vectors_eq_of_entries)
open Primes (prime)
open Fermat (subst_prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open HeckeColengthResidueSums (weightedVector subst_weightedVector weighted_vector_at
  coordinateBody coordinate_body_at)

def stableTerms (w f : PTm 2) (q F N d x y : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    stable (Syn.shift q) (Syn.shift F) (Syn.shift d)
      (inst2 f (var 0) (Syn.shift x)) (inst2 f (var 0) (Syn.shift y)) ⋏
    rem (inst2 w (var 0) (Syn.shift x)) (Syn.shift q) ≐
      rem (inst2 w (var 0) (Syn.shift y)) (Syn.shift q))
ipra_subst stableTerms [Syn.subst_shift,Syn.shift_subst,subst_stable]

theorem stable_term_at (w f : PTm 2) (q F N d x y i : PTm n)
    (h : Γ ⊢[PRAAx] stableTerms w f q F N d x y) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] stable q F d (inst2 f i x) (inst2 f i y) ⋏ rem (inst2 w i x) q ≐ rem (inst2 w i y) q := by
  ipra_elim h at i with [hi] using [stableTerms,subst_stable]

theorem stable_sum (w f : PTm 2) (p k F H K N d x y : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hkH : Γ ⊢[PRAAx] le k (succ H)) (hkK : Γ ⊢[PRAAx] le k (succ K))
    (h : Γ ⊢[PRAAx] stableTerms w f (pw p k) F N d x y) :
    Γ ⊢[PRAAx] stable (pw p k) F d (weightedVector w f (pw p (succ H)) F N x)
      (weightedVector w f (pw p (succ K)) F N y) := by
  refine .andI (low_weighted _ _ _ _ _ _ _ ?_) (same_of_entries _ _ _ _ ?_)
  · unfold lowTerms
    ipra_enter [hi] with [h] using [subst_low,subst_stableTerms]
    exact (stable_term_at _ _ _ _ _ _ _ _ _ h hi).andE₁.andE₁
  · unfold equalResidues
    ipra_enter [hl] with [h,hp,hkH,hkK] using [subst_stableTerms,subst_weightedVector,subst_prime]
    ipra_rw [weighted_vector_at _ _ _ _ _ _ _ hl,weighted_vector_at _ _ _ _ _ _ _ hl,
      drop_rem hp hkH,drop_rem hp hkK]
    have pos := Common.pos_pw (Common.pos_of_two_le hp.andE₁) (Syn.shift k)
    refine rem_sum_congr (coordinateBody w f) (coordinateBody w f) _ _ _ pos ?_
    ipra_enter [hi] with [h,hl,pos] using [subst_stableTerms,subst_pairT]
    ipra_rw [coordinate_body_at,coordinate_body_at]
    have e := stable_term_at _ _ _ _ _ _ _ _ _ h hi
    exact rem_mul_congr pos e.andE₂ (same_at _ _ _ _ _ e.andE₁.andE₂ hl)

#print axioms stable_term_at
#print axioms stable_sum

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SiteRead
