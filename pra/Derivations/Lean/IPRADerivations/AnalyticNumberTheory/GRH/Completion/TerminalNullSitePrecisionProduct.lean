import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSitePrecisionStep

/-! Below the degree cutoff, changing lift precision preserves the coefficients at every common lower precision. -/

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

theorem same_shift (p k F S H K A X d j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hkH : Γ ⊢[PRAAx] le k (succ H)) (hkK : Γ ⊢[PRAAx] le k (succ K))
    (ha : Γ ⊢[PRAAx] low F A d) (ca : Γ ⊢[PRAAx] same (pw p k) F A X)
    (room : Γ ⊢[PRAAx] lt (d+j) F) :
    Γ ⊢[PRAAx] same (pw p k) F (liftMul p F S H A (coordinateVector F j))
      (liftMul p F S K X (coordinateVector F j)) := by
  have pos := le_trans (Common.one_le_succ _) room
  ipra_rw [lift_comm p F S H A _ hp pos,lift_comm p F S K X _ hp pos] using [subst_same]
  refine same_step _ _ _ _ _ _ _ _ _ _ _ hp hkH hkK ha ca ?_
  unfold stepSame
  ipra_enter [_hi,leq] with [hp,room] using [subst_prime,subst_same,subst_liftMul,subst_coordinateVector]
  ipra_scope i sh Δ shifting [p,F,S,H,K,d,j]
  have small := le_congr (add_comm i j') (.eqRefl _) (add_le_add_right j' leq)
  have fit := lt_of_le_of_lt small room
  ipra_rw [lift_mul_monomial p' F' S' H' j' i hp fit,lift_mul_monomial p' F' S' K' j' i hp fit]
    using [subst_same]
  exact .eqRefl _

theorem same_mul (p k F S H K A B X Y d e : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hkH : Γ ⊢[PRAAx] le k (succ H)) (hkK : Γ ⊢[PRAAx] le k (succ K))
    (ha : Γ ⊢[PRAAx] low F A d) (hb : Γ ⊢[PRAAx] low F B e)
    (ca : Γ ⊢[PRAAx] same (pw p k) F A X) (cb : Γ ⊢[PRAAx] same (pw p k) F B Y)
    (room : Γ ⊢[PRAAx] lt (d+e) F) :
    Γ ⊢[PRAAx] same (pw p k) F (liftMul p F S H A B) (liftMul p F S K X Y) := by
  refine same_step _ _ _ _ _ _ _ _ _ _ _ hp hkH hkK hb cb ?_
  unfold stepSame
  ipra_enter [_hi,hi] with [hp,hkH,hkK,ha,ca,room]
    using [subst_prime,subst_low,subst_same,subst_liftMul,subst_coordinateVector]
  exact same_shift _ _ _ _ _ _ _ _ _ _ hp hkH hkK ha ca (lt_of_le_of_lt (add_le_add_left _ hi) room)

#print axioms same_shift
#print axioms same_mul

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SiteRead
