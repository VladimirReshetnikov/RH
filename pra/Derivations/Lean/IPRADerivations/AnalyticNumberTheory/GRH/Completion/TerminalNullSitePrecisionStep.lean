import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSitePrecisionEntries

/-! Reduce a coordinate expansion one live summand at a time. Only the left expansion needs a support bound. -/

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

theorem step_at (p k F S H A B l : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le k (succ H)) (hl : Γ ⊢[PRAAx] lt l F) :
    Γ ⊢[PRAAx] rem (entry (liftMul p F S H A B) l) (pw p k) ≐
      rem (ap2 (sumF stepCoordinate) F (pairT (stepData p F S H A B) l)) (pw p k) :=
  (congrAp2 remF (step_coordinate_sum _ _ _ _ _ _ _ hp (le_trans (Common.one_le_succ _) hl) hl)
    (.eqRefl _)).eqTrans (drop_rem hp hk)

def stepSame (p k F S H K A X e : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift F) ⟶ le (var 0) (Syn.shift e) ⟶
      same (pw (Syn.shift p) (Syn.shift k)) (Syn.shift F)
        (liftMul (Syn.shift p) (Syn.shift F) (Syn.shift S) (Syn.shift H)
          (Syn.shift A) (coordinateVector (Syn.shift F) (var 0)))
        (liftMul (Syn.shift p) (Syn.shift F) (Syn.shift S) (Syn.shift K)
          (Syn.shift X) (coordinateVector (Syn.shift F) (var 0))))
ipra_subst stepSame [Syn.subst_shift,Syn.shift_subst,subst_same,subst_liftMul,subst_coordinateVector]

theorem step_same_at (p k F S H K A X e i : PTm n)
    (h : Γ ⊢[PRAAx] stepSame p k F S H K A X e)
    (hi : Γ ⊢[PRAAx] lt i F) (he : Γ ⊢[PRAAx] le i e) :
    Γ ⊢[PRAAx] same (pw p k) F
      (liftMul p F S H A (coordinateVector F i)) (liftMul p F S K X (coordinateVector F i)) := by
  ipra_elim h at i with [hi,he] using [stepSame,subst_same,subst_liftMul,subst_coordinateVector]

theorem same_step (p k F S H K A B X Y e : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hkH : Γ ⊢[PRAAx] le k (succ H)) (hkK : Γ ⊢[PRAAx] le k (succ K))
    (hb : Γ ⊢[PRAAx] low F B e) (cb : Γ ⊢[PRAAx] same (pw p k) F B Y)
    (h : Γ ⊢[PRAAx] stepSame p k F S H K A X e) :
    Γ ⊢[PRAAx] same (pw p k) F (liftMul p F S H A B) (liftMul p F S K X Y) := by
  refine same_of_entries _ _ _ _ ?_
  unfold equalResidues
  ipra_enter [hl] with [hp,hkH,hkK,hb,cb,h] using
    [subst_prime,subst_low,subst_same,subst_liftMul,subst_stepSame]
  refine (step_at _ _ _ _ _ _ _ _ hp hkH hl).eqTrans
    (Prf.eqTrans ?_ (step_at _ _ _ _ _ _ _ _ hp hkK hl).eqSymm)
  have pos := Common.pos_pw (Common.pos_of_two_le hp.andE₁) (Syn.shift k)
  refine rem_sum_congr _ _ _ _ _ pos ?_
  ipra_enter [hi] with [pos,hb,cb,hl,h] using [subst_low,subst_same,subst_pairT,subst_stepData,subst_stepSame]
  ipra_rw [step_coordinate_at,step_coordinate_at]
  have eq := same_at _ _ _ _ _ cb hi
  ipra_cases lt_or_le (Syn.shift (Syn.shift e)) (var 0) as [late,early] with [pos,hb,hi,eq,hl,h]
  · refine Prf.eqTrans ?_ (rem_mul_congr pos eq (.eqRefl _))
    ipra_rw [off _ _ _ _ hb hi late,zero_mul,zero_mul]
  · exact rem_mul_congr pos eq (same_at _ _ _ _ _ (step_same_at _ _ _ _ _ _ _ _ _ _ h hi early) hl)

#print axioms step_at
#print axioms step_same_at
#print axioms same_step

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SiteRead
