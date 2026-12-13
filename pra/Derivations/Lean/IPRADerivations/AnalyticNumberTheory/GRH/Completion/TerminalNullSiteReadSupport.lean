import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSiteReadDegree

/-! A coordinate expansion respects support bounds. Terms whose weights vanish
are discarded before the bound on the basis product is used. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SiteRead

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueSums (weightedVector subst_weightedVector weighted_vector_at
  weightedCoordinate coordinateBody coordinate_body_at)
open HeckeColengthResidueUnitSearch (coordinateVector coordinate_vector_at subst_coordinateVector)
open TerminalJetResidueProducts (rem_sum_factor)
open Primes (prime)
open Fermat (subst_prime)
open LeanProofs.IPRA.Signum (sg)
open Totatives (sg_lt sg_le)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem step_expansion (p F S H A X : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] liftMul p F S H A X ≐ weightedVector stepWeight stepVector
      (pw p (succ H)) F F (stepData p F S H A X) := by
  refine lift_coordinates _ _ _ _ _ _ _ _ _ hp hF ?_
  ipra_enter [_hv] using [subst_stepData]
  exact .andI (step_weight_at _ _ _ _ _ _ _).eqSymm (step_vector_at _ _ _ _ _ _ _).eqSymm

def stepBound (p F S H A d e : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift F) ⟶ le (var 0) (Syn.shift e) ⟶
    low (Syn.shift F) (liftMul (Syn.shift p) (Syn.shift F) (Syn.shift S) (Syn.shift H)
      (Syn.shift A) (coordinateVector (Syn.shift F) (var 0))) (Syn.shift d))
ipra_subst stepBound [Syn.subst_shift,Syn.shift_subst,subst_low,subst_liftMul,subst_coordinateVector]

theorem step_bound_at (p F S H A d e i : PTm n) (h : Γ ⊢[PRAAx] stepBound p F S H A d e)
    (hi : Γ ⊢[PRAAx] lt i F) (he : Γ ⊢[PRAAx] le i e) :
    Γ ⊢[PRAAx] low F (liftMul p F S H A (coordinateVector F i)) d := by
  ipra_elim h at i with [hi,he] using [stepBound,subst_low,subst_liftMul,subst_coordinateVector]

theorem degree_step (p F S H A X d e : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (lo : Γ ⊢[PRAAx] low F X e)
    (h : Γ ⊢[PRAAx] stepBound p F S H A d e) :
    Γ ⊢[PRAAx] low F (liftMul p F S H A X) d := by
  refine degree _ _ _ ?_
  ipra_enter [hl,hd] with [hp,lo,h] using [subst_prime,subst_low,subst_stepBound,subst_liftMul]
  refine (step_coordinate_sum _ _ _ _ _ _ _ hp (le_trans (Common.one_le_succ _) hl) hl).eqTrans ?_
  refine (congrAp2 remF (sum_zero_of_bounded _ _ _ ?_) (.eqRefl _)).eqTrans (rem_zero _)
  ipra_enter [hi] with [lo,h,hl,hd] using [subst_low,subst_stepBound,subst_stepData]
  refine (step_coordinate_at _ _ _ _ _ _ _ _).eqTrans ?_
  ipra_cases lt_or_le (Syn.shift (Syn.shift e)) (var 0) as [late,early] with [hi,lo,h,hl,hd]
  · exact mul_eq_zero_of_left (off _ _ _ _ lo hi late)
  · exact mul_eq_zero_of_right (off _ _ _ _ (step_bound_at _ _ _ _ _ _ _ _ h hi early) hl hd)

theorem degree_shift (p F S H A d j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (lo : Γ ⊢[PRAAx] low F A d)
    (room : Γ ⊢[PRAAx] lt (d+j) F) :
    Γ ⊢[PRAAx] low F (liftMul p F S H A (coordinateVector F j)) (d+j) := by
  ipra_rw [lift_comm p F S H A _ hp (le_trans (Common.one_le_succ _) room)] using [subst_low]
  refine degree_step _ _ _ _ _ _ _ _ hp lo ?_
  unfold stepBound
  ipra_enter [_hi,leq] with [hp,room] using [subst_prime,subst_coordinateVector]
  ipra_scope i sh Δ shifting [p,F,S,H,d,j]
  have small := le_congr (add_comm i j') (.eqRefl _) (add_le_add_right j' leq)
  have e := lift_mul_monomial p' F' S' H' j' i hp (lt_of_le_of_lt small room)
  ipra_rw [e] using [subst_low]
  exact mono _ _ _ _ (degree_basis _ _) small

theorem degree_mul (p F S H A B d e : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (ha : Γ ⊢[PRAAx] low F A d) (hb : Γ ⊢[PRAAx] low F B e)
    (room : Γ ⊢[PRAAx] lt (d+e) F) :
    Γ ⊢[PRAAx] low F (liftMul p F S H A B) (d+e) := by
  refine degree_step _ _ _ _ _ _ _ _ hp hb ?_
  unfold stepBound
  ipra_enter [_hi,hi] with [hp,ha,room] using [subst_prime,subst_low,subst_liftMul]
  have small := add_le_add_left (Syn.shift d) hi
  exact mono _ _ _ _ (degree_shift _ _ _ _ _ _ _ hp ha (lt_of_le_of_lt small room)) small

#print axioms degree_mul
#print axioms degree_shift
#print axioms step_bound_at
#print axioms step_expansion
#print axioms degree_step

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SiteRead
