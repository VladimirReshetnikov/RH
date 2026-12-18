import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSingularEnumeration

/-! Test membership in a list by bounded search. The
first position of a listed word gives a short code for it
even when different factors produce the same word. -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Labels

open_ipra exports
open SpreadSingular (size subst_size opposite partition)
open LeanProofs.IPRA.Foundations.FilteredEnumeration
  (sel sel_spec sel_rank rank_lt_size eqK_ne eq_of_eqK)
open LeanProofs.IPRA.Foundations.BoundedReflection
  (exB wit ex_intro ex_elim ex_none ex_cases inst2_sgB)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def matchWord (F : PTm 2) : PTm 2 :=
  eqb (inst2 F (var 0) (sndT (var 1))) (fstT (var 1))

def listed (F : PTm 2) : PTm 2 :=
  exB (matchWord F) (fstT (var 1)) (pairT (var 0) (sndT (var 1)))

def index (F : PTm 2) (L x w : PTm n) := wit (matchWord F) L (pairT w x)

def pick (F : PTm 2) (B L x i : PTm n) := sel (listed F) i B (pairT L x)

def code (F : PTm 2) (B L x i : PTm n) := index F L x (pick F B L x i)

ipra_subst index [wit]
ipra_subst pick [sel,wit]
ipra_subst code

theorem match_at (F : PTm 2) (x w i : PTm n) :
    Γ ⊢[PRAAx] inst2 (matchWord F) i (pairT w x) ≐ eqb (inst2 F i x) w := by
  ipra_eval [matchWord,subst_inst2]
  ipra_rw [congrInst2 F (.eqRefl i) (snd_pair w x)]

theorem listed_at (F : PTm 2) (L x w : PTm n) :
    Γ ⊢[PRAAx] inst2 (listed F) w (pairT L x) ≐ exB (matchWord F) L (pairT w x) := by
  ipra_eval [listed,exB,Foundations.BoundedReflection.allB]

theorem hit (F : PTm 2) (L x w i : PTm n)
    (hi : Γ ⊢[PRAAx] lt i L) (e : Γ ⊢[PRAAx] inst2 F i x ≐ w) :
    Γ ⊢[PRAAx] inst2 (listed F) w (pairT L x) ≐ one :=
  (listed_at _ _ _ _).eqTrans (ex_intro _ (SpreadSingular.nz_of_one
    ((match_at _ _ _ _).eqTrans (eqb_of_eq e))) hi)

theorem lookup (F : PTm 2) (L x w : PTm n)
    (h : Γ ⊢[PRAAx] neg (inst2 (listed F) w (pairT L x) ≐ zero)) :
    let i := index F L x w
    Γ ⊢[PRAAx] lt i L ⋏ inst2 F i x ≐ w := by
  have ne : Γ ⊢[PRAAx] neg (exB (matchWord F) L (pairT w x) ≐ zero) :=
    .impI (h.wk.impE ((listed_at _ _ _ _).eqTrans .hyp0))
  ipra_obtain ⟨hi,ok⟩ := SpreadSingular.found _ ne
  refine .andI hi ?_
  ipra_cases (eq_or_ne (inst2 F (index F L x w) x) w) as [e,e] with [ok]
  · exact e
  · exact .botE _ (ok.impE ((match_at _ _ _ _).eqTrans (eqb_of_ne e)))

theorem read (F : PTm 2) (B L x i : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (size (listed F) B (pairT L x))) :
    let j := code F B L x i
    Γ ⊢[PRAAx] lt j L ⋏ size (listed F) (inst2 F j x) (pairT L x) ≐ i := by
  ipra_obtain ⟨_,ok,rank⟩ := sel_spec (listed F) hi
  ipra_obtain ⟨hj,e⟩ := lookup _ _ _ _ ok
  exact .andI hj ((congrAp2 _ e (.eqRefl _)).eqTrans rank)

#print axioms hit
#print axioms lookup
#print axioms read

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Labels
