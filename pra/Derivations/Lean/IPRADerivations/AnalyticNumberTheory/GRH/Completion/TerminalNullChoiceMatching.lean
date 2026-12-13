import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullChoiceRows

/-! Expand the marked count in terms of the row profile. The two fillings
can have different heights and different column multiplicities. Matching
is needed only at the indices that actually appear in J. -/

set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullChoice

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open TerminalNullFrame (weightBody)
open LeanProofs.IPRA.Pigeonhole (noRep subst_noRep)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_up_shift')

variable {n : ℕ} {Γ : List (Fm PTm n)}

def profileBody : PTm 2 :=
  let i := var 0
  let z := var 1
  let J := fstT z
  let F := fstT (sndT z)
  let t := sndT (sndT z)
  firstMark J i*rowTotal (entry J i) F (fstT t) (sndT t)

def profile (F J r K N : PTm n) :=
  ap2 (sumF profileBody) r (pairT J (pairT F (pairT K N)))

ipra_subst profile

theorem profile_at (F J i K N : PTm n) :
    Γ ⊢[PRAAx] inst2 profileBody i (pairT J (pairT F (pairT K N))) ≐
      firstMark J i*rowTotal (entry J i) F K N := by
  ipra_eval [profileBody]

theorem profile_succ (F J r K N : PTm n) :
    Γ ⊢[PRAAx] profile F J (succ r) K N ≐
      profile F J r K N+firstMark J r*rowTotal (entry J r) F K N :=
  (sum_succ profileBody r _).eqTrans (congrAdd (.eqRefl _) (profile_at F J r K N))

theorem marked_by_rows (F J r K N : PTm n) :
    Γ ⊢[PRAAx] markedTotal F J r K N ≐ profile F J r K N := by
  ipra_induct r
  · exact (marked_total_zero _ _ _ _).eqTrans (sum_zero _ _).eqSymm
  ipra_step [ih]
  ipra_rw [marked_total_succ,profile_succ,ih]

def matchingRows (J r F K N G L P : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift r) ⟶
    rowTotal (entry (Syn.shift J) (var 0)) (Syn.shift F) (Syn.shift K) (Syn.shift N) ≐
      rowTotal (entry (Syn.shift J) (var 0)) (Syn.shift G) (Syn.shift L) (Syn.shift P))

ipra_subst matchingRows [subst_up_shift', Syn.up]

theorem marked_match (J r F K N G L P : PTm n)
    (same : Γ ⊢[PRAAx] matchingRows J r F K N G L P) :
    Γ ⊢[PRAAx] markedTotal F J r K N ≐ markedTotal G J r L P := by
  ipra_rw [marked_by_rows,marked_by_rows]
  unfold profile
  ipra_sum_lin on r [hi]
  ipra_rw [profile_at,profile_at]
  exact congrMul (.eqRefl _) (same.allOpen.wk.impE hi)

#print axioms profile_at
#print axioms profile_succ
#print axioms marked_by_rows
#print axioms marked_match

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullChoice
