import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullChoiceColumn

/-! Sum the marked neighbor loss over a sequence F of actual columns of a
fixed height. Only the entries within each individual column must be distinct. -/

set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullChoice

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open TerminalNullFrame (weightBody)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_up_shift')
open LeanProofs.IPRA.Pigeonhole (noRep subst_noRep)


variable {n : ℕ} {Γ : List (Fm PTm n)}

def filled (F h κ : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift κ) ⟶ noRep weightBody (Syn.shift h) (entry (Syn.shift F) (var 0)))

ipra_subst filled [subst_up_shift', Syn.up]

def heightData (M F J r h : PTm n) :=
  pairT M (pairT F (pairT J (pairT r h)))

def netHeightBody : PTm 2 :=
  let z := var 1
  let F := fstT (sndT z)
  let J := fstT (sndT (sndT z))
  let t := sndT (sndT (sndT z))
  netColumn (fstT z) (entry F (var 0)) J (fstT t) (sndT t)

def netHeight (M F J r h κ : PTm n) :=
  ap2 (sumF netHeightBody) κ (heightData M F J r h)

ipra_subst heightData
ipra_subst netHeight

theorem net_height_at (M F J r h i : PTm n) :
    Γ ⊢[PRAAx] inst2 netHeightBody i (heightData M F J r h) ≐
      netColumn M (entry F i) J r h := by
  ipra_eval [netHeightBody,heightData]

theorem net_height_le (M F J r h κ : PTm n) (distinct : Γ ⊢[PRAAx] filled F h κ) :
    Γ ⊢[PRAAx] le (netHeight M F J r h κ) (κ*(marked M*(eqb h one+low h*r))) := by
  apply sum_le_uniform_bound
  ipra_enter [hi] using [subst_heightData,subst_marked,subst_low]
  ipra_scope i sh Δ shifting [M,F,J,r,h]
  exact le_congr (net_height_at M' F' J' r' h' i).eqSymm (.eqRefl _)
    (net_column_le _ _ _ _ _ (distinct.allOpen.wk.impE hi))

#print axioms net_height_at
#print axioms net_height_le

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullChoice
