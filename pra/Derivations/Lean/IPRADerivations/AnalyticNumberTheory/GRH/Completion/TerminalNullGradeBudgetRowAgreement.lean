import IPRADerivations.Foundations.PermutationIncidenceExchange
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullGradeBudgetSparseTable
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullChoiceSparseTransfer

/-! # Row agreement on the two orientations of an orbit

The permutations exchange M and U. Where either entry is positive,
it carries the selected indices. Where neither is positive there is
no charge and the choice of indices is immaterial. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7800

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.GradeBudget

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.PermutationIncidence
  (exchangeFamily subst_exchangeFamily map_exchange envelope_exchange)
open LeanProofs.IPRA.Pigeonhole (cnt)
open TerminalNullChoice (marked subst_marked neighborCharge sparse_transfer)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def carries (m J k : PTm n) := m ≐ zero ⋎ m ≐ rowCode J k
def rowAgreement (m u J k : PTm n) :=
  carries m J k ⋏ carries u J k ⋏ marked m * marked u ≐ zero
ipra_subst carries
ipra_subst rowAgreement

theorem row_flag_mark {m J k : PTm n} (i : PTm n) (sel : Γ ⊢[PRAAx] carries m J k) :
    let y := cnt weightBody k i J
    Γ ⊢[PRAAx] marked (rowFlag m i) ≐ marked m * marked y ⋏
      marked m * marked (rowFlag m i) ≐ marked m * marked y := by
  intro y
  have z : Γ ⊢[PRAAx] marked (zero : PTm n) ≐ zero :=
    Common.eqb_compl_zero_of_eq (.eqRefl _)
  have live : Γ ⊢[PRAAx] marked (rowCode J k) ≐ one :=
    Common.eqb_compl_one_of_ne (OrderTactics.ne_zero_of_one_le (Common.one_le_succ _))
  unfold carries at sel
  ipra_rcases sel as off | code with [z,live]
  · ipra_rw [off,row_absent,z,zero_mul] using [subst_marked,subst_rowFlag]
    exact .andI (.eqRefl _) (zero_mul _)
  · ipra_rw [code,row_present,live,one_mul] using [subst_marked,subst_rowFlag]
    exact .andI (.eqRefl _) (.eqRefl _)

theorem sparse_fee_eq {M U A B Q r s J k : PTm n} (i h : PTm n)
    (perm : Γ ⊢[PRAAx] routes A B Q r) (swap : Γ ⊢[PRAAx] exchangeFamily A M U Q r)
    (hr : Γ ⊢[PRAAx] le one r) (hs : Γ ⊢[PRAAx] lt s Q)
    (sel : Γ ⊢[PRAAx] rowAgreement (entry M s) (entry U s) J k) :
    Γ ⊢[PRAAx] sparseFee M A B Q r s i h ≐
      neighborCharge (entry M s) (entry U s) (cnt weightBody k i J) h := by
  have hM := row_flag_mark i sel.andE₁
  have hU := row_flag_mark i sel.andE₂.andE₁
  have e : Γ ⊢[PRAAx] marked (entry (envelope M A B Q r) s) ≐ marked (entry U s) :=
    envelope_exchange perm swap hr hs
  have y : Γ ⊢[PRAAx] marked (entry (envelope (flagColumn M Q i) A B Q r) s) ≐
      marked (rowFlag (entry U s) i) := by
    have col := map_exchange flagBodyAtRow i perm swap
    refine (envelope_exchange perm col hr hs).eqTrans ?_
    change Γ ⊢[PRAAx] marked (entry (flagColumn U Q i) s) ≐ _
    ipra_rw [flag_column_at _ _ _ _ hs] using [subst_marked]
  unfold sparseFee
  refine (sparse_transfer (H := entry (envelope M A B Q r) s)
    (R := entry (envelope (flagColumn M Q i) A B Q r) s) h hM.andE₂ ?_).eqTrans ?_
  · ipra_rw [e,y]
    ipra_lc 𝔞 (marked (entry U s)) * natEq hM.andE₁ +
      𝔞 (marked (cnt weightBody k i J)) * natEq sel.andE₂.andE₂ + natEq hU.andE₁
  · unfold neighborCharge TerminalNullChoice.neighborTerm
    ipra_rw [e]

#print axioms row_flag_mark
#print axioms sparse_fee_eq

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.GradeBudget
