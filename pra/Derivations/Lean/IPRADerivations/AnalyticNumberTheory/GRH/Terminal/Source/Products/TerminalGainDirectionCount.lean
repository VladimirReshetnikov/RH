import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalGainSelectedCount
import IPRADerivations.Core.EvalTactics

/-! Read the number of selected source places inside the full unit
fold used for direction gains. -/

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainDirectionCount

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (totBody inst2_tot)
open LeanProofs.IPRA.SumTactics (sum_const_of)
open TerminalOriginalPrimeGain (selected)
open TerminalOriginalPrimeGainSum (unitMask subst_selected)
open TerminalGainPlaceMembership (distinct subst_distinct exact_count visit_at)
open TerminalGainSelectedCount (members)
open private visit from IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalOriginalPrimeGain

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def matrix : PTm 3 :=
  eqb (entry (fstT (var 2)) (var 1)) (var 0)*inst2 totBody (var 0) (sndT (var 2))

private theorem matrix_at (places Q τ i : PTm n) :
    Γ ⊢[PRAAx] inst3 matrix τ i (pairT places Q) ≐ eqb (entry places i) τ*inst2 totBody τ Q := by
  ipra_eval [matrix,subst_entry]
  rw [inst2_tot]
  exact .eqRefl _

private def marked (places Q τ : PTm n) :=
  inst2 totBody τ Q*selected places τ

ipra_subst marked [subst_inst2,subst_selected]

def body : PTm 2 := marked (fstT (var 1)) (sndT (var 1)) (var 0)

theorem body_at (places Q τ : PTm n) :
    Γ ⊢[PRAAx] inst2 body τ (pairT places Q) ≐ unitMask Q τ*selected places τ := by
  change Γ ⊢[PRAAx] inst2 body τ (pairT places Q) ≐ eqb (gcd τ Q) one*selected places τ
  rw [← inst2_tot]
  ipra_eval [body,subst_marked]

private theorem row (places Q τ : PTm n) (inj : Γ ⊢[PRAAx] distinct places) :
    Γ ⊢[PRAAx] inst2 (oB matrix) τ (pairT (length places) (pairT places Q)) ≐
      inst2 body τ (pairT places Q) := by
  let v := pairT places Q
  let A := inst2 totBody τ Q
  refine (oB_at matrix τ (length places) v).eqTrans ?_
  refine (sum_scale_bounded (rowB matrix) visit (length places) A (pairT places τ) (pairT τ v) ?_).eqTrans ?_
  · ipra_enter [_inside] using [v,A,length,subst_inst2]
    let sh (b : PTm n) := Syn.shift b
    let v' := pairT (sh places) (sh Q)
    let i : PTm (n+1) := var 0
    rw [inst2_rowB]
    refine (congrInst3 matrix (fst_pair (sh τ) v') (.eqRefl i) (snd_pair (sh τ) v')).eqTrans ?_
    refine (matrix_at (sh places) (sh Q) (sh τ) i).eqTrans ((mul_comm _ _).eqTrans ?_)
    exact congrMul (.eqRefl _) (visit_at (sh places) (sh τ) i).eqSymm
  · have aRead : Γ ⊢[PRAAx] A ≐ unitMask Q τ := by
      unfold A unitMask
      rw [inst2_tot]
      exact .eqRefl _
    exact (congrMul aRead (exact_count places τ inj)).eqTrans (body_at places Q τ).eqSymm

private theorem col (places Q i : PTm n)
    (hi : Γ ⊢[PRAAx] lt (entry places i) Q) (unit : Γ ⊢[PRAAx] gcd (entry places i) Q ≐ one) :
    Γ ⊢[PRAAx] inst2 (pB matrix) i (pairT Q (pairT places Q)) ≐ one := by
  let v := pairT places Q
  let r := entry places i
  refine (pB_at matrix i Q v).eqTrans ?_
  refine (sum_congr_bounded (colB matrix) (dB totBody) (pairT i v) (pairT r Q) Q ?_).eqTrans
    ((sum_delta totBody hi).eqTrans ?_)
  · ipra_enter [_inside] using [v,r,subst_entry]
    let sh (b : PTm n) := Syn.shift b
    let v' := pairT (sh places) (sh Q)
    let τ : PTm (n+1) := var 0
    rw [inst2_colB,inst2_dB]
    refine (congrInst3 matrix (.eqRefl τ) (fst_pair (sh i) v') (snd_pair (sh i) v')).eqTrans ?_
    refine (matrix_at (sh places) (sh Q) τ (sh i)).eqTrans ?_
    exact congrMul (Common.congrEqb (fst_pair _ _) (.eqRefl τ)).eqSymm
      ((congrInst2 totBody (.eqRefl τ) (snd_pair _ _)).eqSymm)
  · rw [inst2_tot]
    exact eqb_of_eq unit

/-- The full unit sum counts each selected place exactly once. -/
theorem selected_count (q Q places : PTm n)
    (inj : Γ ⊢[PRAAx] distinct places) (selectedRows : Γ ⊢[PRAAx] members q Q places) :
    Γ ⊢[PRAAx] ap2 (sumF body) Q (pairT places Q) ≐ length places := by
  let v := pairT places Q
  let L := length places
  have beginRows := sum_congr_bounded (Γ := Γ) body (oB matrix) v (pairT L v) Q (by
    ipra_enter [_inside] with [inj] using [v,L,length,subst_distinct]
    exact (row (Syn.shift places) (Syn.shift Q) (var 0) inj).eqSymm)
  refine beginRows.eqTrans ((fubini matrix Q L v).eqTrans ?_)
  refine (sum_const_of (pB matrix) L one (pairT Q v) ?_).eqTrans (Common.mul_one_right L)
  ipra_enter [inside] using [L,v,length]
  have read := selectedRows.allOpen.wk.impE inside
  exact col (Syn.shift places) (Syn.shift Q) (var 0) read.andE₁ read.andE₂.andE₁

#print axioms selected_count

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainDirectionCount
