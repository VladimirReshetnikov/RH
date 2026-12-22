import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftSubstIdentity

/-! Evaluate the transposed monomial at an arbitrary input under a binder.
The extra parameter travels with the input for the weight of the same row. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open Primes (prime)
open TerminalFillingTraceLabelCounts (degreeCounts subst_degreeCounts)
open TerminalFillingKronecker (totalDegree)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def packedProjection (B : PTm 3) : PTm 3 :=
  entry (inst3 B (var 0) (var 1) (fstT (fstT (var 2)))) (sndT (var 2))

theorem packed_projection_at (B : PTm 3) (j i x t l : PTm n) :
    Γ ⊢[PRAAx] inst3 (packedProjection B) j i (pairT (pairT x t) l) ≐
      entry (inst3 B j i x) l := by
  ipra_eval [packedProjection,subst_entry,subst_inst3]
  exact entry_congr (congrInst3 B (.eqRefl _) (.eqRefl _)
    ((congrFst (fst_pair _ _)).eqTrans (fst_pair _ _))) (.eqRefl l)

theorem eval_packed {Δ : List (Fm PTm n)} (p F S H M d U N : PTm 1) (x t i J l z : PTm n)
    (hp : Δ ⊢[PRAAx] prime (inst1 p x)) (hl : Δ ⊢[PRAAx] lt l (inst1 F x))
    (hJ : Δ ⊢[PRAAx] lt (pw (succ (inst1 d x)) (inst1 U x) *
      totalDegree (degreeCounts (succ (inst1 d x)) i (inst1 N x)) (inst1 N x)) J) :
    let q := pw (inst1 p x) (succ (inst1 H x))
    let B := matrix p F S H M d U N
    let X := assignment q (inst1 F x) (inst1 M x) (inst1 d x) (inst1 U x) z (inst1 N x)
    Δ ⊢[PRAAx] rem (VectorGrid.value (rowB (packedProjection B)) J (pairT i (pairT (pairT x t) l)) z) q ≐
      entry (monomial (inst1 p x) (inst1 F x) (inst1 S x) (inst1 H x) X
        (degreeCounts (succ (inst1 d x)) i (inst1 N x)) (inst1 N x)) l := by
  intro q B X
  have hq := pw_one_le (le_trans Common.one_le_two hp.andE₁) (succ (inst1 H x))
  have hF := le_trans (Common.one_le_succ l) hl
  refine Prf.eqTrans ?_ (entry_congr (eval_expansion _ _ _ _ _ _ _ _ _ z _
    (le_refl (inst1 N x)) hp hF) (.eqRefl l))
  refine collect (rowB (packedProjection B)) q (inst1 F x) _ l z J _
    (pairT i (pairT (pairT x t) l)) hq hl (expansion_bound _ _ _ _ _ _ _ _ _) hJ ?_
  unfold q B
  ipra_enter [_hj] using [subst_inst1,subst_expansion,subst_degreeCounts,pw]
  refine (VectorGrid.read_row _ _ _ _).eqTrans ((packed_projection_at _ _ _ _ _ _).eqTrans ?_)
  rw [matrix_at]
  exact .eqRefl _

#print axioms packed_projection_at
#print axioms eval_packed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
