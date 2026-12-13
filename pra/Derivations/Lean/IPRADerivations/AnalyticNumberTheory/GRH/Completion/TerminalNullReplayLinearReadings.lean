import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayLinearBudget
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayLinearSampleTests
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSourceEvaluationResidues

/-! Compare adaptive coordinates from the unscaled determinant identity and the charge inequality. -/

set_option autoImplicit false
set_option maxHeartbeats 1460000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open Primes (prime)
open MinorAxis (setup)
open MinorSource (records sites targets width)
open MinorSubst (volume)
open TerminalFillingTraceLabelCounts (traceHeightSum)
open HeckeColengthResidueSums (scalarVector scalar_vector_at scalar_vector_coordinates)
open GaussianRationalHorner (qmul)
open SourceEvaluation (determinantSum fillings extent)
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalModelNumerals (Generated)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)

variable {Γ : List (Fm PTm 1)}

theorem compare_readings (p k c X Y Z L : PTm 1)
    (hp : Γ ⊢[PRAAx] prime p) (e : Γ ⊢[PRAAx] rem X (pw p k) ≐ X)
    (hs : Γ ⊢[PRAAx] qAgrees p k (visibleNat X) (qmul (visibleNat c) L))
    (hr : Γ ⊢[PRAAx] qAgrees p k (visibleNat Z) L)
    (ht : Γ ⊢[PRAAx] Y ≐ rem (c * Z) (pw p (succ k))) :
    Γ ⊢[PRAAx] X ≐ rem Y (pw p k) := by
  have eq := q_agree_mul hp (visible_integral p c hp) (visible_integral p Z hp)
    (q_agree_self _ _ hp) hr
  have h := q_agree_congr (visible_mul c Z).eqSymm (.eqRefl _) eq
  have low := VectorGrid.reduce_entry hp (le_succ_self k) ht
  exact e.eqSymm.eqTrans ((SourceEvaluation.residues hp
    (q_agree_trans hp hs (q_agree_symm hp h))).eqTrans low.eqSymm)

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

theorem compare_point (g : Generated M x) (P W b X E V G C u J z l : PTm 1)
    (hp : prime a.p ∈ theory M x) (hb : le b a.N ∈ theory M x)
    (shape : setup (records a.records E V G C a.m a.Q b) a.records a.Q ∈ theory M x)
    (ok : MinorSite.valid a.records a.Q ∈ theory M x) (hl : lt l a.degree ∈ theory M x)
    (paid : le (MinorBudget.total MinorBudget.chargeBody a.records W V a.Q) u ∈ theory M x) :
    let T := records a.records E V G C a.m a.Q b
    let r := width a.records a.Q
    let S := sites T a.records a.Q
    let Y := targets T a.records a.Q
    let d := traceHeightSum Y r r
    let A := multiplier a (succ P) b W V u
    let R := network a (succ P) W b X
    let U := volume a.Q b a.m
    le (extent a T d) J ∈ theory M x →
    qAgrees a.p (succ P) (visibleNat (entry (raw a (succ P) b T X d z) l))
      (determinantSum a P b l T b d z) ∈ theory M x →
    (entry (VectorGrid.sourceValue a P b (fillings T a.records a.Q) r d (pw a.p u) J z) l ≐
      rem (entry (twistedSlots a (succ P) b S Y r A R U z) l) (pw a.p (succ P))) ∈ theory M x := by
  intro T r S Y d A R U wide eq
  have h := SourceEvaluation.record_coordinate a g P b l E V G C b d (pw a.p u) J z hp hl shape ok wide
  have ctx := prepend hp (prepend hb (prepend shape (prepend hl (prepend paid
    (prepend h (prepend eq (by simp [Uses] : Uses (theory M x) [])))))))
  apply close (maximal M x) ctx
  have pr := item ctx 0
  have ch := charged a (succ P) W b X E V G C u z l pr (item ctx 1) (item ctx 2)
    (item ctx 3) (item ctx 4)
  refine compare_readings _ _ _ _ _ _ _ pr ?_ (item ctx 5) (item ctx 6) ch
  have red := scalar_vector_at (pw a.p (succ P)) a.degree (pw a.p u)
    (SourceEvaluation.unscaled a P b T d J z) l (item ctx 3)
  exact (congrAp2 remF red (.eqRefl _)).eqTrans
    ((Division.rem_idempotent (Common.pos_pw (Common.pos_of_two_le pr.andE₁) _)).eqTrans red.eqSymm)

#print axioms compare_readings
#print axioms compare_point

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear
