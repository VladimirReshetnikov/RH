import IPRADerivations.Foundations.MaximalContexts.SumPadding
import IPRADerivations.Foundations.MaximalContexts.WordBounds
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaReadPrefactor

/-! Read the edge sum with its true length-dependent bound, then add back its zero tail. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Algebra
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.BlockedSum (offset_block_at block_body_at)
open LeanProofs.IPRA.Foundations.GeneratedModels
  (model_sum_trim model_length_bound model_span_bound model_fits_span)
open TerminalModelGuard (theory maximal)
open TerminalModelNumerals (Generated)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open MinorSubst (degreeWord volume)
open Primes (prime)

local notation "C" => LeanProofs.IPRA.Foundations.BlockedSum.blockBody

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable {M : PRAModel} {y : M.V}

variable (a : FamilyNetwork 1) (b D d F R S X V W Λ j l : PTm 1)
    (gen : Generated M y) (h : ReadBounds a (theory M y) b d F R j l)

include gen h

theorem read_edges (L J : PTm 1)
    (hL : lt L (succ (quo d two)) ∈ theory M y) (hJ : lt J (pw d L) ∈ theory M y) :
    let q := pw a.p (d+d)
    let U := volume a.Q b a.m
    let N := wordLength d U
    let H := degreeFactor q F R S X V D d
    let t := FiniteSeries.wordIndex d U j d
    let P := wordTable d U q F W
    let A := xiWordData a.p d a.Q b a.m a.edges a.forward Λ q F a.r
    let B := gridData d U q F R S L d a.r A
    let T := jetPiece a.p (d+d) F R S X d N L (inst2 (gridBody xiEdgeBody) J B)
    let g := boxBody a b D d F R S X V W Λ j l
    let x := pairT j (var 0)
    let w := span d U
    let e := span a.r d
    let s := span d d
    (jetRead q F R S H t l (jetMul q F R S N P T) ≐
      rem (inst2 (offB (C (C g))) J (pairT (s*L) (pairT e (pairT w x)))) q) ∈ theory M y := by
  intro q U N H t P A B T g x w e s
  have nil : Uses (theory M y) [] := by simp [Uses]
  have step := close (maximal M y) nil (grid_body_at xiEdgeBody d U q F R S L d a.r A J)
  refine model_read_mul_piece_congr a.p (d+d) F R S N H t l P X d L step ?_
  refine read_offset_block (C g) q e (pairT w x) (s*L) J ?_
  refine model_sum_trim gen (offB (C g)) q _ (pw a.r L) e (model_span_bound a.r d L (model_length_bound hL)) ?_ ?_
  · intro E hE high
    exact box_labels_tail a b D d F R S X V W Λ j l gen L J E
      (model_fits_span d d L J (model_length_bound hL) hJ) hE high
  refine model_read_mul_piece_sum gen (FiniteSeries.tupleBody (FiniteSeries.rowChoice xiEdgeBody))
    (offB (C g)) a.p (d+d) F R S N H t l (pw a.r L)
    (FiniteSeries.tupleData q F R S N L a.r (rowChoiceData d U q F d J A)) _ P X d L
    (read_modulus h) (read_index h) h.hl ?_
  intro E hE
  have row := close (maximal M y) nil
    (xi_product_at a.p d a.Q b a.m a.edges a.forward Λ q F R S a.r L J E)
  exact model_read_mul_piece_congr a.p (d+d) F R S N H t l P X d L row
    (read_prefactor a b D d F R S X V W Λ j l gen h L J E hL hJ hE)

#print axioms read_edges

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
