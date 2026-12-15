import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaReadEdges

/-! Sum over exponent words at fixed length and identify a whole block of the coefficient. -/

set_option autoImplicit false
set_option maxHeartbeats 2700000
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
  (model_sum_trim model_length_bound model_span_bound)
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

theorem read_powers (L : PTm 1) (hL : lt L (succ (quo d two)) ∈ theory M y) :
    let q := pw a.p (d+d)
    let U := volume a.Q b a.m
    let N := wordLength d U
    let H := degreeFactor q F R S X V D d
    let t := FiniteSeries.wordIndex d U j d
    let P := wordTable d U q F W
    let A := wordTable d U q F (couplingExponent a b d q F Λ)
    let B := jetMainData a.p (d+d) F R S X d N A
    let g := boxBody a b D d F R S X V W Λ j l
    let x := pairT j (var 0)
    let w := span d U
    let e := span a.r d
    let s := span d d
    (jetRead q F R S H t l (jetMul q F R S N P (inst2 jetMainBody L B)) ≐
      rem (inst2 (C (C (C g))) L (pairT s (pairT e (pairT w x)))) q) ∈ theory M y := by
  intro q U N H t P A B g x w e s
  have nil : Uses (theory M y) [] := by simp [Uses]
  have step := close (maximal M y) nil (jet_main_at a.p (d+d) F R S X d N A L)
  refine model_read_mul_congr q F R S N H t l P step ?_
  have ctx := prepend h.hq (prepend h.hF (prepend h.hR nil))
  have expand := close (maximal M y) ctx
    (coupling_grid a b d Λ q F R S L (item ctx 0) (item ctx 1) (item ctx 2))
  refine model_read_mul_piece_congr a.p (d+d) F R S N H t l P X d L expand ?_
  let z := pairT e (pairT w x)
  let i := pairT (s*L) z
  let f := C (C g)
  let Y := jetSum (gridBody xiEdgeBody) q F N (pw d L) (gridData d U q F R S L d a.r
    (xiWordData a.p d a.Q b a.m a.edges a.forward Λ q F a.r))
  have read : (jetRead q F R S H t l (jetMul q F R S N P (jetPiece a.p (d+d) F R S X d N L Y))
      ≐ rem (ap2 (sumF (offB f)) s i) q) ∈ theory M y := by
    refine model_sum_trim gen (offB f) q i (pw d L) s (model_span_bound d d L (model_length_bound hL)) ?_ ?_
    · exact fun J => box_powers_tail a b D d F R S X V W Λ j l gen L J
    refine model_read_mul_piece_sum gen (gridBody xiEdgeBody) (offB f) a.p (d+d) F R S N H t l
      (pw d L) _ i P X d L (read_modulus h) (read_index h) h.hl ?_
    exact fun J hJ => read_edges a b D d F R S X V W Λ j l gen h L J hL hJ
  exact close (maximal M y) (prepend read nil)
    (Prf.hyp0.eqTrans (congrAp2 remF (block_body_at f s z L).eqSymm (.eqRefl q)))

#print axioms read_powers

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
