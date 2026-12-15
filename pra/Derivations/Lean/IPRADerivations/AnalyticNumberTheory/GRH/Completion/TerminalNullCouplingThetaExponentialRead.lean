import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaReadPowers
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaComparisonJet

/-! The finite word exponential computes the original coefficient at every target coordinate. -/

set_option autoImplicit false
set_option maxHeartbeats 2900000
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
  (model_sum_trim model_half_bound)
open TerminalModelGuard (theory maximal)
open TerminalModelNumerals (Generated)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open MinorSubst (degreeWord volume)
open Primes (prime)

local notation "C" => LeanProofs.IPRA.Foundations.BlockedSum.blockBody

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable {M : PRAModel} {y : M.V}

/-- No realization hypothesis on the two stored coefficient tables is needed.
The argument applies to all ordered lists including the empty product. -/
theorem word_exponential_read (a : FamilyNetwork 1) (gen : Generated M y)
    (b D d F R S X V W Λ : PTm 1)
    (hp : prime a.p ∈ theory M y) (perm : a.permutation ∈ theory M y)
    (hq : le two (pw a.p (d+d)) ∈ theory M y) (hF : le one F ∈ theory M y)
    (hR : lt R (pw (pw a.p (d+d)) F) ∈ theory M y) :
    exponentialRead a (theory M y) b D d F R S X V W Λ := by
  intro j l wj hl
  have h : ReadBounds a (theory M y) b d F R j l := ⟨hp,perm,hq,hF,hR,wj,hl⟩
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
  let Z := normalizedRead a.p D d U F R S X V (exponentialJet a b d F R S X W Λ) j l
  let f := C (C (C g))
  let z := pairT s (pairT e (pairT w x))
  have read : (Z ≐ rem (ap2 (sumF f) (succ d) z) q) ∈ theory M y := by
    refine model_sum_trim gen f q z (succ (quo d two)) (succ d) (model_half_bound d) ?_ ?_
    · exact fun L _ => box_length_tail a b D d F R S X V W Λ j l gen hp L
    refine model_read_mul_sum gen jetMainBody f q F R S N H t l (succ (quo d two)) B z P
      (read_modulus h) (read_index h) hl ?_
    exact read_powers a b D d F R S X V W Λ j l gen h
  have ctx := prepend read (by simp [Uses] : Uses (theory M y) [])
  exact close (maximal M y) ctx
    (Prf.hyp0.eqTrans (coefficient_blocks a b D d F R S X V W Λ j l).eqSymm)

#print axioms word_exponential_read

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
