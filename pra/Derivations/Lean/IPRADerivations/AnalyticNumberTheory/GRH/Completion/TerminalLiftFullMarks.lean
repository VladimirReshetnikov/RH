import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalAdditionalRows
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftStabilizer

/-! # The two full marks in the ordinary comparison

At a fixed pair of principal primes we can first compare with the two
full marks alone. Class bounds still apply at this level. Restoring
the last block takes a single local row test on the matrix already
found, even when the additional prime is one of the principal primes. -/

set_option autoImplicit false
set_option maxHeartbeats 3900000
set_option maxRecDepth 65000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftLevel

open_ipra
open LeanProofs.IPRA.Analysis
open FinalLevelPlaceCount (fullCount)
open OrdinaryMovingTrace (atLevel labelBounds metric_weight rankData)
open OrdinaryTwistParameter (coefficient)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open RationalDoubleCoset (fullData full_level freeData pairTest pairWitness pairChange
  threeMarks test_additional_rows)
open RationalMatrixValuation (fixesRows)
open RationalNormRows (levelData lastRows)
open SpreadRamifiedIndex (firstLevelPrime secondLevelPrime)
open TerminalGainArchCofinal (level)

variable {Γ : List (Fm PTm 1)} (s : Inputs) (X t J : PTm 1) {U : PTm 1}

theorem full_label_bounds
    (data : Γ ⊢[PRAAx] selectedRankData s X t J)
    (free : Γ ⊢[PRAAx] selectedFreeData s X t J)
    (pos : Γ ⊢[PRAAx] le one U) (cap : Γ ⊢[PRAAx] le U (pw X (num 7))) :
    let h := two*fullCount (num 18480) X
    let p := firstLevelPrime s X t
    let q := secondLevelPrime s X t
    Γ ⊢[PRAAx] labelBounds (.rows threeMarks) s.twist X U (p*q)
      (fullData p q U h (principalFactor s X t).bar) := by
  intro h p q
  unfold selectedRankData rankData at data
  unfold selectedFreeData freeData at free
  dsimp only at data free
  ipra_rcases data as ⟨res,hx,hd,hc,hf,bits,ab,_⟩
  ipra_rcases free as ⟨_,hp,hq,_,hn,_,_,_,_⟩
  have size := Common.one_le_mul p q (le_trans Common.one_le_two hp.andE₁)
    (le_trans Common.one_le_two hq.andE₁)
  have step := mul_le_mul_left (p*q) (le_trans Common.one_le_two hn.andE₁)
  have bound := le_trans (le_congr (Common.mul_one_right _) (.eqRefl _) step) bits.andE₂
  unfold labelBounds
  exact ipra_and [res,hx,hd,hc,hf,pos,cap,.andI size bound,.andI size (full_level U ab)]

theorem last_rows_iff (L V : PTm 2) (i j z : PTm 1)
    (data : Γ ⊢[PRAAx] selectedFreeData s X t J)
    (cap : Γ ⊢[PRAAx] le U (pw X (num 7))) :
    let f := fullCount (num 18480) X
    let h := two*f
    let w := f*f*(two+two*coefficient s.twist)
    let T := atLevel s.twist X
    let p := firstLevelPrime s X t
    let q := secondLevelPrime s X t
    let N := level s X t J
    let B := (principalFactor s X t).bar
    let D := (extraFactor s X t J).bar
    let b := fullData p q U h B
    let W := pairWitness (.rows threeMarks) L V T.E T.a T.C U h T.scale b w i j z
    let test := fun c => pairTest (.rows threeMarks) L V T.E T.a T.C U h T.scale c w i j z ≐ zero
    Γ ⊢[PRAAx] Fm.iff (test (levelData p q N U h B D))
      (test b ⋏ fixesRows N one (lastRows D U h) h (pairChange L V N (U*h) W i j z) (U*h)) := by
  intro f h w T p q N B D b W test
  unfold selectedFreeData at data
  exact test_additional_rows L V T.scale i j z h (lastRows D U h) data cap
    (metric_weight s.twist X) data.andE₂.andE₂.andE₂.andE₂.andE₁

#print axioms full_label_bounds
#print axioms last_rows_iff

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftLevel
