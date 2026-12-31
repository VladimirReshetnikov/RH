import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLevelNorm
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryMovingLabelPair
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalGainCofinalPlaces

/-! # A rank-independent supply of ordinary labels

Use the two norm identities once. For each positive rank within
the size budget they give inclusion of the same principal level in
the marked level, with the last block of rows at the third prime. -/

set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 59000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryMovingTrace

open_ipra
open LeanProofs.IPRA.Analysis
open FinalLevelPlaceCount (fullCount)
open PrimeRemainderAdmissibleConductor (conductor)
open RationalDoubleCoset (threeMarks)
open RationalNormRows (levelData subst_levelData factor_level)
open TerminalGainCofinalPlaces (subst_conductor)
open Totient (phi)

variable {r : ℕ}

def rankData (d X p q n A B C D : PTm r) :=
  let h := two*fullCount (num 18480) X
  rem d (num 18480) ≐ num 9239 ⋏ le (num 62501) X ⋏ le d X ⋏
  le one (conductor (num 18480) X) ⋏ le (fullCount (num 18480) X) (pw X (num 12)) ⋏
  (le one (p*q*n) ⋏ le (p*q*n) (pw two (pw X (num 3)))) ⋏
  RationalNormRows.pair A B h (p*q) ⋏ RationalNormRows.pair C D h n

ipra_subst rankData [RationalNormRows.subst_pair,fullCount,phi,subst_conductor,rem,pw,subst_ap2]

def rankRows (X p q n U B D : PTm r) :=
  levelData p q n U (two*fullCount (num 18480) X) B D

ipra_subst rankRows [subst_levelData,fullCount,phi,subst_conductor]

theorem rank_bounds {Γ : List (Fm PTm 1)} {d X p q n A B C D U : PTm 1}
    (s : Γ ⊢[PRAAx] rankData d X p q n A B C D)
    (pos : Γ ⊢[PRAAx] le one U) (cap : Γ ⊢[PRAAx] le U (pw X (num 7))) :
    Γ ⊢[PRAAx] labelBounds (.rows threeMarks) d X U (p*q*n) (rankRows X p q n U B D) := by
  unfold rankData at s
  dsimp only at s
  ipra_rcases s as ⟨res,hx,hd,hp,hf,bits,ab,cd⟩
  unfold labelBounds
  exact ipra_and [res,hx,hd,hp,hf,pos,cap,bits,.andI bits.andE₁ (factor_level pos ab cd)]

#print axioms subst_rankData
#print axioms subst_rankRows
#print axioms rank_bounds

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryMovingTrace
