import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalFullAction
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadTwoLevelEstimate

/-! Supply the full action tests at the weight base of the original
source. Recompute the scale from the two levels and remove the
separate discarded-energy hypothesis. -/

set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 5300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalActionComparison.Full

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalNaturalScale (naturalPoint)
open GaussianRationalMetric (qsub)
open GaussianPositiveRealArithmetic (positive)
open GaussianRationalRightMapRank (rightMap)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open SpreadInducedAction (coisometry stable)
open SpreadMatrixTrace (same)
open SpreadGramError (deviation removed)
open SpreadMatrixCompression (energy)
open SpreadProjectionPairing (orthogonal)
open SpreadOrthogonalProjector (gram)
open SpreadTranslatedTable (translate)
open SpreadTranslatedMoment (budget)
open SpreadRamifiedBudget (accuracy)
open SpreadRamifiedOrbit (count)
open SpreadLevelScale (Level)
open TerminalJoinNearBound (base)

variable {Γ : List (Fm PTm 1)}

theorem six (S : Inputs) (n t : PTm 1)
    (sources : Γ ⊢[PRAAx] source S.leftModulus S.twist ⋏ source S.rightModulus S.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces S t) n) :
    Γ ⊢[PRAAx] le (num 6) (base S n t) := by
  ipra_rcases SpreadWeightLogNear.far_cutoff_guards S n t sources.andE₁ sources.andE₂ large as ⟨hN,hQ,fit⟩
  refine le_trans ?_ (SpreadWeightLogLevel.weight_base_size _ _ hQ hN fit)
  have k : Γ ⊢[PRAAx] le (num 6) (pw two (num 81)) := by
    refine le_trans ?_ (pw_le_pw_exp Common.one_le_two (show Γ ⊢[PRAAx] le (num 3) (num 81) by ipra_le!))
    exact le_congr (.eqRefl _) (pw_numeral 2 3).eqSymm
      (by ipra_le! : Γ ⊢[PRAAx] le (num 6) (num 8))
  have m := pw_one_le (le_trans Common.one_le_two hN) (num 40)
  exact le_congr (Common.mul_one_right _) (.eqRefl _) (Common.mul_le_mul k m)

structure Levels where
  left : Level 1
  right : Level 1
  P : PTm 1
  Q : PTm 1

variable (a : Full)

def scaled (b : PTm 1) : Full :=
  { a with halfError := SpreadLevelScale.halfError b, discarded := SpreadLevelScale.discarded }

def levelTests (b : PTm 1) (s : Levels) :=
  let G := succ a.lastGroup
  let M := a.ambient
  let L := a.dimension
  let d := count a.blocks (succ a.interior) a.factors
  let R := a.compression
  let A := accuracy b
  let Y := translate a.entry M d zero a.datum
  let h := SpreadLevelScale.halfError b
  let D := deviation (gram Y M d) d (A*A) (h+h)
  le one L ⋏ le one a.blocks ⋏ le one a.interior ⋏ le a.factors b ⋏
    le (pw b (num 9)) (succ a.interior) ⋏ coisometry R L M ⋏
    stable a.unitary (gram R L M) G M a.datum ⋏
    SpreadTranslatedUnitary.action a.entry a.perm a.inverse a.unitary G M d a.datum ⋏
    orthogonal s.P M ⋏ orthogonal s.Q M ⋏ same (gram R L M) (rightMap s.P s.Q M M M) M M ⋏
    s.left.tests b d ⋏ s.right.tests b d ⋏
    s.left.residual b d M (removed s.P Y M d) ⋏ s.right.residual b d M (removed s.Q Y M d) ⋏
    positive (qsub (naturalPoint d) (energy D d d)) ⋏ budget a.entry G M d a.datum A A L

theorem of_levels (b : PTm 1) (s : Levels) (hb : Γ ⊢[PRAAx] le (num 6) b)
    (h : Γ ⊢[PRAAx] a.levelTests b s) :
    Γ ⊢[PRAAx] (a.scaled b).tests b := by
  dsimp only [levelTests] at h
  ipra_rcases h as ⟨hl,hc,hz,hf,level,hr,stableR,action,hp,hq,both,lc,rc,lp,rp,small,ref⟩
  have cost := SpreadLevelScale.original a.entry s.left s.right s.P s.Q a.compression
    (succ a.lastGroup) a.dimension a.ambient (count a.blocks (succ a.interior) a.factors)
    a.datum b hb hp hq hr both lc rc lp rp small ref
  exact .andI hl (.andI hc (.andI hz (.andI hf (.andI level (.andI cost.andE₁
    (.andI hr (.andI stableR (.andI action cost.andE₂))))))))

#print axioms six
#print axioms of_levels

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalActionComparison.Full
