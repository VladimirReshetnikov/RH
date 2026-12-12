import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLevelAction
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadClassProgram

/-! Use the product of the two residue groups for the character
calculation. Its size and the length of the translate list need
not agree. The levels use the same column count as the full action. -/

set_option autoImplicit false
set_option maxHeartbeats 630000
set_option maxRecDepth 5500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalResidueAction

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalNaturalScale (naturalPoint)
open GaussianRationalMetric (qsub)
open GaussianPositiveRealArithmetic (positive)
open GaussianRationalRightMapRank (rightMap)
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
open TerminalActionComparison (Full)

structure Data where
  full : Full
  characters : SpreadClassMass.Program 1
  P : PTm 1
  Q : PTm 1

namespace Data

variable {Γ : List (Fm PTm 1)} (a : Data)

def levels : Full.Levels := ⟨a.P,a.Q⟩

def checks (b : PTm 1) :=
  let f := a.full
  let G := succ f.lastGroup
  let M := f.ambient
  let L := f.dimension
  let d := count f.blocks (succ f.interior) f.factors
  let R := f.compression
  let A := accuracy b
  let Y := translate f.entry M d zero f.datum
  let h := SpreadLevelScale.halfError b
  let D := deviation (gram Y M d) d (A*A) (h+h)
  le one L ⋏ le one f.blocks ⋏ le one f.interior ⋏ le f.factors b ⋏
    le (pw b (num 9)) (succ f.interior) ⋏ coisometry R L M ⋏
    stable f.unitary (gram R L M) G M f.datum ⋏
    SpreadTranslatedUnitary.action f.entry f.perm f.inverse f.unitary G M d f.datum ⋏
    orthogonal a.P M ⋏ orthogonal a.Q M ⋏ same (gram R L M) (rightMap a.P a.Q M M M) M M ⋏
    a.characters.checks b d ⋏
    (a.characters.left.level a.characters.size).residual b d M (removed a.P Y M d) ⋏
    (a.characters.right.level a.characters.size).residual b d M (removed a.Q Y M d) ⋏
    positive (qsub (naturalPoint d) (energy D d d)) ⋏ budget f.entry G M d f.datum A A L

theorem level_tests (b : PTm 1) (h : Γ ⊢[PRAAx] a.checks b) :
    Γ ⊢[PRAAx] a.full.levelTests b a.levels := by
  dsimp only [checks] at h
  ipra_rcases h as ⟨hl,hc,hz,hf,level,hr,stableR,action,hp,hq,both,classes,lp,rp,small,ref⟩
  have tests := a.characters.level_tests b _ classes
  have left := SpreadLevelScale.Level.share_of_tests _ _ _ _ _ tests.andE₁ lp
  have right := SpreadLevelScale.Level.share_of_tests _ _ _ _ _ tests.andE₂ rp
  have total := SpreadLevelScale.combined_of_shares a.P a.Q _ _ _ left right
  have projections := Prf.andI hp (.andI hq (.andI both (.andI total (.andI small ref))))
  have geometry := Prf.andI hr (.andI stableR (.andI action projections))
  exact .andI hl (.andI hc (.andI hz (.andI hf (.andI level geometry))))

#print axioms level_tests

end Data
end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalResidueAction
