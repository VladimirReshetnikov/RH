import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLevelAction
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselTraceLevels

/-! Apply the two uncorrected Gram comparisons to the same
identity translate. Only the two principal matrices enter here.
The local trace argument has already accounted for their cost. -/

set_option autoImplicit false
set_option maxHeartbeats 380000
set_option maxRecDepth 5300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalActionComparison.Full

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
open SpreadSplit.Bessel (paid)

variable {Γ : List (Fm PTm 1)}
variable (a : Full)

def traceTests (b : PTm 1) (P Q B C : PTm 1) :=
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
    orthogonal P M ⋏ orthogonal Q M ⋏ same (gram R L M) (rightMap P Q M M M) M M ⋏
    paid (removed P Y M d) B M d ⋏ paid (removed Q Y M d) C M d ⋏
    positive (qsub (naturalPoint d) (energy D d d)) ⋏ budget a.entry G M d a.datum A A L

theorem levels_of_traces (b : PTm 1) (P Q B C : PTm 1)
    (h : Γ ⊢[PRAAx] a.traceTests b P Q B C) :
    Γ ⊢[PRAAx] a.levelTests b ⟨P,Q⟩ := by
  dsimp only [traceTests] at h
  ipra_rcases h as ⟨hl,hc,hz,hf,level,hr,stableR,action,hp,hq,both,lp,rp,small,ref⟩
  have left := SpreadLevelScale.share_of_approximation (by ipra_ring) lp
  have right := SpreadLevelScale.share_of_approximation (by ipra_ring) rp
  have total := SpreadLevelScale.combined_of_shares P Q _ _ _ left right
  have projections := Prf.andI hp (.andI hq (.andI both (.andI total (.andI small ref))))
  have geometry := Prf.andI hr (.andI stableR (.andI action projections))
  exact .andI hl (.andI hc (.andI hz (.andI hf (.andI level geometry))))

theorem of_traces (b : PTm 1) (P Q B C : PTm 1) (hb : Γ ⊢[PRAAx] le (num 6) b)
    (h : Γ ⊢[PRAAx] a.traceTests b P Q B C) :
    Γ ⊢[PRAAx] (a.scaled b).tests b :=
  a.of_levels b ⟨P,Q⟩ hb (a.levels_of_traces b P Q B C h)

#print axioms levels_of_traces
#print axioms of_traces

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalActionComparison.Full
