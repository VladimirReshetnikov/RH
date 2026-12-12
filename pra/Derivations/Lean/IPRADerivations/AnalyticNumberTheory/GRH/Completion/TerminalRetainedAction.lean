import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLevelAction
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselKeptAction

/-! Combine the two split-prime outputs at the actual identity
translate. Commutation of the compression Gram and the total cost
are consequences of the two individual results. -/

set_option autoImplicit false
set_option maxHeartbeats 380000
set_option maxRecDepth 5300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalActionComparison.Full

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianRationalNaturalScale (naturalPoint)
open GaussianRationalMetric (qsub)
open GaussianPositiveRealArithmetic (positive)
open GaussianRationalRightMapRank (rightMap)
open SpreadInducedAction (coisometry)
open SpreadMatrixTrace (same)
open SpreadGramError (deviation)
open SpreadMatrixCompression (energy)
open SpreadOrthogonalProjector (gram)
open SpreadTranslatedTable (translate)
open SpreadTranslatedMoment (budget)
open SpreadRamifiedBudget (accuracy)
open SpreadRamifiedOrbit (count)
open SpreadSplit.Bessel (retainedTests stable_product)

variable {Γ : List (Fm PTm 1)}
variable (a : Full)

theorem levels_of_retained (b P Q : PTm 1) :
    let G := succ a.lastGroup
    let M := a.ambient
    let L := a.dimension
    let d := count a.blocks (succ a.interior) a.factors
    let R := a.compression
    let A := accuracy b
    let Y := translate a.entry M d zero a.datum
    let h := SpreadLevelScale.halfError b
    let D := deviation (gram Y M d) d (A*A) (h+h)
    (Γ ⊢[PRAAx] le one L ⋏ le one a.blocks ⋏ le one a.interior ⋏ le a.factors b ⋏
      le (pw b (num 9)) (succ a.interior)) →
    (Γ ⊢[PRAAx] coisometry R L M) →
    (Γ ⊢[PRAAx] SpreadTranslatedUnitary.action a.entry a.perm a.inverse a.unitary G M d a.datum) →
    (Γ ⊢[PRAAx] retainedTests a.unitary P G M d a.datum Y) →
    (Γ ⊢[PRAAx] retainedTests a.unitary Q G M d a.datum Y) →
    (Γ ⊢[PRAAx] same (gram R L M) (rightMap P Q M M M) M M) →
    (Γ ⊢[PRAAx] positive (qsub (naturalPoint d) (energy D d d))) →
    (Γ ⊢[PRAAx] budget a.entry G M d a.datum A A L) →
    (Γ ⊢[PRAAx] a.levelTests b ⟨P,Q⟩) := by
  intro G M L d R A Y h D sizes hr action l r both small ref
  ipra_rcases sizes as ⟨hl,hc,hz,hf,big⟩
  unfold retainedTests at l r
  ipra_rcases l as ⟨sp,hp,lp⟩
  ipra_rcases r as ⟨sq,hq,rp⟩
  have stable := stable_product _ _ _ _ _ _ _ sp sq both
  have total := SpreadLevelScale.combined_of_shares P Q Y M d lp rp
  have projections := Prf.andI hp (.andI hq (.andI both (.andI total (.andI small ref))))
  have geometry := Prf.andI hr (.andI stable (.andI action projections))
  exact .andI hl (.andI hc (.andI hz (.andI hf (.andI big geometry))))

#print axioms levels_of_retained

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalActionComparison.Full
