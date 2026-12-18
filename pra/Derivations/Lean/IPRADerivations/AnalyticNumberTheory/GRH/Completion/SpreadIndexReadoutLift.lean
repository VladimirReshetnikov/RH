import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBasisIntegralLift
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexGeneratedLift

/-! # A common integer map supplies the local lift at every prime

It suffices to compare the normalized source with the map on the
selected columns. The same comparison works before constructing the
regular span, with the normalization already included. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex.LocalLift

open_ipra
open LeanProofs.IPRA.Analysis
open RationalDivision (reciprocal subst_reciprocal)
open RationalIntegralBlocks (integerRect subst_integerRect)
open RationalLocalInversion (scaleMat subst_scaleMat)
open SpreadColumnBasis (unitClasses unitFactors subst_unitClasses subst_unitFactors
  sourceConditions subst_sourceConditions sourceBase subst_sourceBase source_room short_units
  readoutRows subst_readoutRows basisLift subst_basisLift fillingPartners determinantPartners
  inputs_of_short_list lift_checks)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {S q c k f h a z B s Z E b m : PTm n}

def fromReadout (I : Index n) (S q c k f B s : PTm n) : LocalLift (n+1) :=
  let C := fillingPartners (Syn.shift S) (Syn.shift q) (Syn.shift c)
    (unitClasses (Syn.shift S) (Syn.shift q) (Syn.shift B)) (Syn.shift B)
  let Q := determinantPartners (unitFactors (Syn.shift k) (Syn.shift f) (Syn.shift B))
    (Syn.shift k) (Syn.shift f) (Syn.shift B)
  ⟨C, Q, identityLevel I.shift (Syn.shift s), identityAugmentation (Syn.shift s)⟩

theorem raw_of_readout (I : Index n) (steps : Γ ⊢[PRAAx] le one (I.steps*I.b))
    (data : Γ ⊢[PRAAx] sourceConditions S q c k f h a z B s)
    (ie : Γ ⊢[PRAAx] integerRect E m (readoutRows S q c f z B))
    (eq : Γ ⊢[PRAAx] basisLift S q c k f z B s (scaleMat (reciprocal b) Z m s) E m) :
    Γ ⊢[PRAAx] (fromReadout I S q c k f B s).rawTests I S q c (unitClasses S q B)
      (unitFactors k f B) k f (sourceBase k f h) z B b Z m s := by
  have base : Γ ⊢[PRAAx] le one (sourceBase k f h) := by
    unfold sourceConditions at data
    ipra_rcases data as ⟨hc,ht,hk,hf,hh,rows,boxes,_⟩
    exact (source_room hc ht hk hf hh rows boxes).andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
  dsimp only [rawTests,fromReadout]
  ipra_enter [hp] with [base,steps,data,ie,eq] using [subst_sourceConditions,subst_integerRect,
    subst_readoutRows,subst_basisLift,subst_sourceBase,subst_unitClasses,subst_unitFactors,
    subst_scaleMat,subst_reciprocal]
  exact .andI (inputs_of_short_list hp (short_units _ _ _ _ _ _ base))
    (lift_checks I.shift hp steps data ie eq)

#print axioms raw_of_readout

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex.LocalLift
