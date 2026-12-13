import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSourceSum
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSourceTerms

/-! An output polynomial need only match the determinant network on a
finite grid. This recovers any canonical coefficient, including indices beyond its degree. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSource

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open MinorAxis (directions subst_directions setup subst_setup)
open MinorSite (subst_valid)
open GaussianRationalHorner (canonical evaluate subst_evaluate)
open GaussianRationalFiniteGridIdentity (gridPoint subst_gridPoint)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianRationalLowCoefficientConvolution (exponentCoefficient subst_exponentCoefficient)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def matchesGrid (T D Z Q b P H : PTm n) := Fm.all
  (lt (var 0) (Syn.shift (succ H)) ⟶
    evaluate (Syn.shift P) (gridPoint (var 0)) ≐
      directions (sample (Syn.shift T) (Syn.shift Q) (Syn.shift b) (gridPoint (var 0)))
        (Syn.shift D) (Syn.shift Z) (Syn.shift Q))
ipra_subst matchesGrid [Syn.subst_shift,Syn.shift_subst]

theorem sample_grid (T D Z Q b P H : PTm n) (h : Γ ⊢[PRAAx] setup T D Q)
    (ok : Γ ⊢[PRAAx] MinorSite.valid D Q)
    (test : Γ ⊢[PRAAx] matchesGrid T D Z Q b P H) :
    Γ ⊢[PRAAx] ImageReadout.onGrid weights (family T D Q) b (width D Q)
      (context T D Z Q) (words D Q) P H := by
  unfold ImageReadout.onGrid
  ipra_enter [hs] with [h,ok] using [subst_setup,subst_valid,subst_context,subst_width,
    subst_words,subst_family]
  exact (test.allOpen.wk.impE hs).eqTrans (direction_sum _ _ _ _ _ _ h ok)

def horizon (T D Q b L e : PTm n) :=
  ImageReadout.limit (family T D Q) b (width D Q) (words D Q) L e
ipra_subst horizon [ImageReadout.subst_limit]

def coefficients (T D Z Q b e : PTm n) :=
  GaussianRationalFiniteSum.sum (ImageReadout.terms weights) (words D Q)
    (pairT e (parameters T D Z Q b))
ipra_subst coefficients [GaussianRationalFiniteSum.subst_sum]

theorem exact_coefficient (T D Z Q b P L e : PTm n) (h : Γ ⊢[PRAAx] setup T D Q)
    (ok : Γ ⊢[PRAAx] MinorSite.valid D Q) (len : Γ ⊢[PRAAx] length P ≐ succ L)
    (canon : Γ ⊢[PRAAx] canonical (exponentCoefficient P L e))
    (test : Γ ⊢[PRAAx] matchesGrid T D Z Q b P (horizon T D Q b L e)) :
    Γ ⊢[PRAAx] exponentCoefficient P L e ≐ coefficients T D Z Q b e :=
  ImageReadout.exact_coefficient weights _ _ _ _ _ _ _ _ len canon
    (sample_grid T D Z Q b P _ h ok test)

#print axioms sample_grid
#print axioms exact_coefficient

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSource
