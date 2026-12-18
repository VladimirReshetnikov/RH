import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleRatios
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexTables
import IPRADerivations.Analysis.Polynomials.Evaluation.RationalCoefficientEvaluation

/-! # Input tests for the two ratios

The scalar inputs can be certified at unrelated evaluation points.
For a ratio of Gram determinants the two frames can use different
root meshes, labels and lower bounds. -/

set_option autoImplicit false
set_option maxHeartbeats 220000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (append)
open GaussianRationalHorner (qzero)
open RationalCoefficientSearch (index selected_of_evaluation)
open TerminalCrossScalar (rows shaped)
open TerminalGeneratorReadback (value)
open TerminalIndexSplit (changed)
open TerminalLatticeCyclic (normalized)
open TerminalQuotientKernel (zeroAt)

section
variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem ratio_of_values (A B m x y : PTm n) (ha : Γ ⊢[PRAAx] neg (value A m x ≐ qzero))
    (hb : Γ ⊢[PRAAx] neg (value B m y ≐ qzero)) :
    Γ ⊢[PRAAx] liveRatio (rows (normalized A m) m) (rows (normalized B m) m) m :=
  .andI (shaped _ _) (.andI (shaped _ _)
    (.andI (coefficient_detects A m (index A m) (selected_of_evaluation ha))
      (coefficient_detects B m (index B m) (selected_of_evaluation hb))))

theorem ratio_of_gram_floors (f : TerminalCorrectedGram.Data n) (P Q T U H S i K R j : PTm n)
    (hm : Γ ⊢[PRAAx] le one f.degree)
    (num : Γ ⊢[PRAAx] floorTest (changed f P Q) H S i)
    (den : Γ ⊢[PRAAx] floorTest (changed f T U) K R j) :
    Γ ⊢[PRAAx] liveRatio (changed f P Q).D (changed f T U).D f.degree := by
  let a := changed f P Q
  let b := changed f T U
  have sa := (TerminalCrossScalar.ready a.modulus a.degree a.pairing a.columnCount (a.entryDegree+a.entryDegree) hm).andE₂.andE₂
  have sb := (TerminalCrossScalar.ready b.modulus b.degree b.pairing b.columnCount (b.entryDegree+b.entryDegree) hm).andE₂.andE₂
  exact .andI sa (.andI sb (.andI (value_detects _ _ _ (gram_nonzero a H S i hm num))
    (value_detects _ _ _ (gram_nonzero b K R j hm den))))

end

theorem ratio_nonzero {Γ : List (Fm PTm 1)} (a : TerminalTraceGram.Data 1)
    (L A B X Y tail r : PTm 1) (h : Γ ⊢[PRAAx] fieldInput a L r)
    (g : Γ ⊢[PRAAx] monus a.columns r ≐ zero ⋎ liveRatio A B a.degree)
    (z : Γ ⊢[PRAAx] liveRatio X Y a.degree) :
    let f := fixed (ratioData a L) (append (ratioList a L A B X Y) tail) r
    Γ ⊢[PRAAx] (monus a.columns r ≐ zero ⋎ neg (zeroAt f.G a.degree)) ⋏ neg (zeroAt f.Z a.degree) := by
  have hz := ratio_factors a L A B X Y tail r h g z
  refine .andI ?_ hz.andE₂.andE₂
  ipra_cases hz.andE₁ as [empty,active]
  · exact .orI₁ empty
  · exact .orI₂ active.andE₂

#print axioms ratio_of_values
#print axioms ratio_of_gram_floors
#print axioms ratio_nonzero

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
