import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleCeiling

/-! Raise the four rational rates to the field degree to give
the numerator and denominator in the product formula. The upper norm test already
pays this bound exactly. -/

set_option autoImplicit false
set_option maxHeartbeats 460000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCharacteristicDeterminantRootReceiver (root_product_bounds_of_determinant)
open GaussianCharacteristicDeterminantProduct (rootProductBounds)
open GaussianRationalMetric (bounded)
open RationalGaussianEmbedding (embed)
open GaussianRationalReciprocal (bound_congr)
open RationalMonicScalarNorm (embeddedMatrix norm_embedding)
open TerminalGramProducer (Rates)

variable {Γ : List (Fm PTm 1)}

theorem denominator_positive (z : Rates) (k r : PTm 1) (pos : Γ ⊢[PRAAx] z.positive) :
    Γ ⊢[PRAAx] le one (z.denominator k r) :=
  Common.one_le_mul _ _ (Common.one_le_mul _ _ (z.gram_positive k r pos)
    (pw_one_le pos.andE₂.andE₂.andE₁ _)) pos.andE₂.andE₂.andE₂

theorem bounded_at_rates (f : TerminalCorrectedGram.Data 1) (r : PTm 1) (z : Rates)
    (hm : Γ ⊢[PRAAx] le one f.degree) (pos : Γ ⊢[PRAAx] z.positive) (n : Γ ⊢[PRAAx] f.norms r z) :
    Γ ⊢[PRAAx] bounded (embed (f.q r)) (pw (z.numerator f.columnCount r) f.degree)
      (pw (z.denominator f.columnCount r) f.degree) := by
  let k := f.columnCount
  have hv := denominator_positive z k r pos
  exact f.separate r (z.numerator k r) (z.denominator k r) (z.gramNum k r) (z.gramDen k r)
    z.gammaNum z.gammaDen z.volumeNum z.volumeDen hm hv (z.gram_positive _ _ pos)
    pos.andE₂.andE₂.andE₁ pos.andE₂.andE₂.andE₂ n.andE₁ n.andE₂.andE₁ n.andE₂.andE₂ (le_refl _)

theorem roots_at_rates (f : TerminalCorrectedGram.Data 1) (r : PTm 1) (z : Rates)
    (hm : Γ ⊢[PRAAx] le one f.degree) (pos : Γ ⊢[PRAAx] z.positive) (n : Γ ⊢[PRAAx] f.norms r z) :
    let k := f.columnCount
    Γ ⊢[PRAAx] rootProductBounds (embeddedMatrix f.F (f.H r) f.degree) f.degree
      (pw (z.numerator k r) f.degree) (pw (z.denominator k r) f.degree) one := by
  intro k
  have hv := denominator_positive z k r pos
  have cap := bounded_at_rates f r z hm pos n
  exact root_product_bounds_of_determinant _ _ _ _ hm (pw_one_le hv f.degree)
    (bound_congr (norm_embedding f.F (f.H r) f.degree) (.eqRefl _) (.eqRefl _) cap)

#print axioms denominator_positive
#print axioms bounded_at_rates
#print axioms roots_at_rates

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
