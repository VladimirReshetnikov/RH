import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexExceptions
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexFrameRatio
import IPRADerivations.Analysis.Polynomials.Horner.MonicDivision.RationalScalarSplit

/-! # Comparisons for the mixed graph test

The two polynomial quotient identities can be supplied independently.
For families with common coordinates it suffices to compare the smaller
frames. A rational split of the auxiliary scalar makes its quotient
test unnecessary when the resulting columns are locally integral. -/

set_option autoImplicit false
set_option maxHeartbeats 410000
set_option maxRecDepth 9600

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianPolynomialDeterminant (determinant_length)
open GaussianPolynomialMonicCompanion (values_length)
open GaussianRationalMonicProductRemainder (productDecomposition)
open RationalConstantMatrix (buffer)
open RationalDivision (reciprocal)
open RationalMonicExactEmbeddingCap (polynomial)
open RationalMonicScalarRemainderSpecialization (scalarRows)
open RationalPolynomialGaussianEmbedding (coefficients coefficients_length)
open RationalPrimeValuation (nonzero subst_nonzero)
open RationalScalarRows (scaledBuffer split_evaluation)
open SignedGammaWindowSelection.Grid (scalarAt)
open TerminalCorrectedGram (Data)
open TerminalIndexSplit (gramPolynomial width gram_represents paired paired_of_product multiplies)
open TerminalWeightedPair (atInput)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Compare the full crossed determinant polynomials before reduction. -/
def twistEquation (a : Data n) (A B d W : PTm n) :=
  productDecomposition (polynomial a.F a.degree) (gramPolynomial a)
    (scalarRows a.Z a.degree) W (gramPolynomial (twisted a A B d))

theorem twist_modulo (a : Data n) (A B d W w : PTm n)
    (hm : Γ ⊢[PRAAx] le one a.degree) (hw : Γ ⊢[PRAAx] length W ≐ succ w)
    (e : Γ ⊢[PRAAx] twistEquation a A B d W) :
    Γ ⊢[PRAAx] paired a.F (twisted a A B d).D a.D a.Z a.degree :=
  paired_modulo a.F a.degree a.D a.Z (twisted a A B d).D
    (gramPolynomial a) (scalarRows a.Z a.degree) (gramPolynomial (twisted a A B d)) W
    (width a) (pred a.degree) (width a) w hm (determinant_length _ _ _)
    ((values_length _ _ _).eqTrans (Common.pos_of_one_le hm)) (determinant_length _ _ _) hw
    (gram_represents a hm) (trace_residue a.F a.degree a.volume hm)
    (gram_represents (twisted a A B d) hm) e

theorem comparisons_modulo (a : Data n) (d A B X Y W w H u : PTm n)
    (hm : Γ ⊢[PRAAx] le one a.degree) (hw : Γ ⊢[PRAAx] length W ≐ succ w)
    (v : Γ ⊢[PRAAx] twistEquation a A B d W) (hu : Γ ⊢[PRAAx] length H ≐ succ u)
    (g : Γ ⊢[PRAAx] gammaModulo a X Y d H) :
    Γ ⊢[PRAAx] comparisons a d A B X Y :=
  .andI (twist_modulo a A B d W w hm hw v) (gamma_modulo a X Y d H u hm hu g)

/-- The split point c can depend on the prime. The only restriction
on the degree is enough room for the power basis of the field. -/
theorem gamma_split (a : Data n) (d c : PTm n) (hm : Γ ⊢[PRAAx] le one a.degree)
    (hd : Γ ⊢[PRAAx] le a.degree (succ d)) (hc : Γ ⊢[PRAAx] nonzero c) :
    Γ ⊢[PRAAx] paired a.F a.G (residue a.modulus a.degree (buffer c d) d)
      (residue a.modulus a.degree (scaledBuffer a.gamma a.degree (reciprocal c) d) d) a.degree := by
  let X := buffer c d
  let Y := scaledBuffer a.gamma a.degree (reciprocal c) d
  refine paired_of_product a.F a.degree _ _ a.G (coefficients X (succ d)) (coefficients Y (succ d))
    (scalarRows a.G a.degree) d d (pred a.degree) hm (coefficients_length _ _) (coefficients_length _ _)
    ((values_length _ _ _).eqTrans (Common.pos_of_one_le hm)) (representative _ _ _ _ hm)
    (representative _ _ _ _ hm) (trace_residue a.F a.degree a.gamma hm) ?_
  unfold multiplies
  ipra_enter with [hd,hc] using [X,Y,Data.G,subst_nonzero]
  exact split_evaluation _ _ _ _ _ hd hc

namespace Frames

variable (f : Frames) (a : TerminalTraceGram.Data 1) (r : PTm 1)

def mixedData (p x X Y E F : PTm n) : MixedData n where
  d := inst2 (Changes.degree a) p x
  left := inst2 (f.changes a).twistLeft p x
  right := inst2 (f.changes a).twistRight p x
  gammaLeft := X
  gammaRight := Y
  mapLeft := E
  mapRight := F

/-- Only the original coordinate test is shared across the primes.
W certifies the change of frame and H certifies the auxiliary scalars. -/
theorem mixed_checks (p x q W w H u X Y E F Z L : PTm n)
    (hm : Γ ⊢[PRAAx] le one (scalarAt a.degree x))
    (orig : Γ ⊢[PRAAx] f.original a r x)
    (hw : Γ ⊢[PRAAx] length W ≐ succ w) (vol : Γ ⊢[PRAAx] f.equation a r p x W)
    (hu : Γ ⊢[PRAAx] length H ≐ succ u)
    (g : Γ ⊢[PRAAx] gammaModulo (atInput (a.field r) x) X Y (inst2 (Changes.degree a) p x) H)
    (cols : let b := f.mixedData a p x X Y E F
      Γ ⊢[PRAAx] columnTests (atInput (a.field r) x) p q Z L (scalarAt r x)
        b.d b.left b.right X Y E F) :
    Γ ⊢[PRAAx] (f.mixedData a p x X Y E F).checks (atInput (a.field r) x) p q Z L (scalarAt r x) :=
  .andI (Changes.width_at a r p x) (.andI
    (.andI (f.volume_at a r p x hm orig (f.ratio_of_equation a r p x W w hm hw vol))
      (gamma_modulo _ _ _ _ _ _ hm hu g)) cols)

theorem fits (p x : PTm n) (hm : Γ ⊢[PRAAx] le one (scalarAt a.degree x)) :
    Γ ⊢[PRAAx] le (scalarAt a.degree x) (succ (inst2 (Changes.degree a) p x)) := by
  rw [degree_at]
  simp only [width,scalarAt,PTm.subst_add,PTm.subst_pred]
  exact le_congr (Common.pos_of_one_le hm).eqSymm (.eqRefl _)
    (Order.succ_le_succ (le_trans (le_add_right _ _) (le_add_right _ _)))

def splitData (p x c E F : PTm n) :=
  let b := atInput (a.field r) x
  let d := inst2 (Changes.degree a) p x
  f.mixedData a p x (buffer c d) (scaledBuffer b.gamma b.degree (reciprocal c) d) E F

theorem split_checks (p x q W w c E F Z L : PTm n)
    (hm : Γ ⊢[PRAAx] le one (scalarAt a.degree x))
    (orig : Γ ⊢[PRAAx] f.original a r x)
    (hw : Γ ⊢[PRAAx] length W ≐ succ w) (vol : Γ ⊢[PRAAx] f.equation a r p x W)
    (hc : Γ ⊢[PRAAx] nonzero c)
    (cols : let b := f.splitData a r p x c E F
      Γ ⊢[PRAAx] columnTests (atInput (a.field r) x) p q Z L (scalarAt r x)
        b.d b.left b.right b.gammaLeft b.gammaRight E F) :
    Γ ⊢[PRAAx] (f.splitData a r p x c E F).checks (atInput (a.field r) x) p q Z L (scalarAt r x) :=
  .andI (Changes.width_at a r p x) (.andI
    (.andI (f.volume_at a r p x hm orig (f.ratio_of_equation a r p x W w hm hw vol))
      (gamma_split _ _ _ hm (fits a p x hm) hc)) cols)

#print axioms comparisons_modulo
#print axioms mixed_checks
#print axioms split_checks

end Frames

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack
