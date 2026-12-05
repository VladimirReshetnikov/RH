import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.SignedGammaGeometricAmplitudeBound
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.SignedGammaMomentJetComparison
import IPRADerivations.Analysis.Names.Order.GaussianFastValueCut

/-! The same fine mesh compares the actual signed integer gamma moment
with the signed local Taylor coefficient. Both unsigned columns have
the original horizon and the exact rational geometric normalization. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SignedGammaLiteralMomentJetComparison

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open SignedGammaWindowSelection (Grid)
open SignedGammaGeometricWeights (geometricGrid)
open SignedGammaMomentBudget (componentMoment)
open SignedGammaGeometricDifferences (samples)
open SignedGammaLiteralMomentReadback (amplitudeBody geometric_component_readback)
open SignedGammaGeometricAmplitudeBound (amplitudeCap geometric_amplitude_bounded sourceBound)
open SignedGammaMomentJetComparison (fine_step_moment_against_coefficient momentError scaledMoment)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianFastValueCut (distance_difference_same)
open GaussianPolynomialForwardDifferenceGridError (rowBound)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalHorner (qmul qzero)
open GaussianRationalLowerBounds (lower)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalNaturalScale (natScale natScale_sub)
open GaussianRationalQuotientPerturbation (quotient)
open GaussianRationalReciprocal (power qone)
open GaussianRationalRoundedPower (multiplication_difference)
open GaussianRationalSyntheticDivision (qmul_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The literal geometric samples and the Taylor chart are compared at
the same K+1 fine nodes with the order-K remainder allowance. -/
def componentRows (grid : Grid) (horizon : PTm 1) (f : PTm 2)
    (p C h Q E : PTm n) : Fm PTm n :=
  let x := fstT p
  let N := Grid.scalarAt horizon x
  let K := Grid.scalarAt grid.order x
  let V := samples (amplitudeBody (geometricGrid grid horizon) f) p N (succ K) zero
  rowBound V (GaussianPolynomialForwardDifferenceGrid.samples C (succ K) qzero h) (succ K) E (pw Q (succ K))

/-- The integer source cap enters the scaled moment error at its actual
geometric amplitude. Each local chart error keeps its own numerator. -/
def componentError (grid : Grid) (horizon : PTm 1) (x L U A E : PTm n) : PTm n :=
  let N := Grid.scalarAt horizon x
  let K := Grid.scalarAt grid.order x
  momentError N K L (amplitudeCap grid horizon x U) A+pw two K*E

theorem component_against_coefficient (grid : Grid) (horizon : PTm 1) (f : PTm 2)
    (p C h Q L U A D E : PTm n)
    (hQ : Γ ⊢[PRAAx] le one Q) (hD : Γ ⊢[PRAAx] le one D)
    (hu : Γ ⊢[PRAAx] bounded (sndT p) one one)
    (hd : Γ ⊢[PRAAx] lower (qsub (sndT p) qone) one D)
    (hh : Γ ⊢[PRAAx] GaussianNameReciprocal.lower h Q)
    (hstep : Γ ⊢[PRAAx] distanceBounded (sndT p) qone A Q)
    (hsmall : Γ ⊢[PRAAx] le (Grid.scalarAt horizon (fstT p)*A) Q)
    (hL : Γ ⊢[PRAAx] bounded (quotient (qsub (sndT p) qone) h) L one)
    (hsource : Γ ⊢[PRAAx] sourceBound f (Grid.scalarAt horizon (fstT p)) (fstT p) U)
    (hC : Γ ⊢[PRAAx] length C ≐ succ (Grid.scalarAt grid.order (fstT p)))
    (hrows : Γ ⊢[PRAAx] componentRows grid horizon f p C h Q E) :
    let x := fstT p
    let N := Grid.scalarAt horizon x
    let K := Grid.scalarAt grid.order x
    Γ ⊢[PRAAx] distanceBounded
      (qmul (power (quotient (qsub (sndT p) qone) h) K)
        (radiusPoint (componentMoment (geometricGrid grid horizon) f N x) one))
      (natScale (fact K) (entry C zero)) (componentError grid horizon x L U A E) Q := by
  intro x N K
  let g := geometricGrid grid horizon
  let F := amplitudeBody g f
  let W := amplitudeCap grid horizon x U
  let R := power (quotient (qsub (sndT p) qone) h) K
  have bound := geometric_amplitude_bounded grid horizon f x U hsource
  have comparison := fine_step_moment_against_coefficient F p N K C h Q L W A D E
    hQ hD hu hd hh hstep hsmall hL bound hC hrows
  have read : Γ ⊢[PRAAx] scaledMoment F p N K h ≐
      qmul R (radiusPoint (componentMoment g f N x) one) :=
    qmul_congr (.eqRefl R) (geometric_component_readback grid horizon f p)
  exact distance_congr read (.eqRefl _) (.eqRefl _) (.eqRefl _) comparison

/-- Subtract the two original unsigned columns and the corresponding
Taylor coefficients. The common step quotient is preserved symbolically. -/
theorem signed_against_coefficient (grid : Grid) (horizon : PTm 1) (fpos fneg : PTm 2)
    (p Cpos Cneg h Q L Upos Uneg A D Epos Eneg : PTm n)
    (hQ : Γ ⊢[PRAAx] le one Q) (hD : Γ ⊢[PRAAx] le one D)
    (hu : Γ ⊢[PRAAx] bounded (sndT p) one one)
    (hd : Γ ⊢[PRAAx] lower (qsub (sndT p) qone) one D)
    (hh : Γ ⊢[PRAAx] GaussianNameReciprocal.lower h Q)
    (hstep : Γ ⊢[PRAAx] distanceBounded (sndT p) qone A Q)
    (hsmall : Γ ⊢[PRAAx] le (Grid.scalarAt horizon (fstT p)*A) Q)
    (hL : Γ ⊢[PRAAx] bounded (quotient (qsub (sndT p) qone) h) L one)
    (hpos : Γ ⊢[PRAAx] sourceBound fpos (Grid.scalarAt horizon (fstT p)) (fstT p) Upos)
    (hneg : Γ ⊢[PRAAx] sourceBound fneg (Grid.scalarAt horizon (fstT p)) (fstT p) Uneg)
    (hCpos : Γ ⊢[PRAAx] length Cpos ≐ succ (Grid.scalarAt grid.order (fstT p)))
    (hCneg : Γ ⊢[PRAAx] length Cneg ≐ succ (Grid.scalarAt grid.order (fstT p)))
    (hrowsPos : Γ ⊢[PRAAx] componentRows grid horizon fpos p Cpos h Q Epos)
    (hrowsNeg : Γ ⊢[PRAAx] componentRows grid horizon fneg p Cneg h Q Eneg) :
    let x := fstT p
    let g := geometricGrid grid horizon
    let N := Grid.scalarAt horizon x
    let K := Grid.scalarAt grid.order x
    Γ ⊢[PRAAx] distanceBounded
      (qmul (power (quotient (qsub (sndT p) qone) h) K)
        (qsub (radiusPoint (componentMoment g fpos N x) one)
          (radiusPoint (componentMoment g fneg N x) one)))
      (natScale (fact K) (qsub (entry Cpos zero) (entry Cneg zero)))
      (componentError grid horizon x L Upos A Epos+componentError grid horizon x L Uneg A Eneg) Q := by
  intro x g N K
  let R := power (quotient (qsub (sndT p) qone) h) K
  let Mpos := radiusPoint (componentMoment g fpos N x) one
  let Mneg := radiusPoint (componentMoment g fneg N x) one
  let Vpos := entry Cpos zero
  let Vneg := entry Cneg zero
  have pos := component_against_coefficient grid horizon fpos p Cpos h Q L Upos A D Epos
    hQ hD hu hd hh hstep hsmall hL hpos hCpos hrowsPos
  have neg := component_against_coefficient grid horizon fneg p Cneg h Q L Uneg A D Eneg
    hQ hD hu hd hh hstep hsmall hL hneg hCneg hrowsNeg
  have diff := distance_difference_same (qmul R Mpos) (qmul R Mneg)
    (natScale (fact K) Vpos) (natScale (fact K) Vneg)
    (componentError grid horizon x L Upos A Epos) (componentError grid horizon x L Uneg A Eneg) Q hQ pos neg
  exact distance_congr (multiplication_difference R Mpos Mneg) (natScale_sub (fact K) Vpos Vneg)
    (.eqRefl _) (.eqRefl _) diff

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SignedGammaLiteralMomentJetComparison
