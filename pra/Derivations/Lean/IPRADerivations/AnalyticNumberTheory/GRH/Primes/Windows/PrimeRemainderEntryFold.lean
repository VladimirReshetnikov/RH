import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderEntryCoefficient
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.GeometricPrimeCoefficientMass
import IPRADerivations.Analysis.Integration.RiemannSums.GaussianRationalRiemannRefinement

/-! The observation error of the finite prime fold is paid by the
harmonic mass of its original arithmetic coefficients. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderEntryFold

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open GaussianRationalFiniteSum (sum subst_sum)
open GaussianRationalHorner (qmul subst_qmul qzero ofGaussian_represents)
open GaussianRationalMetric (distanceBounded bounded subst_distanceBounded bounded_of_same_denominator)
open GaussianRationalRiemannRefinement (termsDistance subst_termsDistance term_distance_at)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono_same distance_triangle_same)
open GaussianRationalPowerDifference (distance_refl_zero)
open StandardGaussianFiniteFolds (naturalPoint)
open ComplexLogarithmRemainder (code)
open SignedGammaWindowSelection.Grid (scalarAt)
open PrimeRemainderHarmonicBound (SmoothingData logNum)
open PrimeRemainderGeometricHinge (arithmeticCoefficient)
open GeometricPrimeCoefficientMass (coefficient_mass_bound)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def weightedBody (w f : PTm 2) : PTm 2 := qmul (naturalPoint w) f

@[simp] private theorem weighted_body_at (w f : PTm 2) (i x : PTm n) :
    inst2 (weightedBody w f) i x = qmul (naturalPoint (inst2 w i x)) (inst2 f i x) := by
  simp only [weightedBody,inst2,subst_qmul,naturalPoint,GaussianRationalHorner.subst_ofGaussian,ComplexLogarithmRemainder.subst_code,ZT.subst,ZT.ofNat,one,ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero]

private theorem natural_bounded (a : PTm n) :
    Γ ⊢[PRAAx] bounded (naturalPoint a) a one := by
  let z := code (ZT.ofNat a) (ZT.ofNat zero)
  have h : Γ ⊢[PRAAx] ComplexLogarithmRemainder.normSq z ≐ a*a := by
    apply deriveNat
    simp only [z,ComplexLogarithmRemainder.normSq_code,ZT.toZ_ofNat,Q.mk_zero,map_zero,Q.mk_mul,map_mul]
    ring
  exact bounded_of_same_denominator (le_refl one) (ofGaussian_represents z one (le_refl one))
    (le_congr h.eqSymm (.eqRefl _) (le_refl _))

private def prefixLaw (w f g : PTm 2) (N x A D k : PTm n) : Fm PTm n :=
  le k N ⟶ distanceBounded (sum (weightedBody w f) k x) (sum (weightedBody w g) k x)
    (A*ap2 (sumF w) k x) D

ipra_subst prefixLaw [subst_ap2]

private theorem weighted_step (w f g : PTm 2) (N x A D k : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (h : Γ ⊢[PRAAx] termsDistance f g N x x A D)
    (hk : Γ ⊢[PRAAx] lt k N)
    (ih : Γ ⊢[PRAAx] distanceBounded (sum (weightedBody w f) k x)
      (sum (weightedBody w g) k x) (A*ap2 (sumF w) k x) D) :
    Γ ⊢[PRAAx] distanceBounded (sum (weightedBody w f) (succ k) x) (sum (weightedBody w g) (succ k) x)
      (A*ap2 (sumF w) (succ k) x) D := by
  have err := term_distance_at f g N x x A D k h hk
  have row := GaussianRationalRoundedPower.distance_mul_left_one hD
    (natural_bounded (inst2 w k x)) err
  simp only [← weighted_body_at] at row
  have combined := GaussianNameArithmetic.sum_distance _ _ _ _ _ _ _ hD ih row
  refine distance_congr (GaussianRationalFiniteSum.sum_succ _ _ _).eqSymm
    (GaussianRationalFiniteSum.sum_succ _ _ _).eqSymm ?_ (.eqRefl _) combined
  exact (by ipra_ring : Γ ⊢[PRAAx] A*ap2 (sumF w) k x+inst2 w k x*A ≐
    A*(ap2 (sumF w) k x+inst2 w k x)).eqTrans
      (congrMul (.eqRefl _) (sum_succ w k x).eqSymm)

/-- Sum the observation errors against the actual natural weight family. -/
theorem weighted_sum_distance (w f g : PTm 2) (N x A D : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (h : Γ ⊢[PRAAx] termsDistance f g N x x A D) :
    Γ ⊢[PRAAx] distanceBounded (sum (weightedBody w f) N x) (sum (weightedBody w g) N x)
      (A*ap2 (sumF w) N x) D := by
  have ds := Order.shift_one_le hD
  have hs : Γ.map Fm.shift ⊢[PRAAx] termsDistance f g (Syn.shift N) (Syn.shift x) (Syn.shift x)
    (Syn.shift A) (Syn.shift D) := by
    simpa only [Fm.shift,Syn.shift,subst_termsDistance] using h.shift
  have all : Γ ⊢[PRAAx] .all (prefixLaw w f g (Syn.shift N) (Syn.shift x) (Syn.shift A)
      (Syn.shift D) (var 0)) := by
    ipra_qfind (⟨le_QF _ _,le_QF _ _⟩) [subst_prefixLaw]
    · refine .impI (distance_congr (GaussianRationalFiniteSum.sum_zero _ _).eqSymm
        (GaussianRationalFiniteSum.sum_zero _ _).eqSymm ?_ (.eqRefl _)
        (distance_refl_zero qzero D hD.wk))
      exact (mul_zero A).eqSymm.eqTrans (congrMul (.eqRefl _) (sum_zero w x).eqSymm)
    · refine .impI (weighted_step w f g _ _ _ _ _ ds.wk.wk hs.wk.wk Prf.hyp0 ?_)
      exact .impE Prf.hyp1 (le_trans (le_succ_self _) Prf.hyp0)
  have ready : Γ ⊢[PRAAx] prefixLaw w f g N x A D N := by
    simpa only [subst_prefixLaw,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] using all.allE N
  exact .impE ready (le_refl _)

/-- The full fold with the original quadratic-residue and log arithmetic
weight has an error controlled by the harmonic coefficient mass. -/
theorem prime_fold_distance (data : SmoothingData) (f g : PTm 2) (x A D : PTm n)
    (hN : Γ ⊢[PRAAx] le one (scalarAt data.cutoff x))
    (hM : Γ ⊢[PRAAx] le one (scalarAt data.mesh x))
    (hL : Γ ⊢[PRAAx] le (scalarAt data.mesh x*scalarAt data.cutoff x) (scalarAt data.horizon x))
    (hCheb : Γ ⊢[PRAAx] le (scalarAt data.mesh x*pw two (two*(two*scalarAt data.cutoff x)))
      (scalarAt data.horizon x))
    (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] termsDistance f g (succ (scalarAt data.cutoff x)) x x A D) :
    let N := scalarAt data.cutoff x
    let M := scalarAt data.mesh x
    let F := fact (scalarAt data.horizon x)
    let w := arithmeticCoefficient data
    Γ ⊢[PRAAx] distanceBounded (sum (weightedBody w f) (succ N) x) (sum (weightedBody w g) (succ N) x)
      (A*(two*fact N*(logNum M F N+num 4*F))) D := by
  intro N M F w
  exact distance_radius_mono_same hD
    (mul_le_mul_left A (coefficient_mass_bound data x hN hM hL hCheb))
    (weighted_sum_distance w f g (succ N) x A D hD h)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderEntryFold
