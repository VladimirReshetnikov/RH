import IPRADerivations.AnalyticNumberTheory.GRH.Euler.Reciprocal.PrincipalWeightedDyadicRows
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.GaussianDyadicPrefixBounds

/-! Uniform upper bound on the finite, unit-filtered principal Dirichlet
head at Re(s)=1+1/b. The bound applies to every height and every cutoff. -/

set_option autoImplicit false
namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRawPrefixUpper

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA (shiftBody)
open GaussianCoefficientNameBounds (bounded_radius_mono_one)
open GaussianDyadicPrefixBounds (any_pair_linear capLinear)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalFiniteSum (sum sum_canonical)
open GaussianRationalHorner (qzero)
open GaussianRationalMetric (bounded qsub distanceBounded)
open GaussianRationalReconstruction (qsub_zero_right)
open GaussianRationalReciprocal (bound_congr)
open PrincipalSampledReciprocal (data)
open PrincipalWeightedDyadicRows (factor bounds raw_prefix)
open PrincipalTaylorCommonRowError (rawHead)
open RawCharacterDyadicRate (gap)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem head (q M K p a b tpos tneg den R : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hp : Γ ⊢[PRAAx] le (num 7) p) (hb : Γ ⊢[PRAAx] le one b) (hd : Γ ⊢[PRAAx] le one den)
    (hr : Γ ⊢[PRAAx] le one R) (hg : Γ ⊢[PRAAx] gap R a b) :
    Γ ⊢[PRAAx] bounded (rawHead M q K p a b tpos tneg den) (two*capLinear two R) one := by
  let w := shiftBody (factor none)
  let x := pairT one (data q K p a b tpos tneg den)
  let V := sum w M x
  have rows := bounds none q K p a b tpos tneg den one R hp hb hg hd
  have dist : Γ ⊢[PRAAx] distanceBounded V qzero (two*capLinear two R) one :=
    distance_congr (.eqRefl _) (GaussianRationalFiniteSum.sum_zero w x) (.eqRefl _) (.eqRefl _) (any_pair_linear w x R two M zero hr rows)
  have eq := (qsub_zero_right V (sum_canonical w M x)).eqTrans (raw_prefix q K p a b tpos tneg den one M hq)
  exact bound_congr eq (.eqRefl _) (.eqRefl _) dist

/-- On the varying line Re(s)=(b+1)/b the entire head has norm at most
12b, including at the original real-axis sample and the empty prefix. -/
theorem varying (q M K p b tpos tneg den : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hp : Γ ⊢[PRAAx] le (num 7) p) (hb : Γ ⊢[PRAAx] le one b) (hd : Γ ⊢[PRAAx] le one den) :
    Γ ⊢[PRAAx] bounded (rawHead M q K p (b+one) b tpos tneg den) (num 12*b) one := by
  have gap' : Γ ⊢[PRAAx] gap b (b+one) b := .andI (le_add_right _ _) (le_of_eq_add (d := zero) (by ipra_ring))
  refine bounded_radius_mono_one ?_ (head q M K p (b+one) b tpos tneg den b hq hp hb hd hb gap')
  unfold capLinear
  ipra_le 4*sl hb

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRawPrefixUpper
