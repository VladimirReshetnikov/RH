import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianRealMagnitude
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourMellinSlacks
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.FarRightLinks

/-! Use the absolute value of the signed Mellin weight itself as
the real share. Every row is nonnegative, with no hypothesis on
the size of the prime remainder or on the position of the node. -/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourRealShares

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit_positive)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianPositiveExponentialTermBound (actual_positive_fraction)
open GaussianPositiveRealArithmetic (positive positive_congr positiveTerms)
open GaussianRationalHorner (canonical qadd ofGaussian_canonical)
open GaussianRationalInvertibleNorm (qmul_roundtrip)
open GaussianRationalMetric (qsub qsub_canonical bounded)
open GaussianRationalReciprocal (reciprocal reciprocal_canonical)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalTravelScaling (inverse_radius)
open GaussianReciprocalHorner (qmul_one_right)
open PrimeRemainderDyadicLaplaceLogNode (log_positive)
open PrimeRemainderDyadicLaplaceQuadrature (Grid nodeDen)
open PrimeRemainderMellinPrimeRows (normalizedPrefix source_mass_positive)
open PrimeRemainderPositiveLaplaceExponentialRepresentative (sample_positive)
open RHContourMellinSlacks (slacks)
open RHContourMellinWindow (weight weightBody weight_at data subst_data subst_weight subst_nodeDen)
open GaussianRealMagnitude (magnitude subst_magnitude nonnegative unchanged)
open RationalGaussianEmbedding (axis axis_congr axis_negative axis_add axis_multiply subst_axis)
open StandardGaussianFiniteFolds (naturalPoint)
open WindowBridgeSum (prefix_body_at)
open WindowBridgeNode (prefixShare)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem natural_reciprocal (c : PTm n) :
    Γ ⊢[PRAAx] reciprocal (naturalPoint (succ c)) ≐ radiusPoint one (succ c) := by
  let a := radiusPoint one (succ c)
  let b := naturalPoint (succ c)
  have hc := Common.one_le_succ (Γ := Γ) c
  exact (((qmul_one_right a (ofGaussian_canonical _ _ hc)).eqSymm.eqTrans
    (qmul_congr (.eqRefl _) (FarRightLinks.natural_inverse c).eqSymm)).eqTrans
      (qmul_roundtrip a b _ (inverse_radius _ _ hc (le_refl one)) (reciprocal_canonical b))).eqSymm

theorem natural_factor (c : PTm n) :
    Γ ⊢[PRAAx] axis (reciprocal (naturalPoint (succ c))) :=
  axis_congr (natural_reciprocal c).eqSymm
    (actual_positive_fraction _ _ (Common.one_le_succ c)).andE₁

variable (g : Grid)

theorem real (i x p C E K κ f : PTm n) (hK : Γ ⊢[PRAAx] axis K)
    (hκ : Γ ⊢[PRAAx] axis κ) (hf : Γ ⊢[PRAAx] axis (reciprocal f)) :
    Γ ⊢[PRAAx] axis (weight g i x p C E K κ f) := by
  have hb : Γ ⊢[PRAAx] le one (nodeDen g x) := unit_positive _
  have ha := le_trans hb (le_add_right _ (SignedGammaWindowSelection.Grid.scalarAt g.offset x+i))
  unfold weight
  rw [prefix_body_at]
  refine axis_add _ _ (axis_multiply _ _ (actual_positive_fraction _ _ hb).andE₁
    (axis_add _ _ (axis_add _ _ (axis_multiply _ _ hK (sample_positive _ _ _ _ _).andE₁)
      (axis_multiply _ _ hf (log_positive _ _ _ _).andE₁)) hκ)) (axis_negative _ ?_)
  unfold prefixShare normalizedPrefix
  exact (actual_positive_fraction _ _
    (Common.one_le_mul _ _ (Common.one_le_mul _ _ (source_mass_positive _ _) ha) hb)).andE₁

def shares : PTm 2 := magnitude (weightBody g)

private theorem congr {w v : PTm n} (h : Γ ⊢[PRAAx] w ≐ v) :
    Γ ⊢[PRAAx] magnitude w ≐ magnitude v := by ipra_rw [h]

theorem read (i x p C E K κ f : PTm n) :
    Γ ⊢[PRAAx] inst2 (shares g) i (data x p C E K κ f) ≐ magnitude (weight g i x p C E K κ f) := by
  unfold shares inst2
  rw [subst_magnitude]
  exact congr (weight_at g i x p C E K κ f)

theorem on_tail (i x p C E K κ f : PTm n)
    (h : Γ ⊢[PRAAx] positive (weight g i x p C E K κ f)) :
    Γ ⊢[PRAAx] inst2 (shares g) i (data x p C E K κ f) ≐ weight g i x p C E K κ f :=
  (read g i x p C E K κ f).eqTrans (unchanged _ h)

theorem signs (N x p C E K κ f : PTm n) (hK : Γ ⊢[PRAAx] axis K)
    (hκ : Γ ⊢[PRAAx] axis κ) (hf : Γ ⊢[PRAAx] axis (reciprocal f)) :
    Γ ⊢[PRAAx] positiveTerms (shares g) N (data x p C E K κ f) := by
  unfold positiveTerms
  ipra_enter [_hi] with [hK,hκ,hf] using [subst_data,subst_axis]
  exact positive_congr (read g (var 0) _ _ _ _ _ _ _).eqSymm
    (nonnegative _ (real g (var 0) _ _ _ _ _ _ _ hK hκ hf))

def rows (N x p C E K κ f R : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶
    bounded (weight g (var 0) (Syn.shift x) (Syn.shift p) (Syn.shift C) (Syn.shift E)
      (Syn.shift K) (Syn.shift κ) (Syn.shift f)) (Syn.shift R) (nodeDen g (Syn.shift x)))

ipra_subst rows [Syn.shift_subst,Syn.subst_shift,subst_weight,subst_nodeDen]

private theorem compare_row (r w R b : PTm n) (e : Γ ⊢[PRAAx] r ≐ magnitude w)
    (hb : Γ ⊢[PRAAx] le one b) (hw : Γ ⊢[PRAAx] axis w) (cw : Γ ⊢[PRAAx] canonical w)
    (bound : Γ ⊢[PRAAx] bounded w R b) :
    Γ ⊢[PRAAx] positive r ⋏ canonical r ⋏ bounded r R b ⋏ positive (qsub r w) ⋏ positive (qadd r w) := by
  ipra_rw [e]
  exact GaussianRealMagnitude.slacks w R b hb hw cw bound

theorem comparisons (N x p C E K κ f R : PTm n) (hK : Γ ⊢[PRAAx] axis K)
    (hκ : Γ ⊢[PRAAx] axis κ) (hf : Γ ⊢[PRAAx] axis (reciprocal f))
    (small : Γ ⊢[PRAAx] rows g N x p C E K κ f R) :
    Γ ⊢[PRAAx] slacks g (shares g) N x p C E K κ f R (data x p C E K κ f) := by
  unfold slacks
  ipra_enter [hi] with [hK,hκ,hf] using [subst_data,subst_axis]
  ipra_scope i sh Δ shifting [x,p,C,E,K,κ,f,R]
  have signed := real g i x' p' C' E' K' κ' f' hK hκ hf
  exact compare_row _ _ R' (nodeDen g x') (read g i x' p' C' E' K' κ' f')
    (unit_positive _) signed (qsub_canonical _ _) (small.allOpen.wk.impE hi)

#print axioms natural_reciprocal
#print axioms natural_factor
#print axioms on_tail
#print axioms signs
#print axioms comparisons

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourRealShares
