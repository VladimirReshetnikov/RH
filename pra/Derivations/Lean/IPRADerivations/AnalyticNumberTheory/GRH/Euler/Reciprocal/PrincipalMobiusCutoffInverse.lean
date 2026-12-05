import IPRADerivations.AnalyticNumberTheory.GRH.Euler.Reciprocal.PrincipalSampledReciprocal
import IPRADerivations.AnalyticNumberTheory.GRH.Euler.Reciprocal.RetainedMobiusCutoffInverse
import IPRADerivations.AnalyticNumberTheory.Riemann.PrimeCriteria.PowerResidue

/-! At any rational query, a single computed root clock pays every principal
divisor product through the requested cutoff. Summing the signed hyperbolas
recovers the Gaussian unit to any prescribed positive reciprocal tolerance. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalMobiusCutoffInverse

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive subst_unit)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianRationalHorner (qadd qmul)
open GaussianRationalSyntheticDivision (qone qone_canonical qmul_congr qadd_congr)
open GaussianReciprocalHorner (qmul_one_right)
open GaussianDominantPairAlgebra (radius_congr)
open PrincipalSampledReciprocal (row data row_at subst_data products_close)
open GaussianMobiusCutoffInverse (hyperbola paid)
open RetainedMobiusCutoffInverse (rootClock subst_rootClock pays_row)
open GaussianRootSchedule (binaryLength binary_length_correct)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem all_paid (q X floor p a b u v den : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hb : Γ ⊢[PRAAx] le one b) (hd : Γ ⊢[PRAAx] le one den) :
    let K := rootClock X floor p a b u v den
    Γ ⊢[PRAAx] paid row (data q K p a b u v den) X (num 316) (unit p) := by
  refine .allI (.impI ?_)
  simp only [Syn.shift,subst_data,subst_rootClock,PTm.subst_num,subst_unit]
  let sh (z : PTm n) := Syn.shift z
  let i : PTm (n+1) := var 0
  let Δ := lt i (sh X) :: Γ.map Fm.shift
  exact products_close _ _ _ _ _ _ _ _ (succ i) (Order.shift_one_le hq).wk
    (Order.shift_one_le hb).wk (Order.shift_one_le hd).wk (Common.one_le_succ _)
    (pays_row (sh X) (sh floor) (sh p) (sh a) (sh b) (sh u) (sh v) (sh den) i (Prf.hyp0 : Δ ⊢[PRAAx] _))

/-- The total product error numerator at cutoff X is 632 X (X+1). -/
def cost (X : PTm n) : PTm n := X*(succ X*num 632)

def precision (X tolerance : PTm n) : PTm n := binaryLength (tolerance*cost X)

/-- An inverse for the sampled principal rows, with error at most
1/tolerance and no assumptions on a sampled product. -/
theorem inverse_unit (q X floor p a b u v den tolerance : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hX : Γ ⊢[PRAAx] le one X)
    (hp : Γ ⊢[PRAAx] le (precision X tolerance) p)
    (hb : Γ ⊢[PRAAx] le one b) (hd : Γ ⊢[PRAAx] le one den)
    (ht : Γ ⊢[PRAAx] le one tolerance) :
    let K := rootClock X floor p a b u v den
    let x := data q K p a b u v den
    Γ ⊢[PRAAx] distanceBounded (hyperbola true row x (succ X) X)
      (qadd (hyperbola false row x (succ X) X) qone) one tolerance := by
  let K := rootClock X floor p a b u v den
  let x := data q K p a b u v den
  have near := GaussianMobiusCutoffInverse.cutoff_inverse row x (succ X) X (num 316) (unit p)
    hX (le_refl _) (unit_positive p) (all_paid q X floor p a b u v den hq hb hd)
  have e := AnalyticNumberTheory.PowerResidue.gcd_one_left (Γ := Γ) q
  have chi : Γ ⊢[PRAAx] PrincipalTaylorCommonHead.unitSample q one ≐ qone :=
    radius_congr (eqb_of_eq e) (.eqRefl _)
  have first := (row_at (Γ := Γ) q K p a b u v den one).eqTrans
    ((qmul_congr chi (ChangedLevelPrimeIdentity.weighted_phase_one K p a b u v den)).eqTrans
      (qmul_one_right qone qone_canonical))
  have value := (qmul_congr first (.eqRefl qone)).eqTrans (qmul_one_right qone qone_canonical)
  have size : Γ ⊢[PRAAx] X*(succ X*num 316+succ X*num 316) ≐ cost X := by
    unfold cost
    ipra_ring
  have actual := distance_congr (.eqRefl _) (qadd_congr (.eqRefl (hyperbola false row x (succ X) X)) value)
    size (.eqRefl _) near
  have cap : Γ ⊢[PRAAx] le (tolerance*cost X) (unit p) :=
    le_trans (binary_length_correct _).andE₁ (GaussianExponentialReference.unit_monotone hp)
  exact distance_radius_mono _ _ _ _ one tolerance (unit_positive _) ht
    (le_congr (mul_comm tolerance (cost X)) (one_mul (unit p)).eqSymm cap) actual

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalMobiusCutoffInverse
