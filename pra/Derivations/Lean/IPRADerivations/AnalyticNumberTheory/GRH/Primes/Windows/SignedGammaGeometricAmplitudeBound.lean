import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.SignedGammaLiteralMomentReadback
import IPRADerivations.Analysis.Euler.Integration.Decay.Damping.GaussianEulerWeightedHalfDecay

/-! The literal geometric numerator has an exact rational readback and
a uniform common-denominator bound for every row below the chosen horizon. -/

set_option autoImplicit false
set_option maxHeartbeats 420000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SignedGammaGeometricAmplitudeBound

open_ipra
open LeanProofs.IPRA.Analysis
open SignedGammaWindowSelection (Grid)
open SignedGammaGeometricWeights (geometricGrid weight)
open SignedGammaLiteralMomentReadback (amplitudeNumerator amplitudeBody amplitude_bounded)
open GaussianDominantPairAlgebra (radiusPoint radius_congr radius_multiply radius_power subst_radiusPoint)
open GaussianEulerWeightedHalfDecay (radius_rescale)
open GaussianRationalReciprocal (power)
open GaussianRationalHorner (qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianScalarExponentialProductTail (termsBounded)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The common denominator of the actual weights. -/
def weightDenominator (S N : PTm n) : PTm n := num 9*pw (succ S) N

private theorem nine_positive : Γ ⊢[PRAAx] le one (num 9 : PTm n) := le_of_eq_add (d := num 8) (by ipra_ring)

private theorem suffix_denominator (i S N : PTm n) (hi : Γ ⊢[PRAAx] le i N) :
    Γ ⊢[PRAAx] weightDenominator S N ≐ pw (succ S) i*(num 9*pw (succ S) (monus N i)) := by
  have powers := (congrAp2 powF (eq_add_of_le hi) (.eqRefl (succ S))).eqTrans
    (pw_add (succ S) i (monus N i))
  exact (congrMul (.eqRefl (num 9)) powers).eqTrans (by ipra_ring)

/-- Every geometric weight is bounded by its common denominator. -/
theorem weight_le_denominator (i S N : PTm n) (hi : Γ ⊢[PRAAx] le i N) :
    Γ ⊢[PRAAx] le (weight i S N) (weightDenominator S N) := by
  let c := num 9*pw (succ S) (monus N i)
  have bound := mul_le_mul_right c (pw_le_pw i (le_succ_self (Γ := Γ) S))
  exact le_congr (by unfold weight c; ipra_ring) (suffix_denominator i S N hi).eqSymm bound

/-- Division by the full common denominator recovers exactly the
geometric ratio to the power of the original row index. -/
theorem weight_as_power (i S N : PTm n) (hi : Γ ⊢[PRAAx] le i N) :
    Γ ⊢[PRAAx] radiusPoint (weight i S N) (weightDenominator S N) ≐
      power (radiusPoint S (succ S)) i := by
  let c := num 9*pw (succ S) (monus N i)
  have hs : Γ ⊢[PRAAx] le one (succ S) := Common.one_le_succ S
  have hp := pw_one_le hs i
  have hc : Γ ⊢[PRAAx] le one c := le_congr (one_mul one) (.eqRefl _)
    (Common.mul_le_mul nine_positive (pw_one_le hs (monus N i)))
  exact (radius_congr (by unfold weight c; ipra_ring) (suffix_denominator i S N hi)).eqTrans
    ((radius_rescale (pw S i) (pw (succ S) i) c hp hc).eqTrans (radius_power S (succ S) i hs).eqSymm)

/-- A single natural upper bound for every amplitude in an unsigned
column whose underlying integer entries are at most C. -/
def amplitudeCap (grid : Grid) (horizon : PTm 1) (x C : PTm n) : PTm n :=
  let S := Grid.scalarAt grid.denominator x
  let K := Grid.scalarAt grid.order x
  C*pw (Grid.scalarAt grid.scale x) K*pw S K*weightDenominator S (Grid.scalarAt horizon x)

private theorem subst_scalarAt {m : ℕ} (σ : Fin n → PTm m) (b : PTm 1) (x : PTm n) :
    Syn.subst σ (Grid.scalarAt b x) = Grid.scalarAt b (Syn.subst σ x) := by
  simp only [Grid.scalarAt, Syn.subst_subst]

ipra_subst weightDenominator [pw, subst_ap2]
ipra_subst amplitudeCap [subst_scalarAt, pw, subst_ap2, subst_weightDenominator]

private theorem numerator_at (grid : Grid) (horizon : PTm 1) (f : PTm 2) (i x : PTm n) :
    let S := Grid.scalarAt grid.denominator x
    let K := Grid.scalarAt grid.order x
    inst2 (amplitudeNumerator (geometricGrid grid horizon) f) i x =
      inst2 f i x*pw (Grid.scalarAt grid.scale x) K*pw S K*weight i S (Grid.scalarAt horizon x) := by
  simp only [amplitudeNumerator,geometricGrid,weight,inst2,PTm.subst_mul,pw,subst_ap2,
    PTm.subst_num,PTm.subst_succ,PTm.subst_monus,subst_scalarAt,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]

/-- The literal amplitude is the scaled unweighted row times the
exact geometric ratio at that row index. -/
theorem amplitude_as_geometric_row (grid : Grid) (horizon : PTm 1) (f : PTm 2) (i x : PTm n)
    (hi : Γ ⊢[PRAAx] le i (Grid.scalarAt horizon x)) :
    let S := Grid.scalarAt grid.denominator x
    let K := Grid.scalarAt grid.order x
    let N := Grid.scalarAt horizon x
    let C := inst2 f i x*pw (Grid.scalarAt grid.scale x) K*pw S K
    Γ ⊢[PRAAx] inst2 (amplitudeBody (geometricGrid grid horizon) f) i x ≐
      qmul (radiusPoint (C*weightDenominator S N) one) (power (radiusPoint S (succ S)) i) := by
  intro S K N C
  let D := weightDenominator S N
  let w := weight i S N
  have value : inst2 (amplitudeBody (geometricGrid grid horizon) f) i x = radiusPoint (C*w) one := by
    change inst2 (radiusPoint (amplitudeNumerator (geometricGrid grid horizon) f) one) i x = _
    simpa only [C,w,S,K,N,inst2,subst_radiusPoint,one,PTm.subst_succ,PTm.subst_zero] using
      congrArg (fun val => radiusPoint val one) (numerator_at grid horizon f i x)
  have hp : Γ ⊢[PRAAx] le one D :=
    le_congr (one_mul one) (.eqRefl _) (Common.mul_le_mul nine_positive (pw_one_le (Common.one_le_succ S) N))
  have collapse : Γ ⊢[PRAAx] qmul (radiusPoint (C*D) one) (radiusPoint w D) ≐ radiusPoint (C*w) one :=
    (radius_multiply (C*D) one w D (le_refl one) hp).eqTrans
      ((radius_congr (by ipra_ring) (.eqRefl (one*D))).eqTrans (radius_rescale (C*w) one D (le_refl one) hp))
  rw [value]
  exact collapse.eqSymm.eqTrans (qmul_congr (.eqRefl _) (weight_as_power i S N hi))

theorem amplitude_row_cap (grid : Grid) (horizon : PTm 1) (f : PTm 2) (i x C : PTm n)
    (hi : Γ ⊢[PRAAx] le i (Grid.scalarAt horizon x)) (hC : Γ ⊢[PRAAx] le (inst2 f i x) C) :
    Γ ⊢[PRAAx] le (inst2 (amplitudeNumerator (geometricGrid grid horizon) f) i x)
      (amplitudeCap grid horizon x C) := by
  rw [numerator_at]
  exact Common.mul_le_mul
    (mul_le_mul_right _ (mul_le_mul_right _ hC))
    (weight_le_denominator _ _ _ hi)

/-- The integer source cap is an object-language pointwise premise. -/
def sourceBound (f : PTm 2) (N x C : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶ le (inst2 f (var 0) (Syn.shift x)) (Syn.shift C))

ipra_subst sourceBound [Syn.subst_shift, Syn.shift_subst]

/-- The checked geometric amplitude bound can be fed directly to the
normalization comparison on the actual signed gamma component. -/
theorem geometric_amplitude_bounded (grid : Grid) (horizon : PTm 1) (f : PTm 2) (x C : PTm n)
    (h : Γ ⊢[PRAAx] sourceBound f (Grid.scalarAt horizon x) x C) :
    Γ ⊢[PRAAx] termsBounded (amplitudeBody (geometricGrid grid horizon) f) (Grid.scalarAt horizon x) x
      (amplitudeCap grid horizon x C) one := by
  apply amplitude_bounded
  refine .allI (.impI ?_)
  let i : PTm (n+1) := var 0
  let y := Syn.shift x
  let T := Grid.scalarAt horizon y
  let B := Syn.shift C
  let Δ := lt i T :: Γ.map Fm.shift
  have lifted : Γ.map Fm.shift ⊢[PRAAx] sourceBound f T y B := by
    simpa only [T,y,B,Fm.shift,subst_sourceBound,Syn.shift,subst_scalarAt] using h.shift
  have entry : Γ.map Fm.shift ⊢[PRAAx] lt i T ⟶ le (inst2 f i y) B := by
    simpa [sourceBound] using lifted.allE i
  have cap := amplitude_row_cap (Γ := Δ) grid horizon f i y B (le_of_lt Prf.hyp0)
    (.impE entry.wk Prf.hyp0)
  simpa only [Δ,i,T,y,B,Syn.shift,subst_scalarAt,subst_amplitudeCap] using cap

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SignedGammaGeometricAmplitudeBound
