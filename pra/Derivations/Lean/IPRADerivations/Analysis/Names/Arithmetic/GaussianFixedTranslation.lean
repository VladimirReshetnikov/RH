import IPRADerivations.Analysis.Names.Arithmetic.GaussianConstantName

/-! # Translation by a fixed Gaussian rational at the original precision

Only the first summand changes with the precision. Its error bound
therefore suffices for the raw addition program. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianFixedTranslation

open_ipra

open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianConstantName (constantF constant_at)
open GaussianEuclideanDistanceName (pointCN)
open GaussianNameArithmetic (addRawF add_raw_at)
open GaussianNameEquivalence (point_at)
open GaussianNameRingLaws (sum_left_error)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalHorner (qadd positive_product)
open GaussianRationalSyntheticDivision (qadd_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def nameF (f : PR 2) := addRawF f constantF
def data (x c : PTm n) := pairT x c
ipra_subst data

theorem sample_at (f : PR 2) (p x c : PTm n) :
    Γ ⊢[PRAAx] ap2 (nameF f) p (data x c) ≐ qadd (ap2 f p x) c :=
  (add_raw_at f constantF p x c).eqTrans (qadd_congr (.eqRefl _) (constant_at p c))

theorem regular (f : PR 2) (x c : PTm n) (hf : Γ ⊢[PRAAx] pointCN f x) :
    Γ ⊢[PRAAx] pointCN (nameF f) (data x c) := by
  ipra_enter with [hs := hf]
  let sh (v : PTm n) := Syn.shift (Syn.shift v)
  have bound := sum_left_error _ _ (sh c) _ _
    (positive_product _ _ (unit_positive (var 1)) (unit_positive (var 0)))
    (point_at f (sh x) (var 1) (var 0) hs)
  simpa only [pointCN,Syn.shift,sh,subst_data,GaussianEuclideanPointDistance.unit,unit] using
    distance_congr (sample_at f (var 1) (sh x) (sh c)).eqSymm
      (sample_at f (var 0) (sh x) (sh c)).eqSymm (.eqRefl _) (.eqRefl _) bound

#print axioms sample_at
#print axioms regular

end LeanProofs.IPRA.Analysis.GaussianFixedTranslation
