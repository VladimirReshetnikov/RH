import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.SignAverages.GaussianBinaryErrors
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.SignAverages.GaussianBinaryReciprocal
import IPRADerivations.Analysis.RationalArithmetic.Distances.MetricTactics

/-! # Reading a diagonal sign table as a weighted square

The diagonal sign and the character together give a weight of modulus
at most one. They can be evaluated at every column, even beyond the
finite prefix used to select the word. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianBinaryAverage

open_ipra

open GaussianEuclideanDistanceName (pointCN)
open GaussianNameArithmetic (multiplyF multiplyData)
open GaussianNameEquivalence (crossEquivalent)
open GaussianNameReciprocal (anchor nameF nameData)
open GaussianNameRingLaws (oneF)
open GaussianRationalConjugation (point)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalFubini (rowBody row_entry)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (bounded)
open GaussianRationalPowerAlgebra (unit_bounded)
open GaussianRationalReciprocal (bound_congr bounded_product_one)
open GaussianReciprocalHorner (qmul_associative)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def signWeight (B : PTm 3) (M w j x : PTm n) :=
  qmul (inst3 (phase B) j j x) (character (phase B) M w j x)

def signedTable (B : PTm 3) (g : PTm 2) := rowBody (table (phase B) (diagonal B g))
def signedData (M w x : PTm n) := pairT w (pairT M x)
ipra_subst [signWeight,signedData]

theorem signWeight_bound (B : PTm 3) (M w j x : PTm n) :
    Γ ⊢[PRAAx] bounded (signWeight B M w j x) one one := by
  unfold signWeight
  rw [phase_at]
  exact bound_congr (.eqRefl _) (one_mul _) (.eqRefl _) (bounded_product_one
    (unit_bounded _ (phase_unit _)) (character_bound B M w j x))

theorem signed_entry (B : PTm 3) (g : PTm 2) (M w j x : PTm n) :
    Γ ⊢[PRAAx] inst2 (signedTable B g) j (signedData M w x) ≐
      qmul (qmul (point (inst2 g j x)) (inst2 g j x)) (signWeight B M w j x) := by
  refine (row_entry _ _ _ _).eqTrans ((table_at (phase B) (diagonal B g) M w j x).eqTrans ?_)
  rw [diagonal_at]
  exact qmul_associative _ _ _

/-- Matching the single reciprocal observation suffices, with no error budget. -/
theorem inverse_at_anchor (B : PTm 3) (g : PTm 2) (M x : PTm n) (f : PR 2) (y : PTm n)
    (hf : Γ ⊢[PRAAx] pointCN f y)
    (he : Γ ⊢[PRAAx] ap2 f (anchor one) y ≐ denominator B g M x) :
    Γ ⊢[PRAAx] pointCN (nameF f) (nameData one y) ⋏
      crossEquivalent (multiplyF f (nameF f)) oneF (multiplyData f (nameF f) y (nameData one y)) y :=
  name_inverse B g M x f y _ hf (le_refl _)
    (distance_congr he (.eqRefl _) (.eqRefl _) (.eqRefl _) (MetricTactics.distance_refl (by ipra_pos)))

#print axioms signWeight_bound
#print axioms signed_entry
#print axioms inverse_at_anchor

end LeanProofs.IPRA.Analysis.GaussianBinaryAverage
