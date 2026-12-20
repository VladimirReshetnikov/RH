import IPRADerivations.Analysis.RationalArithmetic.Embeddings.GaussianNaturalFraction
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderZerothRateFactor

/-! Put both original signed zeroth geometric suffixes on the common
positive mass scale. The positive coefficient is one and the negative
coefficient is the actual finite rate factor. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderZerothMassScale

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianDominantPairAlgebra (radius_congr radius_multiply radiusPoint)
open GaussianNaturalFraction (radius_rescale)
open GaussianRationalHorner (positive_product qmul)
open GaussianRationalMetric (qsub)
open GaussianRationalReciprocal (qone)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalTravelScaling (diagonal_point)
open GaussianReciprocalHorner (qmul_associative)
open GeometricMomentBoundary (column primeGeometry prime_rate_gap)
open GeometricPrimeNormalizedSuffix (entryWeight)
open PrimeRemainderGeometricHinge (crossing primeHinge)
open PrimeRemainderZerothRateFactor (negativeGap negativeMassFactor)
open PrimeRemainderZerothSuffix (normalized_zero_order_suffix)
open SignedGammaWindowSelection (Grid)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def massFactor (positive : Bool) (S E : PTm n) : PTm n :=
  if positive then qone else negativeMassFactor S E

theorem normalized_gap (positive : Bool) (grid : Grid) (horizon p : PTm 1) (x : PTm n) :
    let S := scalarAt grid.denominator x
    let E := pw (scalarAt grid.scale x) (num 3)
    let g := primeGeometry positive grid horizon p
    let A := scalarAt g.denominatorBase x
    let B := scalarAt g.numeratorBase x
    Γ ⊢[PRAAx] qmul (radiusPoint one (succ S)) (radiusPoint A (monus A B)) ≐ massFactor positive S E := by
  intro S E g A B
  let U := pw (succ S) E
  let G := monus A B
  have A_read : A = succ S*U := by
    simp only [A,g,S,E,U,primeGeometry,primeHinge,scalarAt,PTm.subst_mul,PTm.subst_succ,PTm.subst_num,subst_ap2]
  have hU : Γ ⊢[PRAAx] le one U := pw_one_le (Common.one_le_succ S) E
  have hA : Γ ⊢[PRAAx] le one A := A_read.symm ▸ positive_product _ _ (Common.one_le_succ S) hU
  have floor : Γ ⊢[PRAAx] le U G := by
    simpa only [U,S,E,G,A,B,g,primeHinge,scalarAt,PTm.subst_succ,PTm.subst_num,subst_ap2] using
      (prime_rate_gap (Γ := Γ) positive grid horizon p x).andE₁
  have hG : Γ ⊢[PRAAx] le one G := le_trans hU floor
  have combine : Γ ⊢[PRAAx] qmul (radiusPoint one (succ S)) (radiusPoint A G) ≐ radiusPoint A (succ S*G) :=
    (radius_multiply one (succ S) A G (Common.one_le_succ S) hG).eqTrans (radius_congr (one_mul A) (.eqRefl _))
  cases positive
  · have B_read : B = S*pw S E := by
      simp only [B,g,S,E,primeGeometry,primeHinge,scalarAt,Bool.false_eq_true,ite_false,PTm.subst_mul,PTm.subst_num,subst_ap2]
    have gap : Γ ⊢[PRAAx] G ≐ negativeGap S E := by
      rw [show G = monus A B from rfl,A_read,B_read]
      exact congrMonus ((mul_comm _ _).eqTrans (pw_succ _ _).eqSymm)
        ((mul_comm _ _).eqTrans (pw_succ _ _).eqSymm)
    have recode : Γ ⊢[PRAAx] radiusPoint A (succ S*G) ≐
        radiusPoint (U*succ S) (negativeGap S E*succ S) := by
      rw [A_read]
      exact radius_congr (mul_comm _ _) ((mul_comm _ _).eqTrans (congrMul gap (.eqRefl _)))
    exact combine.eqTrans (recode.eqTrans (radius_rescale _ _ _ (le_congr (.eqRefl _) gap hG) (Common.one_le_succ S)))
  · have B_read : B = S*U := by
      simp only [B,g,S,E,U,primeGeometry,primeHinge,scalarAt,ite_true,PTm.subst_mul,PTm.subst_succ,PTm.subst_num,subst_ap2]
    have gap : Γ ⊢[PRAAx] G ≐ U := by
      rw [show G = monus A B from rfl,A_read,B_read]
      exact Common.monus_of_eq (succ_mul S U)
    exact combine.eqTrans ((radius_congr (.eqRefl _) (A_read.symm ▸ congrMul (.eqRefl _) gap)).eqTrans
      (diagonal_point A hA))

/-- The exact original suffix divided by the common pure geometric mass,
with the distinct terminal weights of the two signs preserved. -/
theorem suffix_on_common_mass (positive : Bool) (grid : Grid) (horizon p : PTm 1) (x : PTm n)
    (hOrder : Γ ⊢[PRAAx] scalarAt grid.order x ≐ zero) :
    let S := scalarAt grid.denominator x
    let E := pw (scalarAt grid.scale x) (num 3)
    let h := primeHinge grid horizon p
    let g := primeGeometry positive grid horizon p
    let H := scalarAt horizon x
    let j := crossing h x
    let L := monus H j
    let A := scalarAt g.denominatorBase x
    let B := scalarAt g.numeratorBase x
    let D := num 9*pw A H
    let P := ap2 (sumF (offB (column positive grid horizon p))) L (pairT j x)
    let Z := scalarAt g.coefficient x*pw B H
    Γ ⊢[PRAAx] radiusPoint P (succ S*D) ≐
      qmul (massFactor positive S E) (qsub (entryWeight g x) (radiusPoint Z D)) := by
  intro S E h g H j L A B D P Z
  let Y := qsub (entryWeight g x) (radiusPoint Z D)
  have hS : Γ ⊢[PRAAx] le one (succ S) := Common.one_le_succ S
  have hA : Γ ⊢[PRAAx] le one A :=
    le_trans (Common.one_le_succ B) (prime_rate_gap (Γ := Γ) positive grid horizon p x).andE₂
  have hD : Γ ⊢[PRAAx] le one D := positive_product _ _ (Common.one_le_succ (num 8)) (pw_one_le hA H)
  have scale : Γ ⊢[PRAAx] qmul (radiusPoint one (succ S)) (radiusPoint P D) ≐ radiusPoint P (succ S*D) :=
    (radius_multiply one (succ S) P D hS hD).eqTrans (radius_congr (one_mul P) (.eqRefl _))
  exact scale.eqSymm.eqTrans ((qmul_congr (.eqRefl _)
    (normalized_zero_order_suffix positive grid horizon p x hOrder)).eqTrans
      ((qmul_associative (radiusPoint one (succ S)) (radiusPoint A (monus A B)) Y).eqSymm.eqTrans
        (qmul_congr (normalized_gap positive grid horizon p x) (.eqRefl _))))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderZerothMassScale
