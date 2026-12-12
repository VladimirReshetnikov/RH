import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborGeneratedDimension

/-! Compute the reference discriminant from the ordinary integral
trace form. The scalar input needed for this readback is only
nonnegativity of the determinant. The local primes still need to
avoid the computed integer. -/

set_option autoImplicit false
set_option maxHeartbeats 145000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborTraceFamily.Family

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianScalarDeterminant (scalarDet subst_scalarDet scalar_det_canonical)
open GaussianTranslatedNonconstant (recode recode_eq)
open GaussianPositiveRealArithmetic (positive positive_congr)
open SourceCoefficientReductionSignedScalar (signed signed_congr)
open SpreadNeighborScalar (plus minus subst_plus subst_minus)
open SpreadNeighborIntegral (integral)
open SpreadNeighborIdentity (normal)
open SpreadNeighborRankWeights.Program (referenceTests)

variable {n : ℕ} {Γ : List (Fm PTm n)} {X N : PTm n}

def discriminantOf (X N : PTm n) :=
  let q := scalarDet X N
  monus (plus q) (minus q)

def measured (Z : Family) : Family :=
  {Z with discriminant := discriminantOf (inst2 Z.reference zero (var 0)) (Z.width (var 0))}

ipra_subst discriminantOf [subst_plus,subst_minus,subst_scalarDet]

theorem integral_det (h : Γ ⊢[PRAAx] integral X N)
    (p : Γ ⊢[PRAAx] positive (scalarDet X N)) :
    Γ ⊢[PRAAx] scalarDet X N ≐ signed (discriminantOf X N) zero := by
  let q := scalarDet X N
  have e := (recode_eq (Γ := Γ) _ (scalar_det_canonical X N)).eqSymm
  have v : Γ ⊢[PRAAx] le (minus q) (plus q) := (positive_congr e p).andE₂
  exact e.eqTrans ((SpreadNeighborIntegralDeterminant.determinant h).eqTrans
    (signed_congr ((add_zero _).eqTrans ((eq_add_of_le v).eqTrans (add_comm _ _)))))

theorem measured_at (Z : Family) (x : PTm n) :
    inst1 Z.measured.discriminant x =
      discriminantOf (inst2 Z.reference zero x) (Z.width x) := by
  simp only [measured,inst1,subst_discriminantOf,subst_inst2,subst_width,PTm.subst_zero,
    Syn.subst_var,Matrix.cons_val_zero]

theorem reference_of_integral (Z : Family) (x : PTm n) :
    let C := inst2 Z.reference zero x
    let m := Z.width x
    (Γ ⊢[PRAAx] le one m) →
    (Γ ⊢[PRAAx] normal C m) →
    (Γ ⊢[PRAAx] integral C m) →
    (Γ ⊢[PRAAx] positive (scalarDet C m)) →
    (Γ ⊢[PRAAx] referenceTests Z.measured x) := by
  intro C m hm hc i p
  refine .andI hm (.andI hc ?_)
  rw [measured_at]
  exact integral_det i p

#print axioms reference_of_integral

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborTraceFamily.Family
