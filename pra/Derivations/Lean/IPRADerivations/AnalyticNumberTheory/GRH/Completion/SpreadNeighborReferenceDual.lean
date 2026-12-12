import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborMetricTests

/-! Construct the dual of the one-summand frame. Since the
reference matrix is the primal Gram matrix, it suffices to
multiply the primal columns by the adjoint of its inverse.
The only division is by the positive reference discriminant. -/

set_option autoImplicit false
set_option maxHeartbeats 150000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborMetricProgram

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianScalarDeterminant (scalarDet)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open GaussianRationalRightInverseRank (identityCells)
open GaussianPolynomialDeterminantTerms (subst_cell)
open GaussianRationalFiberVandermonde (subst_delta delta_canonical)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianTranslatedNonconstant (recode_eq recode_congr subst_recode)
open SourceCoefficientReductionSignedScalar (signed subst_signed)
open SpreadOrthogonalProjector (adjoint gram subst_adjoint)
open SpreadNeighborAdjugate (adjugate subst_adjugate identity)
open SpreadNeighborClearing (reciprocal recover)
open SpreadNeighborDiscriminantMatrix (scale subst_scale scales diagonal_at subst_diagonal)
open SpreadNeighborReciprocalScale (subst_reciprocal)
open SpreadNeighborTraceScale (entry times subst_scaled)
open SpreadNeighborIdentity (double)
open SpreadMatrixTrace (chain same read subst_same reverse_product post pre assoc flip)
open SpreadInducedAction (identity_of_same)
open SpreadNeighborRankWeights.Program (normal_of_scaled)
open SpreadNeighborTraceFamily (Family)
open SpreadNeighborTraceFamily.Family (subst_width)

variable {n : ℕ} {Γ : List (Fm PTm n)} {D C H b m : PTm n}

def inverse (C m D : PTm n) := scale (reciprocal D) (adjugate C m) m

def partners (H b C m D : PTm n) :=
  rightMap H (adjoint (inverse C m D) m m) b m m

ipra_subst inverse [subst_scale,subst_reciprocal,subst_adjugate]
ipra_subst partners [subst_rightMap,subst_adjoint,subst_inverse]

theorem inverse_at (h : Γ ⊢[PRAAx] scalarDet C m ≐ signed D zero) (hd : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] identityCells (rightMap (inverse C m D) C m m m) m := by
  have f := identity (Γ := Γ) C m
  ipra_rw [h] at f using [subst_same,subst_diagonal]
  have a := times C (scales (Γ := Γ) (reciprocal D) (adjugate C m) m)
  unfold inverse
  ipra_enter [hi,hj] with [a,f,hd] using [subst_rightMap,subst_cell,subst_scale,subst_reciprocal,
    subst_adjugate,subst_recode,subst_delta,subst_same,subst_scaled,subst_signed,subst_diagonal]
  have e := ((read f hi hj).eqTrans (diagonal_at _ hi hj)).eqTrans (qmul_commutative _ _)
  have g := (entry a hi hj).eqTrans ((qmul_commutative _ _).eqTrans
    ((qmul_congr e (.eqRefl _)).eqTrans (recover hd _)))
  exact (recode_congr (g.eqTrans (recode_eq _ (delta_canonical _ _)))).eqTrans
    (recode_eq _ (delta_canonical _ _))

theorem pairing (h : Γ ⊢[PRAAx] scalarDet C m ≐ signed D zero) (hd : Γ ⊢[PRAAx] le one D)
    (g : Γ ⊢[PRAAx] same C (gram H b m) m m) :
    Γ ⊢[PRAAx] identityCells (rightMap (adjoint (partners H b C m D) b m) H m b m) m := by
  let Y := inverse C m D
  have a : Γ ⊢[PRAAx] SpreadNeighborIdentity.normal Y m := normal_of_scaled (scales _ _ _)
  have e := chain (reverse_product H (adjoint Y m m) b m m) (post (adjoint H b m) b (double a))
  exact identity_of_same (chain (post H m e)
    (chain (assoc Y (adjoint H b m) H m m b m) (pre Y m (flip g)))) (inverse_at h hd)

def chart (Z : Family) (B P : PTm 1) : Chart :=
  ⟨B,P,partners (inst1 P (var 0)) (inst1 B (var 0)) (inst2 Z.reference zero (var 0))
    (Z.width (var 0)) (inst1 Z.discriminant (var 0))⟩

theorem chart_root (Z : Family) (B P : PTm 1) (x : PTm n)
    (h : Γ ⊢[PRAAx] SpreadNeighborRankWeights.Program.referenceTests Z x)
    (hd : Γ ⊢[PRAAx] le one (inst1 Z.discriminant x))
    (g : Γ ⊢[PRAAx] same (inst2 Z.reference zero x)
      (gram (inst1 P x) (inst1 B x) (Z.width x)) (Z.width x) (Z.width x)) :
    Γ ⊢[PRAAx] (chart Z B P).root Z x := by
  refine .andI h.andE₁ (.andI g ?_)
  have a : inst1 (chart Z B P).dual x = partners (inst1 P x) (inst1 B x)
      (inst2 Z.reference zero x) (Z.width x) (inst1 Z.discriminant x) := by
    change Syn.subst ![x] (chart Z B P).dual = _
    simp only [chart,subst_partners,subst_width,subst_inst1,subst_inst2,PTm.subst_zero,
      Syn.subst_var,Matrix.cons_val_zero]
  rw [a]
  exact pairing h.andE₂.andE₂ hd g

#print axioms chart_root

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborMetricProgram
