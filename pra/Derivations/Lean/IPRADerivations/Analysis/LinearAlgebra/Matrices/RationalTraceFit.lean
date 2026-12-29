import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSelfAdjointPowers
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFamilyGramRows
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOperatorTests

/-! # Matching the trace tests of a self-adjoint family

The first row of the Gram solution gives a linear combination
with exactly the same trace tests as X. The tested matrix X can
be arbitrary. The family need not be independent. -/

set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.Analysis.RationalMatrixFamilies

open_ipra
open RationalArgmin (rationalEq_congr)
open RationalCyclicAction (commutes)
open RationalDivision (recode_eq_of_rationalEq)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matTrace subst_matTrace matTrace_mul_cyclic matTrace_well_formed)
open RationalMetricTraceInequalities (hsInner hsInner_symm matTrace_selfAdjoint_product_eq_hsInner
  selfAdjoint selfAdjointFamily subst_selfAdjointFamily selfAdjointFamily_at selfAdjoint_weighted)
open RationalNormalForm (normalize_fixed_point)
open RationalOperatorColumns (traceAgreement)
open RationalProjectedEnergy (preserves commute_weighted)
open RationalSymmetricFactorization (symmetric positivePivots subst_symmetric subst_positivePivots
  symmetric_positive_nonzero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G m N x j : PTm n} {F : PTm 2}

def project (F : PTm 2) (G X m N x : PTm n) :=
  mix F (fit (var 1) F G G m N X x) m N x zero

ipra_subst project [subst_mix,subst_fit]

theorem project_selfAdjoint (X : PTm n) (h : Γ ⊢[PRAAx] selfAdjointFamily F G N m x) :
    Γ ⊢[PRAAx] selfAdjoint G (project F G X m N x) m :=
  selfAdjoint_weighted _ _ h

theorem project_commutes {A : PTm n} (G X : PTm n) (h : Γ ⊢[PRAAx] preserves F A N m x) :
    Γ ⊢[PRAAx] commutes A (project F G X m N x) m :=
  commute_weighted _ _ h

private theorem trace_pair (X : PTm n) {Y : PTm n} (gs : Γ ⊢[PRAAx] symmetric G m)
    (gp : Γ ⊢[PRAAx] positivePivots G m) (h : Γ ⊢[PRAAx] selfAdjoint G Y m) :
    Γ ⊢[PRAAx] hsInner G G X Y m m ≐ matTrace (matMul X Y m m m) m := by
  have nz := symmetric_positive_nonzero G m gs gp
  exact ipra_chain [hsInner_symm _ _ _ _ _ _ gs gs nz,
    ← matTrace_selfAdjoint_product_eq_hsInner _ _ _ _ nz h, matTrace_mul_cyclic _ _ _ _]

theorem project_trace (X : PTm n) (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (h : Γ ⊢[PRAAx] selfAdjointFamily F G N m x) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] matTrace (matMul (project F G X m N x) (inst2 F j x) m m m) m ≐
      matTrace (matMul X (inst2 F j x) m m m) m := by
  let M := fit (var 1) F G G m N X x
  have hi := lt_of_le_of_lt (zero_le _) hj
  have y := selfAdjointFamily_at h hj
  have p := matEq_at (fit_cross (var 1) F N X x gs gp gs gp) hi hj
  have l := (cross_at (combination F) F G G m (combinationData M m N x) x hi hj (Γ := Γ)).eqTrans
    ((RationalMetricTraceInequalities.hsInner_congr_matEq
      (matEq_of_eq (combination_at F M m N x zero)) (matEq_refl _ _ _)).eqTrans
      (trace_pair (project F G X m N x) gs gp y))
  have r := (cross_at (var 1) F G G m X x hi hj).eqTrans (trace_pair X gs gp y)
  have e := rationalEq_congr l r p
  exact (normalize_fixed_point _ (matTrace_well_formed _ _)).eqSymm.eqTrans
    ((recode_eq_of_rationalEq e).eqTrans (normalize_fixed_point _ (matTrace_well_formed _ _)))

theorem project_agrees (X : PTm n) (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (h : Γ ⊢[PRAAx] selfAdjointFamily F G N m x) :
    Γ ⊢[PRAAx] traceAgreement F (project F G X m N x) X m N x := by
  dsimp only [traceAgreement]
  ipra_enter [hj] with [gs,gp,h] using [subst_symmetric,subst_positivePivots,subst_selfAdjointFamily,
    subst_matTrace,subst_matMul,subst_inst2,subst_project]
  exact project_trace _ gs gp h hj

#print axioms project_selfAdjoint
#print axioms project_commutes
#print axioms project_trace
#print axioms project_agrees

end LeanProofs.IPRA.Analysis.RationalMatrixFamilies
