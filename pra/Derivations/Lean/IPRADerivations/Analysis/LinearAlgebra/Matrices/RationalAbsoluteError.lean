import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrbitCross
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalNonnegativeFiniteSums

/-! # Canonical nonnegative errors for a sum of matrices

Take the positive part of the pairing with the complement of each
piece. For the ineligible piece at index zero, take the pairing with
the whole matrix. Neither the split identity nor positivity of the
metrics is needed for these bounds. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 6800

namespace LeanProofs.IPRA.Analysis.RationalMatrixFamilies

open_ipra
open RationalMetricTraceInequalities (hsInner subst_hsInner)
open RationalMatrixTraceAndProjectors (matSub subst_matSub)
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalArithmetic (maximum_bounds select_zero select_one subst_maximum subst_select)
open RationalArgmin (rationalLE rationalLE_congr subst_rationalLE)
open RationalConvexSecants (nonnegative)
open RationalFiniteCauchySchwarz (nonnegativeRows)
open RationalFiniteSum (sum)
open RationalNonnegativeFiniteSums (sum_nonnegative)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def crossValue (G H B A s j : PTm n) :=
  RationalArithmetic.select (eqb j zero) (hsInner G H (matSub B A s s) A s s)
    (hsInner G H B A s s)

ipra_subst crossValue [subst_select,subst_hsInner,subst_matSub]

def errorData (G H s r z : PTm n) := pairT (pairT G H) (pairT s (pairT r z))

ipra_subst errorData

def crossError (V X : PTm 2) : PTm 2 :=
  let i := fstT (var 1)
  let gh := fstT (sndT (var 1))
  let d := sndT (sndT (var 1))
  let rz := sndT d
  RationalArithmetic.maximum (natCode zero) (crossValue (fstT gh) (sndT gh)
    (inst2 V i (fstT rz)) (inst2 X (var 0) (pairT i (sndT rz))) (fstT d) (var 0))

theorem cross_error_at (V X : PTm 2) (G H s r z i j : PTm n) :
    Γ ⊢[PRAAx] inst2 (crossError V X) j (pairT i (errorData G H s r z)) ≐
      RationalArithmetic.maximum (natCode zero)
        (crossValue G H (inst2 V i r) (inst2 X j (pairT i z)) s j) := by
  change Γ ⊢[PRAAx] Syn.subst ![j,pairT i (errorData G H s r z)] (crossError V X) ≐ _
  simp only [crossError,subst_maximum,subst_natCode,subst_crossValue,subst_inst2,subst_pairT,
    subst_fstT,subst_sndT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,PTm.subst_zero]
  ipra_pair_simp using [errorData,subst_maximum,subst_natCode,subst_crossValue,subst_inst2,subst_pairT]

theorem cross_at_of_value {G H B A s j e : PTm n}
    (h : Γ ⊢[PRAAx] rationalLE (crossValue G H B A s j) e) :
    Γ ⊢[PRAAx] crossAt G H B A s j e := by
  refine .andI (.impI ?_) (.impI ?_)
  · exact rationalLE_congr (select_one _ _ _ (eqb_of_eq .hyp0)) (.eqRefl _) h.wk
  · exact rationalLE_congr (select_zero _ _ _ (eqb_of_ne .hyp0)) (.eqRefl _) h.wk

theorem cross_error_bounds (V X : PTm 2) (G H s K r z i : PTm n) :
    Γ ⊢[PRAAx] crossBounds X (crossError V X) G H (inst2 V i r) s K (pairT i z)
      (pairT i (errorData G H s r z)) := by
  unfold crossBounds
  ipra_enter [_hj] using [subst_crossAt,subst_inst2,subst_errorData]
  apply cross_at_of_value
  exact rationalLE_congr (.eqRefl _) (cross_error_at _ _ _ _ _ _ _ _ _).eqSymm
    (maximum_bounds _ _).andE₂

theorem cross_error_rows (V X : PTm 2) (G H s K r z i : PTm n) :
    Γ ⊢[PRAAx] nonnegativeRows (crossError V X) K (pairT i (errorData G H s r z)) := by
  unfold nonnegativeRows nonnegative
  ipra_enter [_hj] using [subst_rationalLE,subst_natCode,subst_inst2,subst_errorData]
  exact rationalLE_congr (.eqRefl _) (cross_error_at _ _ _ _ _ _ _ _ _).eqSymm
    (maximum_bounds _ _).andE₁

theorem cross_error_nonnegative (V X : PTm 2) (G H s K r z i : PTm n) :
    Γ ⊢[PRAAx] nonnegative (sum (crossError V X) K (pairT i (errorData G H s r z))) :=
  sum_nonnegative _ _ _ (cross_error_rows V X G H s K r z i)

#print axioms cross_error_bounds
#print axioms cross_error_nonnegative

end LeanProofs.IPRA.Analysis.RationalMatrixFamilies
