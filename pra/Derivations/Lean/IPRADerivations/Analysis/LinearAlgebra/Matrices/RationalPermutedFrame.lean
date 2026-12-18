import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalIntegralPacking
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPermutationIsometry
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPermutedCells
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRepeatedRestriction

/-! # Reindex a rational frame and pack repeated copies

Given a frame of a matrix tensored with an identity, undo a simultaneous
permutation on the first tensor factor. The remaining copies can then
be packed via a coordinate inclusion without changing the denominator.
-/

set_option autoImplicit false
set_option maxHeartbeats 760000
set_option maxRecDepth 17000

namespace LeanProofs.IPRA.Analysis.RationalCoordinateProjection

open_ipra
open LeanProofs.IPRA.Combinatorics.FiniteRetraction (embeds subst_embeds)
open LeanProofs.IPRA.Foundations.BoundedReflection (sgB)
open GaussianRationalPermutationSum (contract)
open GaussianRationalRowIndependence (transpose subst_transpose)
open RationalIntegralBlocks (integer_kron integer_identity)
open RationalKroneckerProduct (matKron_congr_matEq product_id_right matKron_id)
open RationalMatrixAlgebra
open RationalMetricTraceInequalities (orthProjector)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p q w P Q : PTm 2}
  {A L G V c h R C N s t z : PTm n}

theorem expand_permuted (perm : Γ ⊢[PRAAx] contract P Q h z)
    (eq : Γ ⊢[PRAAx] permutedCells P L G h z) :
    let S := rows P h h z
    Γ ⊢[PRAAx] matEq (matMul (matMul (transpose S h h) G h h h) S h h h) L h h := by
  intro S
  have inv : Γ ⊢[PRAAx] matEq (matMul (transpose S h h) S h h h) (identityMat h) h h :=
    RationalPermutationMatrix.transpose_mul (p := P) (q := Q) perm
  have e : Γ ⊢[PRAAx] matEq (matMul G S h h h) (matMul S L h h h) h h :=
    matEq_trans (matMul_congr_left _ _ _ _ (matEq_symm (restriction_permuted perm eq)))
      (matEq_trans (matMul_assoc _ _ _ _ _ _ _)
        (matEq_trans (matMul_congr_right _ _ _ _ inv) (matMul_id_right _ _ _)))
  exact matEq_trans (matMul_assoc _ _ _ _ _ _ _)
    (matEq_trans (matMul_congr_right _ _ _ _ e)
      (matEq_trans (matEq_symm (matMul_assoc _ _ _ _ _ _ _))
        (matEq_trans (matMul_congr_left _ _ _ _ inv) (matMul_id_left _ _ _))))

theorem copies_sandwich (R : PTm n) {S : PTm n}
    (eq : Γ ⊢[PRAAx] matEq (matMul (matMul (transpose S h h) G h h h) S h h h) L h h) :
    let D := frameCopies S h h R
    let B := frameCopies G h h R
    let J := h*R
    Γ ⊢[PRAAx] matEq (matMul (matMul (transpose D J J) B J J J) D J J J)
      (frameCopies L h h R) J J := by
  intro D B J
  have e := matEq_trans (matMul_congr_left B J J J (copies_transpose S h h R (Γ := Γ)))
    (product_id_right _ _ _ _ _ _)
  exact matEq_trans (matMul_congr_left _ _ _ _ e)
    (matEq_trans (product_id_right _ _ _ _ _ _) (matKron_congr_matEq eq (matEq_refl _ _ _)))

def unpermuteFrame (P : PTm 2) (V h R s z : PTm n) :=
  let D := frameCopies (rows P h h z) h h R
  matMul (transpose D (h*R) (h*R)) V (h*R) (h*R) s

ipra_subst unpermuteFrame [subst_frameCopies,subst_rows,subst_matMul,subst_transpose]

theorem unpermute_frame (perm : Γ ⊢[PRAAx] contract P Q h z)
    (eq : Γ ⊢[PRAAx] permutedCells P L G h z)
    (frame : Γ ⊢[PRAAx] scaledFrame V (frameCopies G h h R) c (h*R) s) :
    Γ ⊢[PRAAx] scaledFrame (unpermuteFrame P V h R s z) (frameCopies L h h R) c (h*R) s := by
  have he := contract_embeds perm
  exact pack_frame (integer_kron (integer_rows he) (integer_identity R))
    (matEq_trans (copies_range R (rows_columns he)) (matKron_id _ _))
    (copies_sandwich R (expand_permuted perm eq)) frame

def packedFrame (p : PTm 2) (V h R C N s z : PTm n) :=
  let J := (h*R)*C
  matMul (columns p J N z) (frameCopies V (h*R) s C) N J (s*C)

ipra_subst packedFrame [subst_matMul,subst_columns,subst_frameCopies]

theorem packed_frame (he : Γ ⊢[PRAAx] embeds p q ((h*C)*R) N z)
    (out : Γ ⊢[PRAAx] included w p ((h*C)*R) t z)
    (back : Γ ⊢[PRAAx] covered w p q ((h*C)*R) N t z)
    (rep : Γ ⊢[PRAAx] repeatedEntries p A L h (C*R) z)
    (proj : Γ ⊢[PRAAx] orthProjector (identityMat N) (cut (sgB w) A N t) N)
    (frame : Γ ⊢[PRAAx] scaledFrame V (frameCopies L h h R) c (h*R) s) :
    Γ ⊢[PRAAx] scaledFrame (packedFrame p V h R C N s z) (cut (sgB w) A N t) c N (s*C) := by
  have eq : Γ ⊢[PRAAx] (h*C)*R ≐ (h*R)*C := by ipra_ring
  ipra_rw [eq] at he using [subst_embeds]
  ipra_rw [eq] at out using [subst_included]
  ipra_rw [eq] at back using [subst_covered]
  ipra_rw [mul_comm C R] at rep using [subst_repeatedEntries]
  exact extend_frame he out back proj (restriction_packed he rep) (copies_frame C frame)

#print axioms expand_permuted
#print axioms unpermute_frame
#print axioms packed_frame

end LeanProofs.IPRA.Analysis.RationalCoordinateProjection
