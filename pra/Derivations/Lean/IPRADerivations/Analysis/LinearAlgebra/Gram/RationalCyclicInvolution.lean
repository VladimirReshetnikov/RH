import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalCyclotomicStar
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalNegacyclicIsometry
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixQuotient

/-! # Conjugation inverts the generator of each power basis

It suffices to multiply the conjugated shift by the original one.
The signed shift wraps with a minus sign. In the ordinary power
basis the exponent sum is one full period. -/

set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 32000

namespace LeanProofs.IPRA.Analysis

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open RationalMatrixAlgebra
open RationalStarAlgebraTraceForm (isStarAlg algStar regRep_algStar isRatAlg_leftUnit
  algCoords_regRep stdCol)

variable {n : ℕ} {Γ : List (Fm PTm n)} {h E a C T B m s : PTm n}

theorem RationalStarAlgebraTraceForm.algStar_unit (star : Γ ⊢[PRAAx] isStarAlg E a C h) :
    Γ ⊢[PRAAx] matEq (algStar C h a) a h one := by
  have alg := star.andE₁.andE₁
  have e := matEq_trans (regRep_algStar E a C h a star) (matEq_trans
    (matMul_congr_right _ _ _ _ (matEq_trans (matMul_congr_left _ _ _ _ (isRatAlg_leftUnit alg))
      (matMul_id_left _ _ _))) star.andE₂.andE₁)
  exact matEq_trans (matEq_symm (algCoords_regRep E a h _ alg))
    (matEq_trans (matMul_congr_left a h h one e) (matMul_id_left a h one))

private theorem reverse_generator
    (inv : Γ ⊢[PRAAx] matEq (matMul C C h h h) (identityMat h) h h)
    (conj : Γ ⊢[PRAAx] matEq (matMul C (matMul T C h h h) h h h) B h h)
    (left : Γ ⊢[PRAAx] matEq (matMul B T h h h) (identityMat h) h h) :
    Γ ⊢[PRAAx] matEq (matMul T (matMul C T h h h) h h h) C h h := by
  have prod := matEq_trans (matMul_congr_left T h h h conj) left
  refine matEq_trans ?_ (matEq_trans (matMul_congr_right C h h h prod) (matMul_id_right _ _ _))
  ipra_mat_mul [inv]

namespace RationalNegacyclic

theorem reverse_shift (hh : Γ ⊢[PRAAx] lt one h) :
    let G := entry (basis h) one
    let C := conjugation h
    Γ ⊢[PRAAx] matEq (matMul G (matMul C G h h h) h h h) C h h := by
  dsimp only
  ipra_rw [basis_at hh] using [subst_matEq,subst_matMul]
  exact reverse_generator (involution h) (conjugate_shift hh) (shift_inverse hh)

#print axioms reverse_shift

end RationalNegacyclic

namespace RationalCyclotomic

theorem shift_inverse (hs : Γ ⊢[PRAAx] le one s) (hm : Γ ⊢[PRAAx] h ≐ s*m)
    (hh : Γ ⊢[PRAAx] lt one h) :
    Γ ⊢[PRAAx] matEq (matMul (shiftMatrix h s (inverseIndex (h+s) one))
      (shiftMatrix h s one) h h h) (identityMat h) h h := by
  have rem1 := (Division.div_mod_of_lt (cycle_pos h hs) (lt_of_lt_of_le hh (le_add_right h s))).andE₂
  have e : Γ ⊢[PRAAx] inverseIndex (h+s) one + one ≐ h+s := by
    unfold inverseIndex
    ipra_rw [rem1]
    exact (add_comm _ _).eqTrans (eq_add_of_le (le_trans (le_of_lt hh) (le_add_right h s))).eqSymm
  refine matEq_trans (shift_product _ _ hs hm) (matEq_trans (matEq_of_eq ?_) (shift_zero hs hm))
  ipra_rw [e] using [subst_shiftMatrix]
  unfold shiftMatrix inverseIndex
  have self : Γ ⊢[PRAAx] rem (h+s) (h+s) ≐ zero := dvd_refl _
  ipra_rw [self,rem_zero (h+s)] using [RationalRowLookup.subst_induced,subst_rotate,subst_ap2]

theorem reverse_shift (hs : Γ ⊢[PRAAx] le one s) (hm : Γ ⊢[PRAAx] h ≐ s*m)
    (hh : Γ ⊢[PRAAx] lt one h) :
    let G := entry (basis h s) one
    let C := conjugation h s
    Γ ⊢[PRAAx] matEq (matMul G (matMul C G h h h) h h h) C h h := by
  dsimp only
  ipra_rw [basis_at s hh] using [subst_matEq,subst_matMul]
  exact reverse_generator (involution hs hm) (conjugate_shift one hs hm) (shift_inverse hs hm hh)

#print axioms shift_inverse
#print axioms reverse_shift

end RationalCyclotomic

#print axioms RationalStarAlgebraTraceForm.algStar_unit

end LeanProofs.IPRA.Analysis
