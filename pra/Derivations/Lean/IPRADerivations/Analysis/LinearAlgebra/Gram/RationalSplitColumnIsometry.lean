import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSplitColumnSquare
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSplitColumnGram
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalMetricGramOrder

/-! # Preservation of the split form by a three-block shear

No division by two is needed. The symmetric part Cᵀ + C can be
specified by any decomposition of the Gram matrix of B. -/

set_option autoImplicit false
set_option maxHeartbeats 750000

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn

open_ipra
open GaussianRationalRowIndependence (transpose subst_transpose)
open RationalBlockTriangular (matAdd matAdd_comm matAdd_assoc matAdd_congr_matEq
  subst_matAdd)
open RationalLocalOptimalCarry (transpose_matMul transpose_transpose transpose_congr_matEq)
open RationalLocalExceptional (matMul_add_left matMul_add_right)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub subst_matSub matAdd_sub_cancel
  matSub_congr_matEq matMul_sub_right matMul_sub_left transpose_matAdd transpose_matSub
  metricGram subst_metricGram)
open RationalLiftChainExchange (metricGram_right_factor metricGram_congr_matEq)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {G H A B C D E F J K R S U V X Y b p t : PTm n}
open RationalDeterminantOrder (metricGram_add_metric)

theorem central (J t : PTm n)
    (hc : Γ ⊢[PRAAx] matEq (matAdd (transpose C p p) C p p) (metricGram G B b p) p p) :
    Γ ⊢[PRAAx] matEq (matAdd (metricGram (transpose C p p) J p t)
      (metricGram C J p t) t t) (metricGram G (matMul B J b p t) b t) t t :=
  matEq_trans (matEq_symm (metricGram_add_metric _ C J p t))
    (matEq_trans (metricGram_congr_matEq hc (matEq_refl J p t))
      (matEq_symm (metricGram_right_factor G B J b p t)))

theorem compensate (A J t : PTm n)
    (hd : Γ ⊢[PRAAx] matEq D (matMul (transpose B b p) G p b b) p b)
    (ht : Γ ⊢[PRAAx] matEq (transpose D p b) (matMul G B b b p) b p)
    (hc : Γ ⊢[PRAAx] matEq (matAdd (transpose C p p) C p p) (metricGram G B b p) p p) :
    let K := adjust D C A J p b t
    Γ ⊢[PRAAx] matEq (form G K (matSub A (matMul B J b p t) b t) J p b t)
      (metricGram G A b t) t t :=
  matEq_trans (matAdd_congr_matEq (matAdd_congr_matEq (adjust_left A J C ht)
    (adjust_right A J C hd)) (square G A _ b t))
    (restore _ _ _ _ _ (central J t hc))

theorem isometry (R A J t : PTm n)
    (hd : Γ ⊢[PRAAx] matEq D (matMul (transpose B b p) G p b b) p b)
    (ht : Γ ⊢[PRAAx] matEq (transpose D p b) (matMul G B b b p) b p)
    (hc : Γ ⊢[PRAAx] matEq (matAdd (transpose C p p) C p p) (metricGram G B b p) p p) :
    let K := adjust D C A J p b t
    Γ ⊢[PRAAx] matEq (form G (matAdd R K p t) (matSub A (matMul B J b p t) b t) J p b t)
      (form G R A J p b t) t t := by
  intro K
  have l := matEq_trans (matMul_congr_left J t p t (transpose_matAdd (Γ := Γ) R K p t))
    (matMul_add_left _ _ J t p t)
  have both := matEq_trans (matAdd_congr_matEq l (matMul_add_right (transpose J p t) R K t p t))
    (exchange _ _ _ _ t t)
  exact matEq_trans (matAdd_congr_matEq both (matEq_refl _ t t))
    (matEq_trans (matAdd_assoc _ _ _ t t)
      (matAdd_congr_matEq (matEq_refl _ t t) (compensate A J t hd ht hc)))

#print axioms isometry

end LeanProofs.IPRA.Analysis.RationalSplitColumn
