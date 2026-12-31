import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalProjectionDual
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalImageReader

/-! # Integral coordinates for an orthogonal projection

Use the integral projection of the column image of P. The integral
reader R and section S satisfy RS = I and PSR = P. When P² = P,
the rational basis Q = PS still satisfies RQ = I. Its Gram metric
inherits the denominator of the ambient inverse. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.Analysis.RationalProjectionDual

open_ipra
open GaussianRationalSyntheticBounds (natCode natCode_add)
open RationalAlgebra (add_congr)
open RationalArgmin (rationalEq)
open RationalDivision (rationalEq_of_eq positive)
open RationalGramPullback (metricGram_pullback)
open RationalIntegralBlocks (integerRect integer_mul)
open RationalIntegralProjection (rank subst_rank sectionOf selected read)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram subst_metricGram metricProjector
  metricComplementProjector metricComplement_idempotent metricProjector_trace
  matTrace_id matTrace_add matTrace_mul_cyclic matTrace_congr_matEq matAdd_sub_cancel
  matSub matSub_congr_matEq matMul_sub_right)
open RationalMetricTraceInequalities (orthProjector orthProjector_complement orthProjector_metricProjector)
open RationalOrthogonalBasis (orthProjector_congr_matEq natCode_inj vecZero quadForm_pos_or_vecZero)
open RationalPositiveDefiniteInverse (quadForm)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open private positive_metricGram_1x1 from IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrthogonalBasis

variable {n : ℕ} {Γ : List (Fm PTm n)} {G P V m k C z : PTm n}

def rows (P m : PTm n) := RationalIntegralProjection.map P m m
def lift (P m : PTm n) := sectionOf P m m
def columns (P m : PTm n) := matMul P (lift P m) m m (rank P m m)
def reduced (G P m : PTm n) := metricGram G (columns P m) m (rank P m m)

ipra_subst rows [RationalIntegralProjection.subst_map]
ipra_subst lift [RationalIntegralProjection.subst_sectionOf]
ipra_subst columns [subst_matMul,subst_lift,subst_rank]
ipra_subst reduced [subst_metricGram,subst_columns,subst_rank]

theorem integral (P m : PTm n) :
    let q := rank P m m
    Γ ⊢[PRAAx] integerRect (rows P m) q m ⋏ integerRect (lift P m) m q ⋏
      matEq (matMul (rows P m) (lift P m) q m q) (identityMat q) q q := by
  have h := selected (Γ := Γ) P m m
  exact .andI h.andE₁ (.andI h.andE₂.andE₁ h.andE₂.andE₂.andE₁)

theorem lift_integer (iz : Γ ⊢[PRAAx] integerRect z (rank P m m) k) :
    Γ ⊢[PRAAx] integerRect (matMul (lift P m) z m (rank P m m) k) m k :=
  integer_mul (integral _ _).andE₂.andE₁ iz

theorem span (P m : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (columns P m) (rows P m) m (rank P m m) m) P m m :=
  (selected P m m).andE₂.andE₂.andE₂

theorem left (idem : Γ ⊢[PRAAx] matEq (matMul P P m m m) P m m) :
    let q := rank P m m
    Γ ⊢[PRAAx] matEq (matMul (rows P m) (columns P m) q m q) (identityMat q) q q := by
  let q := rank P m m
  have r := read (Γ := Γ) P m m
  have fixed := matEq_trans (matMul_congr_left P q m m (matEq_symm r))
    (matEq_trans (matMul_replace_right _ q idem) r)
  exact matEq_trans (matMul_replace_left (lift P m) q fixed) (integral P m).andE₂.andE₂

theorem projected_metric (g : Γ ⊢[PRAAx] metric G m C)
    (proj : Γ ⊢[PRAAx] orthProjector G P m) :
    Γ ⊢[PRAAx] metric (reduced G P m) (rank P m m) C :=
  restrict g (left proj.andE₁)
    (orthProjector_congr_matEq (matEq_symm (span P m)) proj).andE₂ (integral P m).andE₁

/-- Trace cyclicity gives the dimension without completing a primitive basis. -/
theorem complement_rank (nz : Γ ⊢[PRAAx] nonzero (determinant (metricGram G V m k) k)) :
    Γ ⊢[PRAAx] rank (metricComplementProjector G V m k) m m + k ≐ m := by
  let P := metricComplementProjector G V m k
  let q := rank P m m
  have tr := (matTrace_congr_matEq (span (Γ := Γ) P m)).eqSymm.eqTrans
    ((matTrace_mul_cyclic (columns P m) (rows P m) m q).eqTrans
      ((matTrace_congr_matEq (left (metricComplement_idempotent G V m k nz))).eqTrans (matTrace_id q)))
  have sum := (matTrace_congr_matEq (matAdd_sub_cancel (Γ := Γ)
    (identityMat m) (metricProjector G V m k) m m)).eqTrans (matTrace_id m)
  have parts := add_congr tr (metricProjector_trace G V m k nz)
  exact natCode_inj (rationalEq_of_eq ((natCode_add q k).eqSymm.eqTrans
    (parts.eqSymm.eqTrans ((matTrace_add P (metricProjector G V m k) m).eqSymm.eqTrans sum))))

theorem remove (g : Γ ⊢[PRAAx] metric G m C)
    (nz : Γ ⊢[PRAAx] nonzero (determinant (metricGram G V m k) k)) :
    let P := metricComplementProjector G V m k
    let q := rank P m m
    Γ ⊢[PRAAx] q+k ≐ m ⋏ metric (reduced G P m) q C :=
  .andI (complement_rank nz)
    (projected_metric g (orthProjector_complement (orthProjector_metricProjector G V m k g.andE₁ nz)))

/-- Even a nonprimitive integer column suffices. The pivot only needs to be nonzero. -/
theorem remove_one (g : Γ ⊢[PRAAx] metric G m C) (live : Γ ⊢[PRAAx] neg (vecZero V m)) :
    let P := metricComplementProjector G V m one
    let q := rank P m m
    Γ ⊢[PRAAx] q+one ≐ m ⋏ metric (reduced G P m) q C := by
  have pos : Γ ⊢[PRAAx] positive (quadForm G V m) :=
    (quadForm_pos_or_vecZero G V m g.andE₁ g.andE₂.andE₁).orE (.botE _ (live.wk.impE .hyp0)) .hyp0
  exact remove g (positive_metricGram_1x1 g.andE₁ pos).andE₂

/-- Lifting the reduced approximation gives exactly its projected squared error. -/
theorem projected_error (G P m x z : PTm n) :
    let q := rank P m m
    let u := matSub x (matMul (lift P m) z m q one) m one
    let v := matSub (matMul (rows P m) x q m one) z q one
    Γ ⊢[PRAAx] rationalEq (quadForm G (matMul P u m m one) m) (quadForm (reduced G P m) v q) := by
  intro q u v
  have eq : Γ ⊢[PRAAx] matEq (matMul P u m m one) (matMul (columns P m) v m q one) m one :=
    matEq_trans (matMul_sub_right _ _ _ _ _ _) (matEq_trans
      (matSub_congr_matEq (matEq_symm (matMul_replace_left x one (span P m)))
        (matEq_symm (matMul_assoc P (lift P m) z m m q one)))
      (matEq_symm (matMul_sub_right _ _ _ _ _ _)))
  exact matEq_at (metricGram_pullback eq (matEq_refl (metricGram G (columns P m) m q) q q))
    (le_refl one) (le_refl one)

#print axioms projected_metric
#print axioms complement_rank
#print axioms remove_one
#print axioms projected_error

end LeanProofs.IPRA.Analysis.RationalProjectionDual
