import IPRADerivations.Analysis.RationalArithmetic.Norms.GaussianBounds.GaussianFixedKernelError

/-! # Evaluating a sum with a common factor

When the central values have a common factor w, reconstruction
reduces to a scalar sum close to one. The error is multiplied by
a bound for w. No canonical code for w is required. -/

set_option autoImplicit false
set_option maxHeartbeats 1370000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianRationalRelativeNormAlgebra

open_ipra

open GaussianRationalDistanceOrder (distance_congr distance_radius_mono_same)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalReciprocal (qone bound_congr bounded_product_one_left)
open GaussianRationalSyntheticDivision (qmul_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {f b a : PTm 2} {M x w H E Q R : PTm n}

def centralTerms (f b : PTm 2) (M x w : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift M) ⟶
    (inst2 f (var 0) (Syn.shift x) ≐ qmul (Syn.shift w) (inst2 b (var 0) (Syn.shift x))))

ipra_subst centralTerms [Syn.shift_subst,Syn.subst_shift,subst_inst2,subst_qmul]

theorem factor_center (a : PTm 2) (h : Γ ⊢[PRAAx] centralTerms f b M x w) :
    Γ ⊢[PRAAx] sum (qmul f a) M x ≐ qmul w (sum (qmul b a) M x) := by
  ipra_qsum_congr [hi]
  simp only [inst2,subst_qmul]
  exact (qmul_congr (h.allOpen.wk.impE hi) (.eqRefl _)).eqTrans
    (GaussianReciprocalHorner.qmul_associative _ _ _)

private theorem error_identity (w z : PTm n) :
    Γ ⊢[PRAAx] qsub w (qmul w z) ≐ qmul w (qsub qone z) := by ipra_gauss_eq

theorem reproducing_error (hq : Γ ⊢[PRAAx] le one Q)
    (h : Γ ⊢[PRAAx] centralTerms f b M x w) (hw : Γ ⊢[PRAAx] bounded w H one)
    (hz : Γ ⊢[PRAAx] distanceBounded qone (sum (qmul b a) M x) E Q)
    (room : Γ ⊢[PRAAx] le (H*E) R) :
    Γ ⊢[PRAAx] distanceBounded w (sum (qmul f a) M x) R Q := by
  refine distance_radius_mono_same hq room ?_
  refine distance_congr (.eqRefl _) (factor_center a h).eqSymm (.eqRefl _) (.eqRefl _) ?_
  exact bound_congr (error_identity _ _).eqSymm (.eqRefl _) (.eqRefl _)
    (bounded_product_one_left hq hw hz)

#print axioms factor_center
#print axioms reproducing_error

end LeanProofs.IPRA.Analysis.GaussianRationalRelativeNormAlgebra
