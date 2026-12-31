import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMetricTriangle
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRowSpaceSums

/-! # Operator bound for a sum with rational radii

Suppose each rectangular map pulls G back to at most R times the
square of its assigned radius times H. The pullback for the sum obeys
the same bound with any upper bound for the total radius. Only the
scalar estimate on a fixed test vector enters quantifier-free induction. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 17500

namespace LeanProofs.IPRA.Analysis.RationalSumOperator

open_ipra
open LeanProofs.IPRA.InductTactics (subst_one)
open RationalAlgebra (multiply_congr multiply_commutative multiply_associative)
open RationalArgmin (rationalLE subst_rationalLE transitive reflexive)
open RationalArithmetic (multiply subst_multiply)
open RationalBlockTriangular (matMul_zero_left)
open RationalDivision (rationalEq_of_eq rationalEq_symm rationalEq_trans)
open RationalFiniteCauchySchwarz (nonnegativeRows)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open RationalGreedySubspaceSelection (matSum subst_matSum)
open RationalIdentityMetric (sym pivots)
open RationalInnerInverse (matSum_zero_rect matSum_succ_rect)
open RationalMatrixAlgebra (matMul subst_matMul matMul_congr_left matEq_trans identityMat)
open RationalMatrixDistributivity (matMul_add_left)
open RationalMatrixScaling (scaleMat subst_scaleMat)
open RationalMatrixTraceAndProjectors (metricGram subst_metricGram)
open RationalNonnegativeFiniteSums (subst_nonnegativeRows nonnegativeRows_prefix row_nonnegative
  product_nonnegative sum_nonnegative)
open RationalOrderLaws (rationalLE_of_rationalEq rationalLE_of_rationalEq_left rationalLE_mul_nonneg
  sq_nonneg)
open RationalPositiveDefiniteEquivalence (loewnerLe subst_loewnerLe loewnerLe_at posSemiDef
  posSemiDef_at posSemiDef_of_positivePivots quadForm_metricGram quadForm_scaleMat quadForm_zero_vec)
open RationalPositiveDefiniteInverse (quadForm subst_quadForm quadForm_congr_vec)
open RationalSymmetricFactorization (symmetric positivePivots subst_symmetric subst_positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F W : PTm 2}
  {G H A m k M N i y x R K a : PTm n}

def eachRationalBound (F W : PTm 2) (N y x G H m k R : PTm n) :=
  let a := inst2 W (var 0) (Syn.shift x)
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    loewnerLe (metricGram (Syn.shift G) (inst2 F (var 0) (Syn.shift y))
      (Syn.shift m) (Syn.shift k))
      (scaleMat (multiply (Syn.shift R) (multiply a a)) (Syn.shift H) (Syn.shift k) (Syn.shift k))
      (Syn.shift k))

ipra_subst eachRationalBound [Syn.shift_subst,Syn.subst_shift,subst_loewnerLe,subst_metricGram,
  subst_inst2,subst_scaleMat,subst_multiply]

theorem eachRationalBound_at (h : Γ ⊢[PRAAx] eachRationalBound F W N y x G H m k R)
    (hi : Γ ⊢[PRAAx] lt i N) :
    let w := inst2 W i x
    Γ ⊢[PRAAx] loewnerLe (metricGram G (inst2 F i y) m k)
      (scaleMat (multiply R (multiply w w)) H k k) k := by
  dsimp only
  ipra_elim h at i with [hi] using [eachRationalBound,subst_loewnerLe,subst_metricGram,
    subst_inst2,subst_scaleMat,subst_multiply]

theorem radius_factor (R a t : PTm n) :
    Γ ⊢[PRAAx] multiply (multiply R (multiply a a)) t ≐ multiply (multiply R t) (multiply a a) :=
  ipra_chain [multiply_associative _ _ _, multiply_congr (.eqRefl _) (multiply_commutative _ _),
    (multiply_associative _ _ _).eqSymm]

theorem apply_rational_bound (v : PTm n)
    (h : Γ ⊢[PRAAx] loewnerLe (metricGram G A m k) (scaleMat (multiply R (multiply a a)) H k k) k) :
    Γ ⊢[PRAAx] rationalLE (quadForm G (matMul A v m k one) m)
      (multiply (multiply R (quadForm H v k)) (multiply a a)) :=
  rationalLE_of_rationalEq (quadForm_metricGram _ _ _ _ _)
    (rationalEq_trans (quadForm_scaleMat _ _ _ _) (rationalEq_of_eq (radius_factor _ _ _)))
    (loewnerLe_at (v := v) h)

theorem rational_sum_at (v : PTm n) (hm : Γ ⊢[PRAAx] le m M) (hk : Γ ⊢[PRAAx] le k M)
    (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (hq : Γ ⊢[PRAAx] rationalLE scalarZero (multiply R (quadForm H v k)))
    (rows : Γ ⊢[PRAAx] nonnegativeRows W N x)
    (h : Γ ⊢[PRAAx] eachRationalBound F W N y x G H m k R) :
    Γ ⊢[PRAAx] rationalLE (quadForm G (matMul (matSum F N y M) v m k one) m)
      (multiply (multiply R (quadForm H v k))
        (multiply (RationalFiniteSum.sum W N x) (RationalFiniteSum.sum W N x))) := by
  ipra_induct_upto N (le_QF _ _) using [subst_rationalLE,subst_quadForm,subst_matMul,subst_one,
    subst_matSum,subst_multiply,RationalFiniteSum.subst_sum]
  · refine rationalLE_of_rationalEq_left (rationalEq_symm ?_) (product_nonnegative _ _ hq (sq_nonneg _))
    refine rationalEq_trans (quadForm_congr_vec ?_) (quadForm_zero_vec _ _)
    exact matEq_trans (matMul_congr_left _ _ _ _ (matSum_zero_rect F y hm hk)) (matMul_zero_left _ _ _ _)
  · ipra_step [ih,hi] with [hm,hk,gs,gp,hq,rows,h] using [subst_rationalLE,subst_quadForm,subst_matMul,
      subst_one,subst_matSum,subst_multiply,RationalFiniteSum.subst_sum,subst_symmetric,subst_positivePivots,
      subst_scalarZero,subst_nonnegativeRows,subst_eachRationalBound]
    ipra_scope j _ Δ shifting [v,x]
    have na := sum_nonnegative _ _ _ (nonnegativeRows_prefix (le_of_lt hi) rows)
    have nb := row_nonnegative rows hi
    have total := rational_triangle gs gp hq na nb ih (apply_rational_bound v' (eachRationalBound_at h hi))
    have e := (RationalFiniteSum.sum_succ (Γ := Δ) W j x').eqSymm
    refine rationalLE_of_rationalEq (rationalEq_symm (quadForm_congr_vec ?_))
      (rationalEq_of_eq (multiply_congr (.eqRefl _) (multiply_congr e e))) total
    exact matEq_trans (matMul_congr_left _ _ _ _ (matSum_succ_rect F _ _ hm hk)) (matMul_add_left _ _ _ _ _ _)

theorem rational_sum_bound_at (v : PTm n) (hm : Γ ⊢[PRAAx] le m M) (hk : Γ ⊢[PRAAx] le k M)
    (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (ph : Γ ⊢[PRAAx] posSemiDef H k) (hr : Γ ⊢[PRAAx] rationalLE scalarZero R)
    (rows : Γ ⊢[PRAAx] nonnegativeRows W N x)
    (cap : Γ ⊢[PRAAx] rationalLE (RationalFiniteSum.sum W N x) K)
    (h : Γ ⊢[PRAAx] eachRationalBound F W N y x G H m k R) :
    Γ ⊢[PRAAx] rationalLE (quadForm (metricGram G (matSum F N y M) m k) v k)
      (quadForm (scaleMat (multiply R (multiply K K)) H k k) v k) := by
  have hq := product_nonnegative _ _ hr (posSemiDef_at (v := v) ph)
  have pos := sum_nonnegative W N x rows
  have bound := rationalLE_mul_nonneg hq (sq_nonneg _) (reflexive _) (rationalLE_mul_nonneg pos pos cap cap)
  exact rationalLE_of_rationalEq (rationalEq_symm (quadForm_metricGram _ _ _ _ _))
    (rationalEq_symm (rationalEq_trans (quadForm_scaleMat _ _ _ _) (rationalEq_of_eq (radius_factor _ _ _))))
    (transitive (rational_sum_at v hm hk gs gp hq rows h) bound)

theorem rational_sum_bound (hm : Γ ⊢[PRAAx] le m M) (hk : Γ ⊢[PRAAx] le k M)
    (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (ph : Γ ⊢[PRAAx] posSemiDef H k) (hr : Γ ⊢[PRAAx] rationalLE scalarZero R)
    (rows : Γ ⊢[PRAAx] nonnegativeRows W N x)
    (cap : Γ ⊢[PRAAx] rationalLE (RationalFiniteSum.sum W N x) K)
    (h : Γ ⊢[PRAAx] eachRationalBound F W N y x G H m k R) :
    Γ ⊢[PRAAx] loewnerLe (metricGram G (matSum F N y M) m k)
      (scaleMat (multiply R (multiply K K)) H k k) k := by
  unfold loewnerLe
  ipra_enter with [hm,hk,gs,gp,ph,hr,rows,cap,h] using [subst_rationalLE,subst_quadForm,
    subst_metricGram,subst_matSum,subst_scaleMat,subst_multiply,subst_symmetric,subst_positivePivots,
    RationalPositiveDefiniteEquivalence.subst_posSemiDef,subst_scalarZero,subst_nonnegativeRows,
    RationalFiniteSum.subst_sum,subst_eachRationalBound]
  exact rational_sum_bound_at _ hm hk gs gp ph hr rows cap h

theorem identity_sum_bound (hm : Γ ⊢[PRAAx] le m M) (hk : Γ ⊢[PRAAx] le k M)
    (hr : Γ ⊢[PRAAx] rationalLE scalarZero R) (rows : Γ ⊢[PRAAx] nonnegativeRows W N x)
    (cap : Γ ⊢[PRAAx] rationalLE (RationalFiniteSum.sum W N x) K)
    (h : Γ ⊢[PRAAx] eachRationalBound F W N y x (identityMat m) (identityMat k) m k R) :
    Γ ⊢[PRAAx] loewnerLe (metricGram (identityMat m) (matSum F N y M) m k)
      (scaleMat (multiply R (multiply K K)) (identityMat k) k k) k :=
  rational_sum_bound hm hk (sym m) (pivots m)
    (posSemiDef_of_positivePivots _ _ (sym k) (pivots k)) hr rows cap h

#print axioms subst_eachRationalBound
#print axioms eachRationalBound_at
#print axioms radius_factor
#print axioms apply_rational_bound
#print axioms rational_sum_at
#print axioms rational_sum_bound_at
#print axioms rational_sum_bound
#print axioms identity_sum_bound

end LeanProofs.IPRA.Analysis.RationalSumOperator
