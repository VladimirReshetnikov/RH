import IPRADerivations.Algebra.FiniteAlgebra.RationalProductLinearity
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalBinomialTransform

/-! # Binomial transforms of rational vectors

Read a coordinate before or after multiplication by a fixed element.
Both readings reduce to scalar binomial transforms. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8000

namespace LeanProofs.IPRA.Algebra.FiniteAlgebra

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry entry_congr)
open LeanProofs.IPRA.Analysis
open RationalAlgebra (add_congr multiply_congr)
open RationalBinomial (coeff subst_coeff transform)
open RationalFiniteSum (sum subst_sum)
open private product_coord_summand_at congr_rationalCoordinate from
  IPRADerivations.Algebra.FiniteAlgebra.RationalProductLinearity

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Read a coordinate of a finite sum using any program for that coordinate. -/
theorem rational_vector_sum_at (f g : PTm 2) (d N x y c : PTm n)
    (hc : Γ ⊢[PRAAx] lt c d)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      inst2 g (var 0) (Syn.shift y) ≐ entry (inst2 f (var 0) (Syn.shift x)) (Syn.shift c))) :
    Γ ⊢[PRAAx] entry (rationalVectorSum f d N x) c ≐ sum g N y := by
  ipra_induct_upto N using [subst_entry,subst_rationalVectorSum,subst_sum]
  · exact ipra_chain [
      entry_congr (rational_vector_sum_zero f d x) (.eqRefl c),
      rational_zero_at d c hc, ← RationalGaussianRealPart.rational_sum_zero g y]
  · ipra_step [ih,hi] with [hc] using [subst_entry,subst_rationalVectorSum,subst_sum]
    exact ipra_chain [
      entry_congr (rational_vector_sum_succ f _ _ _) (.eqRefl _),
      rational_add_at _ _ _ _ hc,
      add_congr ih (h.allOpen.wk2.impE hi).eqSymm,
      ← RationalFiniteSum.sum_succ g _ _]

private def binomialSummand (f : PTm 2) : PTm 2 :=
  rationalScale (fstT (var 1)) (coeff (fstT (sndT (var 1))) (var 0))
    (inst2 f (var 0) (sndT (sndT (var 1))))

private theorem binomial_summand_at (f : PTm 2) (d m x i : PTm n) :
    Γ ⊢[PRAAx] inst2 (binomialSummand f) i (pairT d (pairT m x)) ≐
      rationalScale d (coeff m i) (inst2 f i x) := by
  ipra_eval! [binomialSummand,subst_rationalScale,subst_coeff,subst_inst2]

def binomialVector (f : PTm 2) (d m x : PTm n) :=
  rationalVectorSum (binomialSummand f) d (succ m) (pairT d (pairT m x))
ipra_subst binomialVector [subst_rationalVectorSum,subst_pairT]

theorem binomial_vector_at (f g : PTm 2) (d m x y c : PTm n)
    (hc : Γ ⊢[PRAAx] lt c d)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (succ (Syn.shift m)) ⟶
      inst2 g (var 0) (Syn.shift y) ≐ entry (inst2 f (var 0) (Syn.shift x)) (Syn.shift c))) :
    Γ ⊢[PRAAx] entry (binomialVector f d m x) c ≐ transform g m y := by
  refine rational_vector_sum_at (binomialSummand f) (RationalBinomial.termBody g) d (succ m)
    (pairT d (pairT m x)) (pairT m y) c hc ?_
  ipra_enter [hi] with [hc] using [subst_pairT]
  ipra_scope i _ _ shifting [d,m,x,y,c]
  exact ipra_chain [
    RationalBinomial.term_at g m' y' i,
    multiply_congr (.eqRefl _) (h.allOpen.wk.impE hi),
    ← rational_scale_at d' (coeff m' i) (inst2 f i x') c' hc,
    ← entry_congr (binomial_summand_at f d' m' x' i) (.eqRefl c')]

theorem binomial_product_at (f g : PTm 2) (T d A m x y c : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (succ (Syn.shift m)) ⟶
      inst2 g (var 0) (Syn.shift y) ≐ rationalCoordinate (Syn.shift T) (Syn.shift d)
        (Syn.shift A) (inst2 f (var 0) (Syn.shift x)) (Syn.shift c))) :
    Γ ⊢[PRAAx] rationalCoordinate T d A (binomialVector f d m x) c ≐ transform g m y := by
  refine (rational_coordinate_vector_sum_right (binomialSummand f) T d A (succ m)
    (pairT d (pairT m x)) c).eqTrans
    (rational_sum_congr_bounded _ (RationalBinomial.termBody g) _ _ (pairT m y) ?_)
  ipra_enter [hi] using [subst_productCoordData,subst_pairT]
  ipra_scope i _ _ shifting [T,d,A,m,x,y,c]
  exact ipra_chain [
    product_coord_summand_at (binomialSummand f) T' d' A' c' (pairT d' (pairT m' x')) i,
    congr_rationalCoordinate (.eqRefl T') (.eqRefl d') (.eqRefl A')
      (binomial_summand_at f d' m' x' i) (.eqRefl c'),
    rational_coordinate_scale_right T' d' (coeff m' i) A' (inst2 f i x') c',
    multiply_congr (.eqRefl _) (h.allOpen.wk.impE hi).eqSymm,
    ← RationalBinomial.term_at g m' y' i]

#print axioms rational_vector_sum_at
#print axioms subst_binomialVector
#print axioms binomial_vector_at
#print axioms binomial_product_at

end LeanProofs.IPRA.Algebra.FiniteAlgebra
