import IPRADerivations.Algebra.FiniteAlgebra.CyclicBinomialProduct
import IPRADerivations.Algebra.FiniteAlgebra.RationalBinomialVectorShift

/-! # Fixed left multiplication commutes with the binomial transform

The proof works for any multiplication tensor. It uses the final
addition of the vector sum to recover equality of the packed codes. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 10000

namespace LeanProofs.IPRA.Algebra.FiniteAlgebra

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry entry_congr)
open LeanProofs.IPRA.Foundations.SequenceComposition (packed_vectors_eq_of_entries)
open LeanProofs.IPRA.Analysis.RationalArithmetic (add)
open private vectorBody from IPRADerivations.Algebra.FiniteAlgebra.RationalProducts
open private binomialSummand from IPRADerivations.Algebra.FiniteAlgebra.RationalBinomialVector

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Compare a packed product and a packed sum through their coordinates. -/
theorem rational_product_eq_add (T d X Y U V : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift d) ⟶
      rationalCoordinate (Syn.shift T) (Syn.shift d) (Syn.shift X) (Syn.shift Y) (var 0) ≐
        add (entry (Syn.shift U) (var 0)) (entry (Syn.shift V) (var 0)))) :
    Γ ⊢[PRAAx] rationalProduct T d X Y ≐ rationalAdd d U V := by
  refine packed_vectors_eq_of_entries d _ _ ⟨vectorBody,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_bind c hc shifting [T,d,X,Y,U,V] using [subst_rationalProduct,subst_rationalAdd]
  exact ipra_chain [rational_product_at T' d' X' Y' c hc, h.allOpen.wk.impE hc,
    ← rational_add_at d' U' V' c hc]

theorem rational_binomial_projection_at (f g : PTm 2) (T d m E x y c : PTm n)
    (hc : Γ ⊢[PRAAx] lt c d)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (succ (Syn.shift m)) ⟶
      inst2 g (var 0) (Syn.shift y) ≐ rationalProduct (Syn.shift T) (Syn.shift d)
        (Syn.shift E) (inst2 f (var 0) (Syn.shift x)))) :
    Γ ⊢[PRAAx] entry (binomialVector g d m y) c ≐ rationalCoordinate T d E (binomialVector f d m x) c := by
  refine ipra_chain [binomial_vector_entry g d m y c hc,
    ← binomial_product_at f (binomialEntry g) T d E m x (pairT c y) c ?_]
  ipra_bind i hi with [hc] shifting [T,d,E,x,y,c] using [subst_pairT]
  exact ipra_chain [binomial_entry_at g i c' y', entry_congr (h.allOpen.wk.impE hi) (.eqRefl c'),
    rational_product_at T' d' E' (inst2 f i x') c' hc]

theorem rational_binomial_projection (f g : PTm 2) (T d m E x y : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (succ (Syn.shift m)) ⟶
      inst2 g (var 0) (Syn.shift y) ≐ rationalProduct (Syn.shift T) (Syn.shift d)
        (Syn.shift E) (inst2 f (var 0) (Syn.shift x)))) :
    Γ ⊢[PRAAx] binomialVector g d m y ≐ rationalProduct T d E (binomialVector f d m x) := by
  have packed := rational_vector_sum_succ (Γ := Γ) (binomialSummand g) d m (pairT d (pairT m y))
  refine ipra_chain [packed, ← rational_product_eq_add T d E (binomialVector f d m x) _ _ ?_]
  ipra_bind c hc with [h,packed] shifting [T,d,m,E,x,y] using [subst_binomialVector,
    subst_rationalProduct,subst_rationalVectorSum,subst_rationalAdd,subst_inst2,subst_pairT,
    InductTactics.subst_up_shift_raw]
  exact ipra_chain [← rational_binomial_projection_at f g T' d' m' E' x' y' c hc h,
    entry_congr packed (.eqRefl c), rational_add_at d' _ _ c hc]

namespace CyclicBinomial

theorem binomial_projection (f g : PTm 2) (d m E x y : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (succ (Syn.shift m)) ⟶
      inst2 g (var 0) (Syn.shift y) ≐ rationalProduct (cyclicTensor (Syn.shift d)) (Syn.shift d)
        (Syn.shift E) (inst2 f (var 0) (Syn.shift x)))) :
    Γ ⊢[PRAAx] binomialVector g d m y ≐
      rationalProduct (cyclicTensor d) d E (binomialVector f d m x) := by
  apply rational_binomial_projection f g (cyclicTensor d) d m E x y
  simpa only [Syn.shift,subst_cyclicTensor] using h

end CyclicBinomial

#print axioms rational_product_eq_add
#print axioms rational_binomial_projection_at
#print axioms rational_binomial_projection
#print axioms CyclicBinomial.binomial_projection

end LeanProofs.IPRA.Algebra.FiniteAlgebra
