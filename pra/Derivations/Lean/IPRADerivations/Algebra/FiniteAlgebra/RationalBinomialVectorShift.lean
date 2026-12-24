import IPRADerivations.Algebra.FiniteAlgebra.RationalBinomialVector
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalBinomialPascal
import IPRADerivations.Core.BindTactic

/-! # Pascal's rule for the binomial transform of rational vectors

Each coordinate satisfies the scalar rule. The last addition packs
each transform as a vector of the given dimension, so coordinate
equality determines the entire output code. -/

set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 10000

namespace LeanProofs.IPRA.Algebra.FiniteAlgebra

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry entry_congr)
open LeanProofs.IPRA.Foundations.SequenceComposition (packed_vectors_eq_of_entries)
open LeanProofs.IPRA.Analysis
open RationalAlgebra (add_congr)
open RationalBinomial (transform transform_pascal)
open private binomialSummand from IPRADerivations.Algebra.FiniteAlgebra.RationalBinomialVector

variable {n : ℕ} {Γ : List (Fm PTm n)}

def binomialEntry (f : PTm 2) : PTm 2 :=
  entry (inst2 f (var 0) (sndT (var 1))) (fstT (var 1))

theorem binomial_entry_at (f : PTm 2) (i c x : PTm n) :
    Γ ⊢[PRAAx] inst2 (binomialEntry f) i (pairT c x) ≐ entry (inst2 f i x) c := by
  ipra_eval! [binomialEntry,subst_entry,subst_inst2]

theorem binomial_vector_entry (f : PTm 2) (d m x c : PTm n) (hc : Γ ⊢[PRAAx] lt c d) :
    Γ ⊢[PRAAx] entry (binomialVector f d m x) c ≐ transform (binomialEntry f) m (pairT c x) := by
  refine binomial_vector_at f (binomialEntry f) d m x (pairT c x) c hc ?_
  ipra_enter [_hi] using [subst_pairT]
  exact binomial_entry_at f _ _ _

theorem binomial_vector_eq_of_entries (f g : PTm 2) (d m k x y : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift d) ⟶
      entry (Syn.shift (binomialVector f d m x)) (var 0) ≐
      entry (Syn.shift (binomialVector g d k y)) (var 0))) :
    Γ ⊢[PRAAx] binomialVector f d m x ≐ binomialVector g d k y := by
  have a := rational_vector_sum_succ (Γ := Γ) (binomialSummand f) d m (pairT d (pairT m x))
  have b := rational_vector_sum_succ (Γ := Γ) (binomialSummand g) d k (pairT d (pairT k y))
  refine ipra_chain [a, ?_, ← b]
  refine packed_vectors_eq_of_entries d _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  refine .allImpI ?_
  exact ipra_chain [← entry_congr a.shift.wk (.eqRefl _), h.allImpOpen,
    entry_congr b.shift.wk (.eqRefl _)]

theorem binomial_vector_pascal_at (f g : PTm 2) (d m x y c : PTm n)
    (hc : Γ ⊢[PRAAx] lt c d)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (succ (Syn.shift m)) ⟶
      inst2 g (var 0) (Syn.shift y) ≐ rationalAdd (Syn.shift d)
        (inst2 f (succ (var 0)) (Syn.shift x)) (inst2 f (var 0) (Syn.shift x)))) :
    Γ ⊢[PRAAx] entry (binomialVector f d (succ m) x) c ≐ entry (binomialVector g d m y) c := by
  refine ipra_chain [binomial_vector_entry f d (succ m) x c hc,
    transform_pascal (binomialEntry f) (binomialEntry g) m (pairT c x) (pairT c y) ?_,
    ← binomial_vector_entry g d m y c hc]
  ipra_bind i hi with [hc] shifting [d,c,x,y] using [subst_pairT]
  exact ipra_chain [binomial_entry_at g i c' y',
    entry_congr (h.allOpen.wk.impE hi) (.eqRefl c'), rational_add_at d' _ _ c' hc,
    ← add_congr (binomial_entry_at f (succ i) c' x') (binomial_entry_at f i c' x')]

theorem binomial_vector_pascal (f g : PTm 2) (d m x y : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (succ (Syn.shift m)) ⟶
      inst2 g (var 0) (Syn.shift y) ≐ rationalAdd (Syn.shift d)
        (inst2 f (succ (var 0)) (Syn.shift x)) (inst2 f (var 0) (Syn.shift x)))) :
    Γ ⊢[PRAAx] binomialVector f d (succ m) x ≐ binomialVector g d m y := by
  refine binomial_vector_eq_of_entries f g d (succ m) m x y ?_
  ipra_bind c hc with [h] shifting [d,m,x,y] using [subst_binomialVector,subst_rationalAdd,
    subst_inst2,InductTactics.subst_up_shift_raw]
  exact binomial_vector_pascal_at f g d' m' x' y' c hc h

#print axioms binomial_entry_at
#print axioms binomial_vector_entry
#print axioms binomial_vector_eq_of_entries
#print axioms binomial_vector_pascal_at
#print axioms binomial_vector_pascal

end LeanProofs.IPRA.Algebra.FiniteAlgebra
