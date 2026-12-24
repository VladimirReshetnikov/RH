import IPRADerivations.Algebra.FiniteAlgebra.CyclicBinomialNumeral
import IPRADerivations.Algebra.FiniteAlgebra.CyclicBinomialProduct

/-! # Expanding a cyclic binomial product at a fixed degree

The two input families remain arbitrary programs with independent
parameters. Equality at all coordinates below the dimension suffices
for equality in the quotient ring. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 10000

namespace LeanProofs.IPRA.Algebra.FiniteAlgebra.CyclicRing

open_ipra
open LeanProofs.IPRA.Analysis.RationalDivision (recode_eq_of_rationalEq rationalEq_of_eq)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry entry_congr)
open LeanProofs.IPRA.Foundations.SequenceComposition (packed_vectors_eq_of_entries)
open LeanProofs.IPRA.Combinatorics.Binomial (monus_numeral)
open LeanProofs.IPRA.PTm (num)
open CyclicBinomial (args subst_args diagonal diagonal_at product)
open private vectorBody from IPRADerivations.Algebra.FiniteAlgebra.RationalProducts

variable {n : ℕ} {Γ : List (Fm PTm n)} {d c : PTm n}

theorem of_entries {X Y : PTm n}
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift d) ⟶
      entry (Syn.shift X) (var 0) ≐ entry (Syn.shift Y) (var 0))) :
    ofVector Γ d X = ofVector Γ d Y := by
  refine (of_eq Γ d).2 (packed_vectors_eq_of_entries d _ _ ⟨vectorBody,_,rfl⟩ ⟨vectorBody,_,rfl⟩ ?_)
  ipra_enter [hi] using [subst_reduce]
  exact ipra_chain [reduce_at _ hi,
    recode_eq_of_rationalEq (rationalEq_of_eq (h.allOpen.wk.impE hi)), ← reduce_at _ hi]

def factors (f g : PTm 2) : PTm 2 :=
  let a : PTm 2 := fstT (var 1)
  let b : PTm 2 := sndT (var 1)
  times (fstT a) (inst2 f (var 0) (fstT b)) (inst2 g (monus (sndT a) (var 0)) (sndT b))

theorem factors_at (f g : PTm 2) (d m x y i : PTm n) :
    Γ ⊢[PRAAx] inst2 (factors f g) i (args d m x y) ≐
      times d (inst2 f i x) (inst2 g (monus m i) y) := by
  ipra_eval! [factors,args,subst_times,subst_inst2]

def convolution (f g : PTm 2) (d m x y : PTm n) :=
  binomialVector (factors f g) d m (args d m x y)
ipra_subst convolution [subst_binomialVector,subst_args]

theorem convolution_at (f g : PTm 2) (m x y : PTm n) (hc : Γ ⊢[PRAAx] lt c d) :
    Γ ⊢[PRAAx] entry (convolution f g d m x y) c ≐ product f g d c m x y := by
  refine binomial_vector_at (factors f g) (diagonal f g) d m _ _ c hc ?_
  ipra_bind i _hi with [hc] shifting [d,c,m,x,y] using [subst_pairT,subst_args]
  exact ipra_chain [diagonal_at f g d' c' m' x' y' i,
    ← rational_product_at _ _ _ _ _ hc, ← entry_congr (factors_at f g d' m' x' y' i) (.eqRefl c')]

theorem of_convolution (Γ : List (Fm PTm n)) (f g : PTm 2) (d x y : PTm n) (m : ℕ) :
    ofVector Γ d (convolution f g d (num m) x y) =
      ∑ j ∈ Finset.range (m+1), (m.choose j : Carrier Γ d) *
        (ofVector Γ d (inst2 f (num j) x) * ofVector Γ d (inst2 g (num (m-j)) y)) := by
  unfold convolution
  rw [of_binomial]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  have diff := congrInst2 g (monus_numeral (Γ := Γ) m j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
    (.eqRefl y)
  rw [of_congr Γ d (factors_at f g d (num m) x y (num j)),of_times,of_congr Γ d diff]

#print axioms of_entries
#print axioms factors_at
#print axioms convolution_at
#print axioms of_convolution

end LeanProofs.IPRA.Algebra.FiniteAlgebra.CyclicRing
