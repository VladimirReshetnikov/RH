import IPRADerivations.Algebra.FiniteSeries.RationalRootPrefix
import IPRADerivations.Algebra.FiniteSeries.WordDegreeBounds
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.ZeroTerms

/-! # Comparing coefficients with a support test

The index used for clearing can be a total degree, independent of the
storage address. At an excluded address the rational coefficient must
actually vanish. A zero residue at just one precision would not suffice. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Analysis.RationalFiniteSum (sum)
open LeanProofs.IPRA.Analysis.RationalGaussianEmbedding (scalarZero subst_scalarZero)
open LeanProofs.IPRA.Analysis.RationalSumZero (sum_of_zero)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def scaledSlot (p k F R S X i test x a : PTm n) :=
  scaledEntry p k F R S X i x a ⋏ (neg (test ≐ zero) ⟶ x ≐ scalarZero)
omit [Coefficients] in
ipra_subst scaledSlot [subst_scaledEntry,subst_scalarZero]

theorem scaled_slot_congr {p k F R S X i test x y a b : PTm n}
    (ex : Γ ⊢[PRAAx] x ≐ y) (ea : Γ ⊢[PRAAx] a ≐ b)
    (h : Γ ⊢[PRAAx] scaledSlot p k F R S X i test y b) :
    Γ ⊢[PRAAx] scaledSlot p k F R S X i test x a := by
  ipra_rw [ex,ea] using [subst_scaledSlot]
  exact h

variable [ModularCoefficients]

theorem scaled_slot_zero {p k F R S X i test x a : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hx : Γ ⊢[PRAAx] x ≐ scalarZero)
    (ha : Γ ⊢[PRAAx] a ≐ coeffZero (pw p k) F) :
    Γ ⊢[PRAAx] scaledSlot p k F R S X i test x a := by
  have e := scaled_rational_zero p k F R S X i hp
  exact .andI (scaled_entry_congr hx ha (.andI e.andE₁ e.andE₂.eqSymm)) (.impI hx.wk)

theorem scaled_slot_off {p k F R S X i test x a : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (h : Γ ⊢[PRAAx] scaledSlot p k F R S X i test x a)
    (off : Γ ⊢[PRAAx] neg (test ≐ zero)) :
    Γ ⊢[PRAAx] x ≐ scalarZero ⋏ a ≐ coeffZero (pw p k) F := by
  have nil := h.andE₂.impE off
  refine .andI nil (h.andE₁.andE₂.eqTrans ?_)
  ipra_rw [nil] using [subst_scaledRationalAt]
  exact (scaled_rational_zero _ _ _ _ _ _ _ hp).andE₂

theorem scaled_slot_sum (f g : PTm 2) (p k F R S X i test N x y : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      scaledSlot (Syn.shift p) (Syn.shift k) (Syn.shift F) (Syn.shift R) (Syn.shift S)
        (Syn.shift X) (Syn.shift i) (Syn.shift test) (inst2 f (var 0) (Syn.shift x))
          (inst2 g (var 0) (Syn.shift y)))) :
    Γ ⊢[PRAAx] scaledSlot p k F R S X i test (sum f N x) (coeffSum g (pw p k) F N y) := by
  refine .andI (scaled_rational_sum f g _ _ _ _ _ _ _ _ _ _ hp ?_) ?_
  · exact .allI (.impI (h.allOpen.wk.impE Prf.hyp0).andE₁)
  · ipra_enter [off]
    refine sum_of_zero f N x ?_
    ipra_enter [hi] with [off] using [subst_scalarZero]
    exact (h.allOpen.wk.wk.impE hi).andE₂.impE off

#print axioms scaled_slot_congr
#print axioms scaled_slot_zero
#print axioms scaled_slot_off
#print axioms scaled_slot_sum

end LeanProofs.IPRA.Algebra.FiniteSeries
