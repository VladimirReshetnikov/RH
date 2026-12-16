import IPRADerivations.Foundations.FiniteHausdorff

/-! # Least positive size for a finite table of natural number labels

The size is one more than the maximum label, with zero as the empty
maximum. It bounds the labels strictly even when there are gaps. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.LabelRange

open_ipra
open FiniteQueryDemand (finiteMaximum subst_finiteMaximum finiteMaximum_at)
open FiniteHausdorff (index_lt index_le_pred maximum_bound)

variable {n : ℕ} {Γ : List (Fm PTm n)} {i N x R : PTm n}

def size (L : PTm 2) (N x : PTm n) := succ (finiteMaximum L N x)

ipra_subst size [subst_finiteMaximum]

theorem positive (L : PTm 2) (N x : PTm n) :
    Γ ⊢[PRAAx] le one (size L N x) :=
  Common.one_le_succ _

theorem label_lt (L : PTm 2) (x : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] lt (inst2 L i x) (size L N x) :=
  Order.lt_succ_of_le (finiteMaximum_at L hi)

theorem size_le (L : PTm 2) (N x : PTm n) (hR : Γ ⊢[PRAAx] le one R)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      lt (inst2 L (var 0) (Syn.shift x)) (Syn.shift R))) :
    Γ ⊢[PRAAx] le (size L N x) R := by
  refine index_lt hR (maximum_bound L N x (pred R) (.allI (.impI ?_)))
  simp only [Syn.shift, PTm.subst_pred]
  exact index_le_pred (h.allOpen.wk.impE Prf.hyp0)

#print axioms positive
#print axioms label_lt
#print axioms size_le

end LeanProofs.IPRA.Foundations.LabelRange
