import IPRADerivations.Foundations.GeneratedModels.FirstCoverTotal
import IPRADerivations.Foundations.GeneratedModels.TermInduction
import IPRADerivations.Foundations.TwoPrecisionDescent

/-! # A common maximum for a finite family of first covers

All prefix lengths are monotone. If one grows strictly then so does
their total. A maximizing prefix therefore works for every tag. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.GeneratedModels.FirstCover

open_ipra
open ModelCompleteness (PRAModel)
open TwoPrecisionDescent (sum_lt_of_le_and_lt)

theorem total_lt {n : ℕ} {Γ : List (Fm PTm n)} {R : PTm 3} {N t a b y : PTm n}
    (ht : Γ ⊢[PRAAx] lt t N) (hab : Γ ⊢[PRAAx] le a b)
    (rise : Γ ⊢[PRAAx] lt (length R a (pairT t y)) (length R b (pairT t y))) :
    Γ ⊢[PRAAx] lt (total R N a y) (total R N b y) := by
  refine sum_lt_of_le_and_lt (totalBody R) (totalBody R) N t (pairT b y) (pairT a y) ht ?_
    (lt_congr (total_body_at R t a y).eqSymm (total_body_at R t b y).eqSymm rise)
  ipra_enter [_hk] with [hab] using [subst_pairT]
  exact total_body_mono R _ _ hab

variable {M : PRAModel} {x : M.V} {R : PTm 3} {N i y K b t : PTm 1}

theorem total_le
    (h : ∀ t, lt t N ∈ theory M x → le (length R i (pairT t y)) K ∈ theory M x) :
    le (total R N i y) (N*K) ∈ theory M x := by
  have terms := TermHull.bounded M x
    (le (inst2 (totalBody R) (var 0) (Syn.shift (pairT i y))) (Syn.shift K))
    (le_QF _ _) N (by
      simp only [subst_le,subst_inst2,Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero]
      intro t ht
      ipra_derive [bound := h t ht]
      exact le_congr (total_body_at R t i y).eqSymm (.eqRefl _) bound)
  exact of_derivation (ipra_uses [terms]) (sum_le_uniform_bound (totalBody R) Prf.hyp0)

theorem le_of_total_max
    (maximum : ∀ j, le (total R N j y) (total R N b y) ∈ theory M x)
    (ht : lt t N ∈ theory M x) :
    ∀ i, le (length R i (pairT t y)) (length R b (pairT t y)) ∈ theory M x := by
  intro i
  ipra_derive [ht,bound := maximum (b+i)]
  ipra_rcases (lt_or_le (length R b (pairT t y)) (length R i (pairT t y))) as rise | ok
    with [ht,bound]
  · exact le_lt_absurd _ bound (total_lt ht (le_add_right b i)
      (lt_of_lt_of_le rise (FilteredEnumeration.rank_mono (keep R) (le_add_left i b) (pairT t y))))
  · exact ok

#print axioms total_lt
#print axioms total_le
#print axioms le_of_total_max

end LeanProofs.IPRA.Foundations.GeneratedModels.FirstCover
