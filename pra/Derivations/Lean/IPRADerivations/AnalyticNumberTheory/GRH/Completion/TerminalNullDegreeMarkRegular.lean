import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullDegreeMarkBound
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullDegreeMarkVector

/-! A regular index in the retained range is the marked address of the
digits of its payload. Higher indices may be ignored since all exponents
are nonnegative. This invariant is closed under arbitrary addition. -/

set_option autoImplicit false
set_option maxHeartbeats 1380000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.DegreeMark

open_ipra
open TerminalFillingKronecker (totalDegree substitutedExponent zeroCounts zero_counts_total_degree
  zero_counts_exponent labelCounts label_counts_total_degree label_power_sum_as_substitution)
open TerminalFillingTraceLabelCounts (degreeCounts subst_degreeCounts)
open MonomialValue (letter letter_range letter_power)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def digits (d U x : PTm n) := degreeCounts (succ d) (payload d U x) U
ipra_subst digits [subst_degreeCounts]

def regular (d U x : PTm n) := lt x (cutoff d U) ⟶ marked d U (digits d U x) ≐ x
ipra_subst regular

theorem regular_marked (d U A : PTm n) : Γ ⊢[PRAAx] regular d U (marked d U A) := by
  unfold regular
  refine .impI ?_
  have h := marked_valid d U A (Prf.hyp0 (Γ := Γ))
  have div := marked_division _ _ _ (marked_degree_bound d U A (Prf.hyp0 (Γ := Γ)))
  exact congrAdd (h.andE₁.eqTrans div.andE₂) (congrMul (h.andE₂.eqTrans div.andE₁) (.eqRefl _))

theorem regular_of_marked {d U A x : PTm n} (eq : Γ ⊢[PRAAx] marked d U A ≐ x) :
    Γ ⊢[PRAAx] regular d U x := by
  ipra_rw [eq.eqSymm] using [subst_regular]
  exact regular_marked _ _ _

theorem regular_zero (d U : PTm n) : Γ ⊢[PRAAx] regular d U zero := by
  apply regular_of_marked (A := zeroCounts U)
  unfold marked address
  ipra_rw [zero_counts_total_degree,zero_counts_exponent]
  ipra_ring

theorem variable_mark (d U i : PTm n) (hi : Γ ⊢[PRAAx] lt i U) :
    Γ ⊢[PRAAx] marked d U (labelCounts (letter i) (succ d) one U) ≐ powerIndex d U i := by
  have h := letter_range i U hi
  exact congrAdd ((label_power_sum_as_substitution _ _ _ _ h).eqSymm.eqTrans (letter_power _ _))
    ((congrMul (label_counts_total_degree _ _ _ _ h) (.eqRefl _)).eqTrans (one_mul _))

theorem regular_power (d U i : PTm n) (hi : Γ ⊢[PRAAx] lt i U) :
    Γ ⊢[PRAAx] regular d U (powerIndex d U i) :=
  regular_of_marked (variable_mark d U i hi)

theorem regular_add (d U x y : PTm n) (hx : Γ ⊢[PRAAx] regular d U x)
    (hy : Γ ⊢[PRAAx] regular d U y) : Γ ⊢[PRAAx] regular d U (x+y) := by
  unfold regular at hx hy ⊢
  refine .impI ?_
  have h : lt (x+y) (cutoff d U) :: Γ ⊢[PRAAx] lt (x+y) (cutoff d U) := Prf.hyp0
  have ex := hx.wk.impE (lt_of_le_of_lt (le_add_right _ _) h)
  have ey := hy.wk.impE (lt_of_le_of_lt (le_add_left _ _) h)
  have eq := (marked_merge _ _ _ _).eqTrans (congrAdd ex ey)
  exact (regular_of_marked eq).impE h

#print axioms regular_marked
#print axioms regular_of_marked
#print axioms regular_zero
#print axioms variable_mark
#print axioms regular_power
#print axioms regular_add

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.DegreeMark
