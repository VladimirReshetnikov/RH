import IPRADerivations.Algebra.FiniteSeries.WordOccurrences

/-! # Overflow and the unit in finite lists of monomials -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.KroneckerDegrees

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- A degree above the cutoff puts every address beyond the table,
even if the low part is not itself a valid exponent word. -/
theorem word_index_overflow (d U e h : PTm n) (hd : Γ ⊢[PRAAx] lt d h) :
    Γ ⊢[PRAAx] le (wordLength d U) (wordIndex d U e h) :=
  le_trans (mul_le_mul_left (wordBlock d U) hd) (le_add_right _ _)

variable [Coefficients]

theorem word_table_zero (d U q F : PTm n) :
    Γ ⊢[PRAAx] wordTable d U q F (jetZero q F (wordBlock d U)) ≐ jetZero q F (wordLength d U) := by
  ipra_rw [(jet_monomial_zero q F (wordBlock d U) zero).eqSymm] using [subst_wordTable]
  exact (word_table_monomial _ _ _ _ _ _ _ (word_zero _ _) (zero_le _)).eqTrans
    (jet_monomial_zero _ _ _ _)

/-- A list contributes the zero table if every occurrence lies beyond
the retained positions. -/
theorem eval_occurrences_overflow (a c : PTm 2) (q F N m x : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      le (Syn.shift N) (inst2 a (var 0) (Syn.shift x)))) :
    Γ ⊢[PRAAx] evalOccurrences a c q F N m x ≐ jetZero q F N := by
  unfold evalOccurrences
  refine .eqTrans ?_ (jet_sum_zero (occurrenceBody a c) q F N (occurrenceData q F N x))
  refine jet_sum_extend _ _ _ _ _ _ _ hq (zero_le _) ?_
  ipra_enter [hi,_lo] using [subst_occurrenceData]
  exact (occurrence_at _ _ _ _ _ _ _).eqTrans (jet_monomial_out _ _ _ _ _ (h.allOpen.wk2.impE hi))

/-- The singleton list at address zero with multiplicity one evaluates
to the unit table. -/
theorem eval_occurrences_unit (a c : PTm 2) (q F R S N x : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (ha : Γ ⊢[PRAAx] inst2 a zero x ≐ zero)
    (hc : Γ ⊢[PRAAx] inst2 c zero x ≐ coeffScale q F one (coeffUnit q F R S)) :
    Γ ⊢[PRAAx] evalOccurrences a c q F N one x ≐ jetUnit q F R S N := by
  have pos := le_trans Common.one_le_two hq
  have sq := unit_square q F R S hq hF hR
  have coeff := hc.eqTrans ((scalar_right_congr _ _ _ sq.eqSymm).eqTrans
    ((one_product _ _ _ _ _ _ pos).eqTrans sq))
  have unit := jet_unit_one q F R S N hq hF hR
  unfold evalOccurrences
  refine .eqTrans ?_ unit
  refine jet_sum_one _ _ _ _ _ _ _ pos ?_
  refine (occurrence_at _ _ _ _ _ _ _).eqTrans ((jet_monomial_congr _ _ _ ha coeff).eqTrans ?_)
  exact (jet_monomial_const _ _ _ _).eqTrans unit.eqSymm

#print axioms word_index_overflow
#print axioms word_table_zero
#print axioms eval_occurrences_overflow
#print axioms eval_occurrences_unit

end LeanProofs.IPRA.Algebra.FiniteSeries
