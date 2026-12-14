import IPRADerivations.Algebra.FiniteSeries.LinearReduction
import IPRADerivations.Algebra.FiniteSeries.JetMapOccurrences

/-! # Observe a list of monomials after summation

Preserving zero suffices on single monomials. An additive
map can then act on a whole list with repeated addresses. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.SequenceComposition (sequence_congr_bounded)
open LeanProofs.IPRA.Analysis.RationalArithmetic (select_zero select_one)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem map_monomial_of_zero (f : PTm 2) (Q D p I x N e V : PTm n)
    (h : Γ ⊢[PRAAx] inst2 f (coeffZero Q D) x ≐ coeffZero p I) :
    Γ ⊢[PRAAx] jetMap f N x (jetMonomial Q D N e V) ≐ jetMonomial p I N e (inst2 f V x) := by
  refine sequence_congr_bounded (jetMapBody f) monomialBody _ _ _ ?_
  ipra_enter [hi] with [h] using [subst_coeffZero,subst_inst2,subst_jetMonomial,subst_monomialData,subst_inst2]
  refine (jet_map_body f _ _ _).eqTrans (Prf.eqTrans ?_ (monomial_body _ _ _ _ _).eqSymm)
  ipra_scope i sh Δ shifting [e]
  ipra_cases (eq_or_ne e' i) as [same,diff] with [h,hi]
  · exact (congrInst2 f (jet_monomial_hit _ _ _ _ _ _ hi same) (.eqRefl _)).eqTrans
      (select_one _ _ _ (eqb_of_eq same)).eqSymm
  · exact (congrInst2 f (jet_monomial_miss _ _ _ _ _ _ hi diff) (.eqRefl _)).eqTrans
      (h.eqTrans (select_zero _ _ _ (eqb_of_ne diff)).eqSymm)

theorem additive_map_occurrences (f a c b e : PTm 2) (Q D p I x N m y z : PTm n)
    (h : Γ ⊢[PRAAx] additiveReduction f Q D p I x)
    (addr : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      inst2 a (var 0) (Syn.shift y) ≐ inst2 b (var 0) (Syn.shift z)))
    (coeff : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      inst2 f (inst2 c (var 0) (Syn.shift y)) (Syn.shift x) ≐ inst2 e (var 0) (Syn.shift z))) :
    Γ ⊢[PRAAx] jetMap f N x (evalOccurrences a c Q D N m y) ≐ evalOccurrences b e p I N m z := by
  unfold evalOccurrences
  refine additive_map_sum f _ _ _ _ _ _ _ _ _ _ _ h ?_
  ipra_enter [hi] with [h] using [subst_additiveReduction,subst_occurrenceData]
  refine (jet_map_congr f _ _ (occurrence_at a c _ _ _ _ _)).eqTrans
    (Prf.eqTrans ?_ (occurrence_at b e _ _ _ _ _).eqSymm)
  exact (map_monomial_of_zero f _ _ _ _ _ _ _ _ h.andE₁).eqTrans
    (jet_monomial_congr _ _ _ (addr.allOpen.wk.impE hi) (coeff.allOpen.wk.impE hi))

#print axioms map_monomial_of_zero
#print axioms additive_map_occurrences

end LeanProofs.IPRA.Algebra.FiniteSeries
