import IPRADerivations.Algebra.FiniteSeries.JetMapSums
import IPRADerivations.Algebra.FiniteSeries.OccurrenceList

/-! Transport a sum of monomials occurrence by occurrence. Both lists
may have repeated addresses or addresses outside the truncation. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem jet_map_occurrences (f a c b e : PTm 2) (Q D R S p I r s x N m y z : PTm n)
    (h : Γ ⊢[PRAAx] coeffHom f Q D R S p I r s x)
    (addr : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      inst2 a (var 0) (Syn.shift y) ≐ inst2 b (var 0) (Syn.shift z)))
    (coeff : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      inst2 f (inst2 c (var 0) (Syn.shift y)) (Syn.shift x) ≐ inst2 e (var 0) (Syn.shift z))) :
    Γ ⊢[PRAAx] jetMap f N x (evalOccurrences a c Q D N m y) ≐ evalOccurrences b e p I N m z := by
  unfold evalOccurrences
  refine jet_map_sum f _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h ?_
  ipra_enter [hi] with [h] using [subst_coeffHom,subst_occurrenceData]
  refine (jet_map_congr f _ _ (occurrence_at a c _ _ _ _ _)).eqTrans
    (Prf.eqTrans ?_ (occurrence_at b e _ _ _ _ _).eqSymm)
  exact (jet_map_monomial f _ _ _ _ _ _ _ _ _ _ _ _ h).eqTrans
    (jet_monomial_congr _ _ _ (addr.allOpen.wk.impE hi) (coeff.allOpen.wk.impE hi))

#print axioms jet_map_occurrences

end LeanProofs.IPRA.Algebra.FiniteSeries
