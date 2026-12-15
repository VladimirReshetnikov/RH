import IPRADerivations.Foundations.KroneckerCoordinates
import IPRADerivations.Combinatorics.Multinomial.Pure
import IPRADerivations.Core.InductTactics

/-! # Multinomial coefficients supported at one coordinate -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.Combinatorics.Multinomial

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingKronecker (totalDegree)
open LeanProofs.IPRA.Foundations.KroneckerEncoding

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem before_empty (A N i : PTm n) (hi : Γ ⊢[PRAAx] lt i N)
    (h : Γ ⊢[PRAAx] entry A i ≐ totalDegree A N) :
    Γ ⊢[PRAAx] totalDegree A i ≐ zero := by
  have b := le_congr (degree_succ A i) h.eqSymm (degree_mono _ _ _ hi)
  exact le_antisymm (by ipra_le sl b) (zero_le _)

theorem point_pure (N i q : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] pureAt (pointPowers N i q) N q i :=
  pure_of_full _ _ _ _ hi ((point_powers_at _ _ _ _ hi).eqTrans
    ((congrMul (eqb_of_eq (.eqRefl _)) (.eqRefl _)).eqTrans (one_mul _))) (point_degree _ _ _ hi)

theorem pure_multinomial_one (A N q i : PTm n) (h : Γ ⊢[PRAAx] pureAt A N q i)
    (d : Γ ⊢[PRAAx] totalDegree A N ≐ q) :
    Γ ⊢[PRAAx] multinomial A N ≐ one := by
  have z := before_empty A N i h.andE₁ (h.andE₂.andE₁.eqTrans d.eqSymm)
  ipra_induct_upto N using [subst_multinomial]
  · exact multinomial_zero _
  · ipra_step [ih,hj] with [h,z] using [subst_multinomial,subst_pureAt,totalDegree]
    ipra_cases (eq_or_ne (var 0) (Syn.shift i)) as [eq,ne] with [ih,h,hj,z]
    · ipra_rw [eq] using [subst_multinomial]
      exact multinomial_first _ _ z
    exact (multinomial_skip _ _ (pure_other _ _ _ _ _ h hj ne)).eqTrans ih

#print axioms before_empty
#print axioms point_pure
#print axioms pure_multinomial_one

end LeanProofs.IPRA.Combinatorics.Multinomial
