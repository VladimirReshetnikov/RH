import IPRADerivations.Algebra.PolynomialWords.RootDegreeReading
import IPRADerivations.Algebra.PolynomialWords.FactorCount

/-! Apply the factor count to `X^m − 1` and account separately for degree zero. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open LeanProofs.ConciseIPRA
open LeanProofs.IPRA
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open PacketLanguage
open scoped Fm
open LeanProofs.ConciseIPRA.PTm (app zero succ)
open LeanProofs.IPRA.PTm (monus num pred)
open LeanProofs.ConciseIPRA.Syn (var)

variable {k : Nat} {Γ : List (Fm PTm k)}

/-! ## The factor count without the word -/

/-- For `p` passing the prime test, `p ≥ 2`, `j ≥ 1`, `m ≥ 1`: `factorSum(p, j, m, p ∸ 1) ≤ m`.
Variables: `2 = m`, `1 = p`, `0 = j`. -/
abbrev factorWordBound : Fm PTm 3 :=
  primeTest ⟶ (le (num 2) (var 1) ⟶ (le (succ zero) (var 0) ⟶ (le (succ zero) (var 2) ⟶
    le (app PacketPolynomial.factorSum (four (var 1) (var 0) (var 2) (monus (var 1) (succ zero)))) (var 2))))

/-- The factor count from its word form, in any context with the three hypotheses. -/
theorem factor_core {Δ : List (Fm PTm 3)} (hw : Δ ⊢[PRAAx] factorWordBound)
    (hpc : Δ ⊢[PRAAx] primeTest) (hp : Δ ⊢[PRAAx] le (num 2) (var 1))
    (hj : Δ ⊢[PRAAx] le (succ zero) (var 0)) :
    Δ ⊢[PRAAx] le (factorTm (var 2) (var 1) (var 0)) (var 2) := by
  refine .orE (zero_or_succ (var 2)) ?_ ?_
  · have hm : ((var 2 ≐ zero : Fm PTm 3) :: Δ) ⊢[PRAAx] var 2 ≐ zero := Prf.hyp0
    exact le_congr ((congrApp PacketPolynomial.factorSum (us := four (var 1) (var 0) zero (residueTm (var 2) (var 1)))
      (fun i => by rcases casesFour i with h | h | h | h <;> subst i <;> first | exact .eqRefl _ | exact hm)).eqTrans
      (factor_zero_degree _ _ _)).eqSymm hm.eqSymm (le_refl _)
  · have hm1 : ((var 2 ≐ succ (pred (var 2)) : Fm PTm 3) :: Δ) ⊢[PRAAx] le (succ zero) (var 2) :=
      le_congr (.eqRefl _) (Prf.hyp0 (φ := var 2 ≐ succ (pred (var 2)))).eqSymm (Order.succ_le_succ (zero_le _))
    exact le_congr (congrApp PacketPolynomial.factorSum (us := four (var 1) (var 0) (var 2) (monus (var 1) (succ zero)))
      (fun i => by rcases casesFour i with h | h | h | h <;> subst i <;>
        first | exact .eqRefl _ | exact residue_eq (var 2) (var 1) hm1 hp.wk)).eqSymm (.eqRefl _)
      (.impE (.impE (.impE (.impE hw.wk hpc.wk) hp.wk) hj.wk) hm1)

theorem factor_of_word (hw : ([] : List (Fm PTm 3)) ⊢[PRAAx] factorWordBound) :
    ([] : List (Fm PTm 3)) ⊢[PRAAx] factorBound :=
  .impI (.impI (.impI (factor_core hw.wk.wk.wk hyp2 Prf.hyp1 Prf.hyp0)))

/-- `factorWordBound`, derived in the empty context. -/
theorem factor_word_bound : ([] : List (Fm PTm 3)) ⊢[PRAAx] factorWordBound :=
  .impI (.impI (.impI (.impI (factor_budget hyp2 hyp2.wk
    (lt_of_lt_of_le (Common.monus_succ_lt (var 1) zero (Order.zero_lt_of_eq_succ (Common.pos_of_one_le (le_trans le_one_two hyp2))))
      (le_base_pw Prf.hyp0))))))

/-- `degreeBound`, derived in the empty context. -/
theorem degree_bound_closed : ([] : List (Fm PTm 3)) ⊢[PRAAx] degreeBound :=
  degree_of_factor (factor_of_word factor_word_bound)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
