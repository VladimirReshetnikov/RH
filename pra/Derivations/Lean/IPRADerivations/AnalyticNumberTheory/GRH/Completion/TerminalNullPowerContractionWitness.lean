import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPrecisionModel

/-! A positive total degree has a concrete witness. Scanning for the last
nonzero coordinate suffices even when the length is nonstandard. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalModelNumerals (Generated)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open TerminalFillingKronecker (totalDegree)

private theorem witness_step (A v k : PTm n)
    (ih : Γ ⊢[PRAAx] totalDegree A v ≐ succ k ⟶
      lt (lastPositive A v) v ⋏ le one (entry A (lastPositive A v)))
    (h : Γ ⊢[PRAAx] totalDegree A (succ v) ≐ succ k) :
    Γ ⊢[PRAAx] lt (lastPositive A (succ v)) (succ v) ⋏
      le one (entry A (lastPositive A (succ v))) := by
  ipra_cases (eq_or_ne (entry A v) zero) as [hz,nz] with [ih,h]
  · have e := (degree_succ A v).eqTrans ((congrAdd (.eqRefl _) hz).eqTrans (add_zero _))
    have prev := ih.impE (e.eqSymm.eqTrans h)
    ipra_rw [last_skip A v hz] using [subst_entry]
    exact .andI (le_trans prev.andE₁ (le_succ_self _)) prev.andE₂
  ipra_rw [last_take A v nz] using [subst_entry]
  exact .andI (le_refl _) (OrderTactics.one_le_of_ne_zero nz)

theorem degree_witness_prf (A N k : PTm n) (degree : Γ ⊢[PRAAx] totalDegree A N ≐ succ k) :
    Γ ⊢[PRAAx] lt (lastPositive A N) N ⋏ le one (entry A (lastPositive A N)) := by
  refine Prf.impE ?_ degree
  ipra_induct_upto N (by exact ⟨trivial,lt_QF _ _,le_QF _ _⟩)
    using [totalDegree,subst_lastPositive,subst_entry]
  · exact .impI (.botE _ (succ_ne_zero (a := k) (Prf.hyp0.eqSymm.eqTrans (degree_zero A))))
  · ipra_step [ih,_hi] using [totalDegree,subst_lastPositive,subst_entry]
    exact .impI (witness_step _ _ _ ih.wk Prf.hyp0)

variable {M : PRAModel} {x : M.V}

theorem degree_witness (_gen : Generated M x) (A N k : PTm 1)
    (degree : (totalDegree A N ≐ succ k) ∈ theory M x) :
    ∃ v : PTm 1, lt v N ∈ theory M x ∧ le one (entry A v) ∈ theory M x := by
  have ctx := prepend degree (by simp [Uses] : Uses (theory M x) [])
  exact ⟨lastPositive A N, close (maximal M x) ctx (degree_witness_prf A N k (item ctx 0))⟩

theorem digit_alternative (A v : PTm 1) :
    (entry A v ≐ zero) ∈ theory M x ∨ le one (entry A v) ∈ theory M x := by
  have nil : Uses (theory M x) [] := by simp [Uses]
  have split : (entry A v ≐ zero) ∈ theory M x ∨ neg (entry A v ≐ zero) ∈ theory M x :=
    close (maximal M x) nil (eq_or_ne (entry A v) zero)
  rcases split with hz | ne
  · exact .inl hz
  have ctx := prepend ne nil
  exact .inr (close (maximal M x) ctx (OrderTactics.one_le_of_ne_zero (item ctx 0)))

#print axioms degree_witness_prf
#print axioms degree_witness
#print axioms digit_alternative

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
