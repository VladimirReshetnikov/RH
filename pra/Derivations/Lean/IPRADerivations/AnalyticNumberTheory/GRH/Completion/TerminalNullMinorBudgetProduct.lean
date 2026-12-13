import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorBudgetOrder

/-! Sum the given local orders when multiplying the corresponding
Gaussian entries. The two tables can use different parameters. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorBudget

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open Primes (prime)
open RationalPrimeValuation (nonzero subst_nonzero subst_value)
open Blend (realNonzero subst_realNonzero)
local notation "ν" => RationalPrimeValuation.value
open GaussianRationalHorner (qmul canonical)
open GaussianRationalSyntheticDivision (qone qmul_congr)
open GaussianRationalFiniteProduct (product_canonical qprod subst_qprod product_zero product_succ)
open RationalGaussianEmbedding (canonical_axis_roundtrip)
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalModelInstances (all_iff)
open TerminalModelNumerals (Generated)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem priced_one (p : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] priced p qone zero := by
  refine priced_congr ?_ (.eqRefl _) (priced_power p zero hp)
  exact RationalGaussianEmbedding.embed_one.eqSymm.eqTrans (visible_congr (pw_zero p).eqSymm)

theorem priced_product (A B : PTm 2) (p N y t : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      priced (Syn.shift p) (inst2 A (var 0) (Syn.shift y)) (inst2 B (var 0) (Syn.shift t)))) :
    Γ ⊢[PRAAx] priced p (qprod A N y) (ap2 (sumF B) N t) := by
  ipra_induct_upto N (priced_qf _ _ _) using [subst_priced,subst_qprod]
  · exact priced_congr (product_zero _ _) (sum_zero _ _) (priced_one _ hp)
  · ipra_step [ih,hi] with [hp] using [Fermat.subst_prime,subst_priced,subst_qprod]
    refine priced_congr ((product_succ _ _ _).eqTrans
      (GaussianRationalPowerAlgebra.qmul_commutative _ _))
      ((sum_succ' _ _ _).eqTrans (add_comm _ _)) ?_
    exact priced_mul hp (product_canonical _ _ _) (h.allOpen.wk.wk.impE hi) ih

variable {M : PRAModel} {x : M.V}

theorem product_in_model (g : Generated M x) (A B : PTm 2) (p N y t : PTm 1)
    (hp : prime p ∈ theory M x)
    (h : ∀ i : PTm 1, lt i N ∈ theory M x → priced p (inst2 A i y) (inst2 B i t) ∈ theory M x) :
    priced p (qprod A N y) (ap2 (sumF B) N t) ∈ theory M x := by
  have f : Fm.all (lt (var 0) (Syn.shift N) ⟶
      priced (Syn.shift p) (inst2 A (var 0) (Syn.shift y)) (inst2 B (var 0) (Syn.shift t)))
      ∈ theory M x := by
    rw [all_iff g]
    simp only [Fm.subst_imp,subst_lt,subst_priced,subst_inst2,Syn.subst_inst_shift,
      Syn.subst_var,Syn.inst_zero]
    exact h
  have ctx := prepend hp (prepend f (by simp [Uses] : Uses (theory M x) []))
  exact close (maximal M x) ctx (priced_product A B p N y t (item ctx 0) (item ctx 1))

#print axioms priced_one
#print axioms priced_product
#print axioms product_in_model

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorBudget
