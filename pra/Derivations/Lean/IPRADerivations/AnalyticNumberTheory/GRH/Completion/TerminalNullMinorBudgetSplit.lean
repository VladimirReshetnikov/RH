import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorBudgetProduct

/-! Preserve two separate fees for each term of a product. This
keeps the determinant and filling costs independent through both sums. -/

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

theorem split_product (A B C : PTm 2) (p N y t w : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      priced (Syn.shift p) (inst2 A (var 0) (Syn.shift y))
        (inst2 B (var 0) (Syn.shift t) + inst2 C (var 0) (Syn.shift w)))) :
    Γ ⊢[PRAAx] priced p (qprod A N y) (ap2 (sumF B) N t + ap2 (sumF C) N w) := by
  ipra_induct_upto N (priced_qf _ _ _) using [subst_priced,subst_qprod]
  · exact priced_congr (product_zero _ _) ((congrAdd (sum_zero _ _) (sum_zero _ _)).eqTrans
      (add_zero _)) (priced_one _ hp)
  · ipra_step [ih,hi] with [hp] using [Fermat.subst_prime,subst_priced,subst_qprod]
    refine priced_congr ((product_succ _ _ _).eqTrans
      (GaussianRationalPowerAlgebra.qmul_commutative _ _)) ?_
      (priced_mul hp (product_canonical _ _ _) (h.allOpen.wk.wk.impE hi) ih)
    refine (congrAdd (sum_succ' B _ _) (sum_succ' C _ _)).eqTrans ?_
    simp only [Syn.shift]
    ipra_ring

variable {M : PRAModel} {x : M.V}

theorem split_in_model (g : Generated M x) (A B C : PTm 2) (p N y t w : PTm 1)
    (hp : prime p ∈ theory M x)
    (h : ∀ i : PTm 1, lt i N ∈ theory M x →
      priced p (inst2 A i y) (inst2 B i t + inst2 C i w) ∈ theory M x) :
    priced p (qprod A N y) (ap2 (sumF B) N t + ap2 (sumF C) N w) ∈ theory M x := by
  have f : Fm.all (lt (var 0) (Syn.shift N) ⟶
      priced (Syn.shift p) (inst2 A (var 0) (Syn.shift y))
        (inst2 B (var 0) (Syn.shift t) + inst2 C (var 0) (Syn.shift w))) ∈ theory M x := by
    rw [all_iff g]
    simp only [Fm.subst_imp,subst_lt,subst_priced,PTm.subst_add,subst_inst2,Syn.subst_inst_shift,
      Syn.subst_var,Syn.inst_zero]
    exact h
  have ctx := prepend hp (prepend f (by simp [Uses] : Uses (theory M x) []))
  exact close (maximal M x) ctx (split_product A B C p N y t w (item ctx 0) (item ctx 1))

#print axioms split_product
#print axioms split_in_model

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorBudget
