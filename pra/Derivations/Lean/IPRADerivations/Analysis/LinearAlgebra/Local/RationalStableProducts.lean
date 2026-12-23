import IPRADerivations.Analysis.LinearAlgebra.Local.RationalStableAction
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalGreedySubspaceSelection
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalLiftChainExchange
import IPRADerivations.Foundations.SignedSums

/-! # Finite sums and products preserving one lattice

For ordered products each factor may have a different signed valuation
bound. The empty product has bound zero. No commutation is required.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.Analysis.RationalLocalLattice

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open RationalFullRankSolver (fullColumns subst_fullColumns)
open RationalGreedySubspaceSelection (matSum matSum_zero matSum_succ subst_matSum)
open RationalLiftChainExchange (matProd matProd_zero matProd_succ subst_matProd)
open RationalLiftChainExchange renaming inst1 → readAt, subst_inst1 → subst_readAt

variable {n : ℕ} {Γ : List (Fm PTm n)} {p B : PTm n}

theorem stable_sum (F : PTm 2) (N x m : PTm n) (s : ZT n) (hp : Γ ⊢[PRAAx] prime p)
    (terms : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      stableAt (Syn.shift p) (Syn.shift B) (inst2 F (var 0) (Syn.shift x))
        (Syn.shift m) ⟨Syn.shift s.pos,Syn.shift s.neg⟩)) :
    Γ ⊢[PRAAx] stableAt p B (matSum F N x m) m s := by
  ipra_binduct_upto N using [subst_stableAt,subst_matSum]
  · exact stable_congr hp (matSum_zero F x m) (stable_zero B m s hp)
  · ipra_step [ih,hi] with [hp] using [subst_prime,subst_stableAt,subst_matSum]
    exact stable_congr hp (matSum_succ F _ _ _) (stable_add hp ih (terms.allOpen.wk.wk.impE hi))

theorem stable_product (F : PTm 2) (d : PTm 1) (N x : PTm n) (s : ZB)
    (hp : Γ ⊢[PRAAx] prime p)
    (rank : Γ ⊢[PRAAx] fullColumns B (readAt d x) (readAt d x))
    (terms : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      stableAt (Syn.shift p) (Syn.shift B) (inst2 F (var 0) (Syn.shift x))
        (readAt d (Syn.shift x)) (s.val (var 0) (Syn.shift x)))) :
    Γ ⊢[PRAAx] stableAt p B (matProd F d N x) (readAt d x) (s.sum N x) := by
  ipra_binduct_upto N using [subst_stableAt,subst_matProd,subst_readAt,ZB.subst_sum]
  · ipra_rw [matProd_zero] using [subst_stableAt]
    refine stable_change ?_ (stable_identity hp rank)
    apply ZT.derive
    rw [ZB.toZ_sum_zero,ZT.toZ_ofNat,Q.mk_zero,map_zero]
  · ipra_step [ih,hi] with [hp,rank] using [subst_prime,subst_fullColumns,
      subst_stableAt,subst_matProd,subst_readAt,ZB.subst_sum]
    ipra_rw [matProd_succ] using [subst_stableAt]
    refine stable_change ?_ (stable_mul hp rank (terms.allOpen.wk.wk.impE hi) ih)
    apply ZT.derive
    rw [ZB.toZ_sum_succ,ZT.toZ_add]
    simp only [Syn.shift]
    ring

#print axioms stable_sum
#print axioms stable_product

end LeanProofs.IPRA.Analysis.RationalLocalLattice
