import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClearingSum
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalSelectedColumns

/-! # Clearing a variable number of column blocks

An internal bounded induction puts together the separate clearing
allowances for consecutive blocks of equal width. Both the number of
blocks and their width may be zero. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7600

namespace LeanProofs.IPRA.Analysis.RationalLocalClearing

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open RationalBlockMatrices (subMat subst_subMat)
open RationalBlockTriangular (matEq_hcatMat)
open RationalMatrixAlgebra
open RationalLocalSmith (minNat_le_right)
open RationalLocalDefect (matEq_hcat_subMat)
open RationalLocalOptimalCarry (clearCost_congr_matEq)
open RationalOrthogonalBasis (subMat_full)
open private subMat_subMat from IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalDefect

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem clearCost_empty (p W m : PTm n) :
    Γ ⊢[PRAAx] clearCost p W m zero ≐ zero := by
  unfold clearCost
  ipra_rw [le_antisymm (minNat_le_right m zero) (zero_le _)]
  exact sum_zero _ _

theorem prefix_split (W m i k : PTm n) :
    Γ ⊢[PRAAx] matEq (subMat W zero zero m (i+k))
      (RationalBlockMatrices.hcatMat (subMat W zero zero m i) (subMat W zero i m k) m i k)
      m (i+k) := by
  have h (j d : PTm n) (fit : Γ ⊢[PRAAx] le (j+d) (i+k)) :
      Γ ⊢[PRAAx] matEq (subMat (subMat W zero zero m (i+k)) zero j m d)
        (subMat W zero j m d) m d := by
    have t := subMat_subMat W zero zero m (i+k) zero j m d
      (le_congr (zero_add m).eqSymm (.eqRefl _) (le_refl m)) fit
    ipra_rw [zero_add zero,zero_add j] at t using [subst_matEq,subst_subMat]
    exact t
  exact matEq_trans (matEq_hcat_subMat _ m i k) (matEq_hcatMat
    (h zero i (le_congr (zero_add i).eqSymm (.eqRefl _) (le_add_right i k))) (h i k (le_refl _)))

theorem prefix_clearCost (p W m i k : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] le (clearCost p (subMat W zero zero m (i+k)) m (i+k))
      (clearCost p (subMat W zero zero m i) m i + clearCost p (subMat W zero i m k) m k) :=
  le_congr (clearCost_congr_matEq p _ _ m (i+k) hp (prefix_split W m i k)).eqSymm
    (.eqRefl _) (clearCost_hcat p _ _ m i k hp)

def blockAllowances (p W m k t e : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift t) ⟶
    le (clearCost (Syn.shift p)
      (subMat (Syn.shift W) zero (Syn.shift k*var 0) (Syn.shift m) (Syn.shift k))
      (Syn.shift m) (Syn.shift k)) (Syn.shift e))

ipra_subst blockAllowances [subst_clearCost,subst_subMat,Syn.subst_shift,Syn.shift_subst]

theorem block_at {p W m k t e j : PTm n}
    (cost : Γ ⊢[PRAAx] blockAllowances p W m k t e) (hi : Γ ⊢[PRAAx] lt j t) :
    Γ ⊢[PRAAx] le (clearCost p (subMat W zero (k*j) m k) m k) e := by
  ipra_elim cost at j with [hi] using [blockAllowances,subst_clearCost,subst_subMat]

theorem clearCost_blocks (p W m k t e : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (cost : Γ ⊢[PRAAx] blockAllowances p W m k t e) :
    Γ ⊢[PRAAx] le (clearCost p W m (k*t)) (e*t) := by
  refine le_congr (clearCost_congr_matEq p _ W m (k*t) hp (subMat_full W m (k*t))) (.eqRefl _) ?_
  ipra_induct_upto t using [subst_clearCost,subst_subMat]
  · ipra_rw [mul_zero k,mul_zero e,clearCost_empty] using [subst_clearCost,subst_subMat]
    exact le_refl _
  · ipra_step [ih,hi] with [hp,cost] using [subst_prime,subst_blockAllowances,subst_clearCost,subst_subMat]
    ipra_scope j sh Δ shifting [p,W,m,k,e]
    ipra_rw [mul_succ k' j,mul_succ e' j] using [subst_clearCost,subst_subMat]
    exact le_trans (prefix_clearCost p' W' m' (k'*j) k' hp) (Common.add_le_add ih (block_at cost hi))

#print axioms clearCost_blocks

end LeanProofs.IPRA.Analysis.RationalLocalClearing
