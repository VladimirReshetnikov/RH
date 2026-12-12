import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeDirectComputed

/-! Choose a single replacement of a basis column by an image
column. If the trial matrix is singular, use the current basis. -/

set_option autoImplicit false
set_option maxHeartbeats 325000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeDescent

open_ipra exports
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs subst_zabs)
open LeanProofs.IPRA.Signum (sg)
open Primes (prime)
open RationalArithmetic (select select_one select_zero subst_select)
open RationalPrimeValuation (nonzero value subst_nonzero subst_value)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)
open RationalMatrixProductDeterminant (product subst_product)
open RationalSupMetric (numeratorOf subst_numeratorOf)
open TerminalLocalReplacement (replace subst_replace)
open TerminalNewtonPrefix (subst_zle)
open TerminalIndexedCompanion (unit subst_unit)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def trial (B D m u : PTm n) := replace B D m (quo u m) (rem u m)
def safe (B D m u : PTm n) :=
  let T := trial B D m u
  select (sg (zabs (numeratorOf (determinant T m)))) B T
def order (p B m : PTm n) := value p (determinant B m)

ipra_subst trial
ipra_subst safe [sg]
ipra_subst order

theorem address (B D m i j : PTm n) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] trial B D m (m*i+j) ≐ replace B D m i j := by
  have t := div_mod_unique_at (Common.pos_of_one_le (le_trans (Common.one_le_succ j) hj))
    (Prf.eqRefl (m*i+j)) hj
  unfold trial
  ipra_rw [t.andE₁,t.andE₂]

theorem safe_at (B D m u : PTm n)
    (hn : Γ ⊢[PRAAx] nonzero (determinant (trial B D m u) m)) :
    Γ ⊢[PRAAx] safe B D m u ≐ trial B D m u :=
  select_one _ _ _ (Common.sg_of_one_le hn)

theorem alternatives (B D m u : PTm n) :
    Γ ⊢[PRAAx] (safe B D m u ≐ B ⋎
      (safe B D m u ≐ trial B D m u ⋏ nonzero (determinant (trial B D m u) m))) := by
  ipra_cases (lt_or_le zero (zabs (numeratorOf (determinant (trial B D m u) m)))) as [nz,z]
  · exact .orI₂ (.andI (safe_at _ _ _ _ nz) nz)
  · exact .orI₁ (select_zero _ _ _ ((Common.congrSg (le_antisymm z (zero_le _))).eqTrans Signum.sg_zero))

theorem safe_nonsingular (B D m u : PTm n) (hn : Γ ⊢[PRAAx] nonzero (determinant B m)) :
    Γ ⊢[PRAAx] nonzero (determinant (safe B D m u) m) := by
  ipra_cases (alternatives B D m u) as [old,fresh] with [hn]
  · ipra_rw [old]
    exact hn
  · ipra_rw [fresh.andE₁]
    exact fresh.andE₂

#print axioms address
#print axioms safe_at
#print axioms alternatives
#print axioms safe_nonsingular

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeDescent
