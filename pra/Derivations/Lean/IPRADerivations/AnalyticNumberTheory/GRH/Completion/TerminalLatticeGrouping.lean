import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeFiber

/-! Group the orbit columns along either axis. In a fiber the
companion acts on the power index. In X^j B an older commuting
map acts on the vector index. -/

set_option autoImplicit false
set_option maxHeartbeats 245000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSpan

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open RationalDeterminantPrimeIntegral (integralMatrix)
open RationalGaussianEmbedding (embed_congr)
open RationalPrimeValuation (nonzero)
open RationalRowSpanGaussianEmbedding (matrix_lookup)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open TerminalIndexedColumn (equal)
open TerminalIndexedLattice (walk subst_walk)
open TerminalIndexedMatrix (lift subst_lift)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def block (axis : Bool) (X B m j : PTm n) := if axis then fiber X B m j else walk X B m j
def pick (axis : Bool) (m u i : PTm n) := if axis then slot m u i else stage m u i

theorem subst_block {l : ℕ} (σ : Fin n → PTm l) (a : Bool) (X B m j : PTm n) :
    Syn.subst σ (block a X B m j) =
      block a (Syn.subst σ X) (Syn.subst σ B) (Syn.subst σ m) (Syn.subst σ j) := by
  cases a <;> simp [block,subst_fiber,subst_walk]

theorem subst_pick {l : ℕ} (σ : Fin n → PTm l) (a : Bool) (m u i : PTm n) :
    Syn.subst σ (pick a m u i) = pick a (Syn.subst σ m) (Syn.subst σ u) (Syn.subst σ i) := by
  cases a <;> simp [pick,subst_stage,subst_slot]

theorem pick_lt (a : Bool) (m u i : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] lt (pick a m u i) m := by
  cases a
  · exact (range m u i hm).andE₁
  · exact (range m u i hm).andE₂

theorem block_integral (a : Bool) (p X B m j : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hn : Γ ⊢[PRAAx] nonzero (determinant B m)) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] integralMatrix p (coords (basis p X B m) (block a X B m j) m) m := by
  cases a
  · exact power_integral _ _ _ _ _ hp hn hj
  · exact fiber_integral _ _ _ _ _ hp hn hj

theorem picked (a : Bool) (X B m u i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] equal (lift (pool X B m u) m) (lift (block a X B m (pick a m u i)) m)
      m i (pick (!a) m u i) := by
  unfold equal
  ipra_enter [hr] with [hi] using [subst_lift,subst_pool,subst_pick,subst_block]
  ipra_scope r sh Δ shifting [X,B,m,u,i]
  have h := range m' u' i' (le_trans (Common.one_le_succ i') hi)
  have e := (matrix_lookup (pool X' B' m' u') m' m' r i' hr hi).eqTrans
    ((embed_congr (lookup X' B' m' u' r i' hr hi)).eqTrans (matrix_lookup _ _ _ _ _ hr h.andE₂).eqSymm)
  cases a
  · exact e
  · exact e.eqTrans (TerminalIndexedColumn.get
      (fiber_column X' B' m' _ _ h.andE₂ h.andE₁) hr).eqSymm

#print axioms block_integral
#print axioms picked

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSpan
