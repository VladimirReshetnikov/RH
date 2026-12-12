import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborNormalAction

/-! The two normal matrices annihilate each other modulo p². -/

set_option autoImplicit false
set_option maxHeartbeats 450000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborNormalProducts

open_ipra
open SpreadNeighborGenerator (position payload subst_payload)
open SpreadNeighborNormalMatrix
open SpreadNeighborNormalAction
open SpreadNeighborNormalize (two_square)
open SpreadNeighborMatrix (transpose)
open SpreadNeighborKernel (annihilates)
open SpreadNeighborCongruence (Split)
open SpreadNeighborLocalMap (Maps compatible)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem AB (v : PTm 2) (p i x t k : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime p)
    (ht : Γ ⊢[PRAAx] lt t (succ i)) :
    Γ ⊢[PRAAx] annihilates (B v) (transpose (A v)) p i
      (pairT k (payload p i x)) (pairT t (payload p i x)) := by
  unfold annihilates
  ipra_rw [first,B_at,SpreadNeighborNormalRows.pivot_row _ _ _ _ _ hp.andE₁,(mul_assoc _ _ _).eqSymm]
  exact (rem_mul_congr (Common.pos_of_two_le (two_square hp.andE₁))
    ((SpreadNeighborNormalPivot.row_killed v p i x t hp ht).eqTrans (rem_zero _).eqSymm)
      (.eqRefl _)).eqTrans ((congrAp2 remF (zero_mul _) (.eqRefl _)).eqTrans (rem_zero _))

theorem BA (v : PTm 2) (p i x t k : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime p)
    (ht : Γ ⊢[PRAAx] lt t (succ i)) :
    Γ ⊢[PRAAx] annihilates (A v) (transpose (B v)) p i
      (pairT k (payload p i x)) (pairT t (payload p i x)) := by
  unfold annihilates
  ipra_rw [first_column,second v _ _ _ _ _ _ ht]
  exact (rem_mul_congr (Common.pos_of_two_le (two_square hp.andE₁)) (.eqRefl _)
    ((SpreadNeighborNormalRows.vanishes v p i x t hp ht).eqTrans (rem_zero _).eqSymm)).eqTrans
      ((congrAp2 remF (mul_zero _) (.eqRefl _)).eqTrans (rem_zero _))

def split (v u w : PTm 2) : Split := ⟨A v,marked v,u,w⟩
def maps (v u w : PTm 2) : Maps := ⟨B v,axis v,u,w⟩

theorem normal (v u w r s : PTm 2) (p i x : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime p) :
    Γ ⊢[PRAAx] compatible (split v u w) (maps v r s) p i (payload p i x) := by
  refine .andI (generated v _ _ _) ?_
  ipra_enter [ht] with [hp] using [Fermat.subst_prime,subst_payload,
    SpreadNeighborAdjunction.subst_orthogonal]
  ipra_enter [hk] with [hp,ht] using [Fermat.subst_prime,subst_payload,
    SpreadNeighborKernel.subst_annihilates]
  exact AB v _ _ _ _ _ hp ht

#print axioms normal
#print axioms BA

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborNormalProducts
