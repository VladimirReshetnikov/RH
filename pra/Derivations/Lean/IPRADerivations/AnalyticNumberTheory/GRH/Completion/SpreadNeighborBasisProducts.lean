import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborBasisChange
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborNormalOrthogonality

/-! Basis change preserves both zero products modulo p², and hence
the compatibility needed by the integral chart criterion. -/

set_option autoImplicit false
set_option maxHeartbeats 470000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborBasisProducts

open_ipra
open SpreadNeighborBasisChange
open SpreadNeighborGenerator (position subst_position payload subst_payload inside)
open SpreadNeighborNormalMatrix (B B_at)
open SpreadNeighborKernel (annihilates subst_annihilates dot body_at)
open SpreadNeighborNormalize (two_square)
open SpreadNeighborMatrix (transpose transpose_at)
open SpreadNeighborRebase (image input image_at subst_input)
open SpreadNeighborCongruence (Split)
open SpreadNeighborLocalMap (Maps compatible)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem inverse_row (F : Basis) (p i z k : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (h : Γ ⊢[PRAAx] size F p i z)
    (g : Γ ⊢[PRAAx] inverse F p i z) :
    Γ ⊢[PRAAx] rem (dot F.row (positive F) i z (pairT k z)) (p*p) ≐
      rem (inst2 (B F.mark) (position F.mark p i z) (pairT k (payload p i z))) (p*p) := by
  have pos := Common.pos_of_two_le (two_square hp)
  refine (congrAp2 remF (by_column F p i z k h) (.eqRefl _)).eqTrans ?_
  refine (rem_sum_congr _ _ _ _ _ pos ?_).eqTrans
    (congrAp2 remF (sum_delta (B F.mark) (inside F.mark p i z)) (.eqRefl _))
  ipra_enter [ht] with [hp] using [subst_position,subst_payload,subst_input]
  rw [inst2_dB]
  ipra_rw [body_at,image_at,fst_pair,snd_pair,mul_comm]
  exact rem_mul_congr (Common.pos_of_two_le (two_square hp)) (g.allOpen.wk.impE ht) (.eqRefl _)

theorem product (F : Basis) (i z t k : PTm n) :
    Γ ⊢[PRAAx] dot (positive F) (transpose (negative F)) i (pairT k z) (pairT t z) ≐
      inst2 F.mark t z * dot F.row (positive F) i z (pairT k z) := by
  apply sum_scale_bounded
  ipra_enter [hj]
  ipra_rw [body_at,body_at,transpose_at,negative_at]
  ipra_ring

theorem AB (F : Basis) (p i z t k : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime p)
    (h : Γ ⊢[PRAAx] size F p i z) (g : Γ ⊢[PRAAx] inverse F p i z)
    (ht : Γ ⊢[PRAAx] lt t (succ i)) :
    Γ ⊢[PRAAx] annihilates (positive F) (transpose (negative F)) p i (pairT k z) (pairT t z) := by
  have pos := Common.pos_of_two_le (two_square hp.andE₁)
  refine (congrAp2 remF (product F i z t k) (.eqRefl _)).eqTrans ?_
  refine (rem_mul_congr pos (.eqRefl _) (inverse_row F p i z k hp.andE₁ h g)).eqTrans ?_
  ipra_rw [B_at,SpreadNeighborNormalRows.pivot_row _ _ _ _ _ hp.andE₁,(mul_assoc _ _ _).eqSymm]
  exact (rem_mul_congr pos ((SpreadNeighborNormalPivot.row_killed F.mark p i z t hp ht).eqTrans
    (rem_zero _).eqSymm) (.eqRefl _)).eqTrans
      ((congrAp2 remF (zero_mul _) (.eqRefl _)).eqTrans (rem_zero _))

theorem BA (F : Basis) (p i z t k : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime p)
    (h : Γ ⊢[PRAAx] size F p i z) (hk : Γ ⊢[PRAAx] lt k (succ i)) :
    Γ ⊢[PRAAx] annihilates (negative F) (transpose (positive F)) p i (pairT k z) (pairT t z) := by
  have a := SpreadNeighborMatrix.column _ _ _ _ _ _ _ _ (generated F p i z) hk
  refine SpreadNeighborSplit.vanishes _ _ _ _ _ _ _ _ _ hp.andE₁ a ?_
  exact (congrAp2 remF (by_row F p i z t h) (.eqRefl _)).eqTrans
    (SpreadNeighborNormalOrthogonality.included F.mark (transpose F.change) p i z (pairT t z) hp)

def split (F : Basis) (u w : PTm 2) : Split := ⟨negative F,F.mark,u,w⟩
def maps (F : Basis) (r s : PTm 2) : Maps := ⟨positive F,F.row,r,s⟩

theorem changed (F : Basis) (u w r s : PTm 2) (p i z : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime p)
    (h : Γ ⊢[PRAAx] size F p i z) (g : Γ ⊢[PRAAx] inverse F p i z) :
    Γ ⊢[PRAAx] compatible (split F u w) (maps F r s) p i z := by
  refine .andI (generated F _ _ _) ?_
  ipra_enter [ht] with [hp,h,g] using [Fermat.subst_prime,subst_size,subst_inverse,
    SpreadNeighborAdjunction.subst_orthogonal]
  ipra_enter [hk] with [hp,h,g,ht] using [Fermat.subst_prime,subst_size,subst_inverse,subst_annihilates]
  exact AB F _ _ _ _ _ hp h g ht

#print axioms changed
#print axioms BA

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborBasisProducts
