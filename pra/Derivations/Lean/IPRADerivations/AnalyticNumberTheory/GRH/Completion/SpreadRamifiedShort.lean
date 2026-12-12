import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadRamifiedBlockBound
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadRamifiedUnit

/-! The tensor basis has entries of absolute value at most one.
Each unit input has total absolute mass one. The block inequality
transports this to every final block and hence to every coordinate. -/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedTensor

open_ipra
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_congr zabs_ofNat)
open SpreadRamifiedArray (unpack block weights subst_block)
open SpreadRamifiedDifference (absolute_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem impulse_mass (N j : PTm n) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] block (unitVector N j) zero N ≐ one := by
  have e := sum_delta (one : PTm 2) (x := (zero : PTm n)) hj
  simp [inst2] at e
  refine .eqTrans ?_ e
  unfold block
  apply sum_congr_bounded
  ipra_enter [hi] using [subst_unitVector]
  ipra_scope i sh Δ shifting [N,j]
  ipra_rw [inst2_offB_pair,zero_mul,zero_add]
  unfold weights
  rw [absolute_at,inst2_dB]
  have value := (zabs_congr (unit_at N' j' i hi)).eqTrans (zabs_ofNat _)
  refine value.eqTrans ?_
  rw [SumTactics.inst2_one]
  ipra_rw [fst_pair,Common.mul_one_right]
  exact congrMonus (.eqRefl _) (add_comm _ _)

theorem single (N j : PTm n) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] bounded (unitVector N j) one N one := by
  have h := impulse_mass N j hj
  unfold bounded
  ipra_enter [hp] with [h] using [subst_unitVector,subst_block]
  have eq := le_antisymm (Order.le_of_lt_succ hp) (zero_le _)
  ipra_rw [eq,h] using [subst_block]
  exact le_refl _

theorem coordinate_bound (x R N A i : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hi : Γ ⊢[PRAAx] lt i (R*N))
    (h : Γ ⊢[PRAAx] bounded x R N A) :
    Γ ⊢[PRAAx] le (zabs (unpack.val i x)) A := by
  have pos := Common.pos_of_one_le hN
  ipra_rcases div_mod_at (x := i) pos as ⟨e,ht⟩
  have hp := Division.quo_lt_of_lt_mul pos (lt_congr (.eqRefl _) (mul_comm _ _) hi)
  refine le_trans ?_ (read _ _ _ _ _ h hp)
  unfold block
  refine le_congr ?_ (.eqRefl _) (term_le_sum _ ht)
  have index : Γ ⊢[PRAAx] quo i N*N+rem i N ≐ i :=
    (congrAdd (mul_comm _ _) (.eqRefl _)).eqTrans e.eqSymm
  ipra_rw [inst2_offB_pair,index]
  rw [weights,absolute_at]
  exact .eqRefl _

theorem short (c z f i j : PTm n)
    (hc : Γ ⊢[PRAAx] le one c) (hz : Γ ⊢[PRAAx] le one z)
    (hi : Γ ⊢[PRAAx] lt i (c*pw (succ z) f)) (hj : Γ ⊢[PRAAx] lt j (c*pw z f)) :
    Γ ⊢[PRAAx] le (zabs (basis c z f i j)) one := by
  have h := bound c z f _ f _ hc hz (le_refl _) (single _ _ hj)
  have fit : Γ ⊢[PRAAx] lt i (pw (succ z) f*tail c z f f) := by
    unfold tail
    ipra_rw [monus_self,pw_zero]
    exact lt_congr (.eqRefl _) (by ipra_ring) hi
  exact coordinate_bound _ _ _ _ _ (by ipra_pos with [hc,hz] using [tail]) fit h

#print axioms short

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedTensor
