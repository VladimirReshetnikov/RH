import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadResidueAxes
import IPRADerivations.Combinatorics.WeightedTests.SpreadResidueMean

/-! A singular matrix has at least q vectors in its left kernel.
Exchange the order of summation in the resulting weighted count,
and use the mean bound for each first test vector. -/

set_option autoImplicit false
set_option maxHeartbeats 410000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadResidueSingular

open_ipra
open SpreadResidueCount
open SpreadResidueKernel (spike spike_at spike_sum)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def kernel (K : PTm 2) : PTm 3 := inst2 K (var 1) (pairT (var 0) (var 2))

def rank_drop (K bad : PTm 2) (G M q z : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift G) ⟶
    le (Syn.shift q*inst2 bad (var 0) (Syn.shift z))
      (count (kernel K) (Syn.shift M) (var 0) (Syn.shift z)))

ipra_subst rank_drop [Syn.subst_shift,Syn.shift_subst]

theorem kernel_at (K : PTm 2) (y s z : PTm n) :
    inst3 (kernel K) y s z = inst2 K s (pairT y z) := by
  change Syn.subst ![y,s,z] (kernel K) = _
  simp only [kernel,subst_inst2,subst_pairT,Syn.subst_var,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]

theorem row (w K : PTm 2) (G u z y : PTm n) :
    Γ ⊢[PRAAx] inst2 (oB (weighted w (kernel K))) y (pairT G (pairT u z)) ≐
      total w K G u (pairT y z) := by
  refine (oB_at _ _ _ _).eqTrans ?_
  unfold total
  apply sum_congr_bounded
  ipra_enter [_hs]
  rw [inst2_rowB]
  ipra_rw [fst_pair _ _,snd_pair _ _,weighted_at w _ _ _ _ _,restrict_at w K _ _ _]
  rw [kernel_at]
  exact .eqRefl _

theorem lower (w K bad : PTm 2) (G M q u z : PTm n)
    (h : Γ ⊢[PRAAx] rank_drop K bad G M q z) :
    Γ ⊢[PRAAx] le (q*total w bad G u z) (successes w (kernel K) G M u z) := by
  unfold successes total
  ipra_fubini
  ipra_sum_lin on G [hs]
  have r := h.allOpen.wk.impE hs
  refine le_congr ?_ (factor w (kernel K) (Syn.shift M) (var 0) (Syn.shift u) (Syn.shift z)).eqSymm
    (mul_le_mul_right (inst2 w (var 0) (Syn.shift u)) r)
  exact (mul_assoc _ _ _).eqTrans
    (congrMul (.eqRefl _) (restrict_at w bad (var 0) (Syn.shift u) (Syn.shift z)).eqSymm)

def at_vector (w K : PTm 2) (G M u z A y : PTm n) : Fm PTm n :=
  let T := ap2 (sumF w) G u
  le (M*total w K G u (pairT y z)) (M*(eqb zero y*T)+T+M*A)

def estimates (w K : PTm 2) (G M B u z A : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift M) ⟶
    at_vector w K (Syn.shift G) (Syn.shift B) (Syn.shift u) (Syn.shift z) (Syn.shift A) (var 0))

ipra_subst at_vector
ipra_subst estimates [Syn.subst_shift,Syn.shift_subst]

theorem upper (w K : PTm 2) (G M B u z A : PTm n)
    (h : Γ ⊢[PRAAx] estimates w K G M B u z A) :
    let T := ap2 (sumF w) G u
    Γ ⊢[PRAAx] le (B*successes w (kernel K) G M u z)
      (B*(ap2 (sumF spike) M zero*T)+M*T+M*(B*A)) := by
  dsimp only [successes]
  ipra_sum_lin on M [hy]
  rw [spike_at]
  ipra_rw [row w K _ _ _ _] using [subst_total]
  have r := h.allOpen.wk.impE hy
  unfold at_vector at r
  exact r

theorem bound (w K bad : PTm 2) (G M q u z A : PTm n)
    (hM : Γ ⊢[PRAAx] le one M) (r : Γ ⊢[PRAAx] rank_drop K bad G M q z)
    (h : Γ ⊢[PRAAx] estimates w K G M M u z A) :
    Γ ⊢[PRAAx] le (q*total w bad G u z) (two*ap2 (sumF w) G u+M*A) := by
  apply Common.mul_cancel_le hM
  have t := upper w K _ _ _ _ _ _ h
  dsimp only at t
  ipra_rw [spike_sum zero M hM] at t using [subst_successes]
  exact le_trans (mul_le_mul_left M (lower w K bad G M q u z r))
    (le_congr (.eqRefl _) (by ipra_ring) t)

#print axioms bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadResidueSingular
