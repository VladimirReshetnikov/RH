import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitCycle
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumRamanujanTrace
import IPRADerivations.Core.Fubini

/-! A natural, two-channel Möbius sieve for the split roots. Shift the mask test by the conductor to include the residue zero without a positive-index hypothesis. -/

set_option autoImplicit false
set_option maxHeartbeats 280000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitChart

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p q i j k x y : PTm n}

open JacobiCoprimeMobius (coefficient subst_coefficient divisorBody divisor_at mask_expansion)
open TerminalVacuumRamanujanTrace (mobius coefficient_zero_index coefficient_nondivisor part part_at contribution)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (eq_of_dvd')
open LeanProofs.IPRA.DiophantineNumberTheory.ModularCertificate (rem_add_congr)
open LeanProofs.IPRA.Foundations.ChineseRemainder (rem_mul_congr_both)
variable {d : PTm n}

def entry (b : Bool) (q x i d : PTm n) :=
  coefficient (mobius b) q d * eqb (rem i d) zero * pw x i

def grid (b : Bool) : PTm 3 := entry b (fstT (var 2)) (sndT (var 2)) (var 0) (var 1)

def unitTerm (q x i : PTm n) := eqb (gcd i q) one * pw x i
def unitBody : PTm 2 := unitTerm (fstT (var 1)) (sndT (var 1)) (var 0)
def trace (q x : PTm n) := ap2 (sumF unitBody) q (pairT q x)

ipra_subst entry [subst_coefficient]
@[simp] theorem subst_unitTerm {m : ℕ} (σ : Fin n → PTm m) (q x i : PTm n) :
    Syn.subst σ (unitTerm q x i) = unitTerm (Syn.subst σ q) (Syn.subst σ x) (Syn.subst σ i) := by
  simp only [unitTerm,PTm.subst_mul,pw,subst_ap2,subst_eqb,gcd,subst_ex2,one,PTm.subst_succ,PTm.subst_zero]

ipra_subst trace

theorem row_at (b : Bool) (q x i d : PTm n) :
    Γ ⊢[PRAAx] inst2 (rowB (grid b)) d (pairT i (pairT q x)) ≐ entry b q x i d := by
  rw [inst2_rowB]
  ipra_eval [grid,subst_entry]

theorem column_at (b : Bool) (q x i d : PTm n) :
    Γ ⊢[PRAAx] inst2 (colB (grid b)) i (pairT d (pairT q x)) ≐ entry b q x i d := by
  rw [inst2_colB]
  ipra_eval [grid,subst_entry]

theorem unit_at (q x i : PTm n) :
    Γ ⊢[PRAAx] inst2 unitBody i (pairT q x) ≐ unitTerm q x i := by
  ipra_eval [unitBody,subst_unitTerm]

theorem row_mask (b : Bool) (q x i d : PTm n) :
    Γ ⊢[PRAAx] inst2 (rowB (grid b)) d (pairT i (pairT q x)) ≐
      inst2 (divisorBody (mobius b)) d (pairT q (i+q)) * pw x i := by
  refine (row_at _ _ _ _ _).eqTrans (congrMul (Prf.eqTrans ?_ (divisor_at _ _ _ _).eqSymm) (.eqRefl _))
  ipra_cases (zero_or_succ d) as [z,h]
  · ipra_rw [coefficient_zero_index b q d z,zero_mul,zero_mul]
  ipra_cases (eq_or_ne (rem q d) zero) as [a,c] with [h]
  · have e := (congrAp2 remF (congrAdd (.eqRefl i) (eq_of_dvd' h a)) (.eqRefl _)).eqTrans
      (Division.div_mod_add_mul h).andE₂
    ipra_rw [e]
  ipra_rw [coefficient_nondivisor b q d c,zero_mul,zero_mul]

theorem row_prefix (b : Bool) (q x i k : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF (rowB (grid b))) k (pairT i (pairT q x)) ≐
      ap2 (sumF (divisorBody (mobius b))) k (pairT q (i+q)) * pw x i := by
  ipra_induct k
  · ipra_rw [sum_zero,sum_zero,zero_mul]
  · ipra_step [ih]
    ipra_rw [sum_succ',sum_succ',row_mask,ih]
    ipra_ring

theorem row_sum (x i : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] inst2 (oB (grid true)) i (pairT (succ q) (pairT q x)) ≐
      inst2 (oB (grid false)) i (pairT (succ q) (pairT q x)) + inst2 unitBody i (pairT q x) := by
  have u := Common.pos_of_one_le hq
  have r : Γ ⊢[PRAAx] rem (i+q) q ≐ rem i q :=
    (congrAp2 remF (congrAdd (.eqRefl i) (Common.mul_one_right q).eqSymm) (.eqRefl q)).eqTrans
      (Division.div_mod_add_mul u).andE₂
  have e := (Euler.gcd_remainder_left u (i+q)).eqSymm.eqTrans
    ((DiophantineNumberTheory.GcdNormalize.congrGcd r (.eqRefl _)).eqTrans (Euler.gcd_remainder_left u i))
  have a := mask_expansion q (i+q) hq (le_trans hq (le_add_left _ _))
  ipra_rw [oB_at,oB_at,row_prefix,row_prefix,unit_at]
  unfold unitTerm
  simp only [mobius,Bool.false_eq_true,↓reduceIte]
  ipra_rw [a,e]
  ipra_ring

#print axioms row_sum

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitChart
