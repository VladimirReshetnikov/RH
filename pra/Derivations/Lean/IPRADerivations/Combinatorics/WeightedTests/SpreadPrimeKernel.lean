import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.NonzeroResidue
import IPRADerivations.Foundations.RadixUniqueness
import IPRADerivations.Core.OrderTactics
import IPRADerivations.Combinatorics.WeightedTests.SpreadPivotKernel

/-! # Over a prime field the pivot test detects every nontrivial kernel

Scale a vector by the inverse of any nonzero coordinate. A successful
test therefore needs no independent pivot or determinant certificate. -/

set_option autoImplicit false
set_option maxHeartbeats 820000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open Primes (prime)
open ModularArithmetic (prime_inverse_of_lt rem_congr_left)
open GRH.SourceCoefficientReductionRadix (eq_of_digits)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {K : PTm 2} {q k s z v j : PTm n}

theorem normalized (hp : Γ ⊢[PRAAx] prime q) (st : Γ ⊢[PRAAx] stable K q k s z)
    (hv : Γ ⊢[PRAAx] lt v (pw q k)) (hj : Γ ⊢[PRAAx] lt j k)
    (ker : Γ ⊢[PRAAx] le one (inst2 K s (pairT v z)))
    (nz : Γ ⊢[PRAAx] neg (digit q v j ≐ zero)) :
    Γ ⊢[PRAAx] failed K q k s z ≐ one := by
  let d := digit q v j
  let a := PowerResidue.res d q one
  have hq := le_trans Common.one_le_two hp.andE₁
  have hd : Γ ⊢[PRAAx] lt d q := (div_mod_at (Common.pos_of_one_le hq)).andE₂
  have ha : Γ ⊢[PRAAx] lt a q := PowerResidue.res_lt hp.andE₁
  have unit := prime_inverse_of_lt hp (OrderTactics.one_le_of_ne_zero nz) hd
  refine found hj (scaled_lt k v a hq) ?_ (le_trans ker (closed st hv ha))
  exact (scaled_at v a hq hj).eqTrans ((rem_congr_left (mul_comm a d)).eqTrans unit)

theorem trivial_kernel (hp : Γ ⊢[PRAAx] prime q) (st : Γ ⊢[PRAAx] stable K q k s z)
    (pass : Γ ⊢[PRAAx] failed K q k s z ≐ zero)
    (hv : Γ ⊢[PRAAx] lt v (pw q k)) (ker : Γ ⊢[PRAAx] le one (inst2 K s (pairT v z))) :
    Γ ⊢[PRAAx] v ≐ zero := by
  have pos := le_trans Common.one_le_two hp.andE₁
  have h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift k) ⟶
      digit (Syn.shift q) (Syn.shift v) (var 0) ≐ zero) := by
    ipra_enter [hj] with [hp,st,pass,hv,ker] using [Fermat.subst_prime,subst_stable,
      subst_failed,subst_digit,subst_inst2,subst_pairT]
    refine .orE (eq_or_ne _ _) .hyp0 (.botE _ ?_)
    have e := normalized hp.wk st.wk hv.wk hj.wk ker.wk Prf.hyp0
    exact succ_ne_zero (e.eqSymm.eqTrans pass.wk)
  refine eq_of_digits q k v zero pos hv (pw_one_le pos k) ?_
  refine (h.allOpen.wk.impE Prf.hyp0).eqTrans ?_
  unfold LeanProofs.IPRA.Foundations.RuntimePermutationWords.digit
  simp only [Syn.shift,PTm.subst_zero]
  ipra_rw [quo_zero,rem_zero]

theorem nonzero_witness (h : Γ ⊢[PRAAx] neg (failed K q k s z ≐ zero)) :
    let w := sndT (findPivot K q k s z)
    Γ ⊢[PRAAx] neg (w ≐ zero) ⋏ lt w (pw q k) ⋏ le one (inst2 K s (pairT w z)) := by
  intro w
  have a := read_found h
  refine .andI (.impI ?_) a.andE₂.andE₂
  have e : (w ≐ zero) :: Γ ⊢[PRAAx] digit q w (fstT (findPivot K q k s z)) ≐ zero := by
    unfold digit
    have e' : (w ≐ zero) :: Γ ⊢[PRAAx] w ≐ zero := .hyp0
    ipra_rw [e',quo_zero,rem_zero]
  exact succ_ne_zero (a.andE₂.andE₁.wk.eqSymm.eqTrans e)

#print axioms nonzero_witness
#print axioms normalized
#print axioms trivial_kernel

end LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot
