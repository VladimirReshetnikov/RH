import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSingularDetection
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Residue.InverseStep

/-! Use polynomial scalar multiplication on the vector words.
Scaling preserves every row of the kernel equation. -/

set_option autoImplicit false
set_option maxHeartbeats 640000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular

open_ipra exports
open SpreadKrylov hiding digit
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open LeanProofs.IPRA.Foundations.BoundedReflection (allB exB wit all_elim all_intro all_cases ex_elim ex_intro ex_least ex_cases one_ne_zero)
open LeanProofs.IPRA.Foundations.EigenvalueBound (mB_at sum_scale)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def scaleWord (p N c u : PTm n) := psmul p N c u

theorem subst_scaleWord {m : ℕ} (σ : Fin n → PTm m) (p N c u : PTm n) :
    Syn.subst σ (scaleWord p N c u) =
      scaleWord (Syn.subst σ p) (Syn.subst σ N) (Syn.subst σ c) (Syn.subst σ u) :=
  subst_four σ _ p N c u

theorem scale_row (p N w l u c i : PTm n) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] rem (rowValue p N w l (scaleWord p N c u) i) p ≐
      rem (c * rowValue p N w l u i) p := by
  unfold rowValue
  refine Prf.eqTrans ?_ (congrAp2 remF
    (sum_scale factorBody N c (pairT i (rowData p N w l u))) (.eqRefl _))
  refine rem_sum_congr _ _ _ _ _ (Common.pos_of_two_le hp) ?_
  ipra_enter [hj] with [hp] using [subst_rowData,subst_scaleWord]
  ipra_scope j sh Δ shifting [c,u]
  have pos := Common.pos_of_two_le hp
  have e := psmul_coef _ _ c' u' (le_trans Common.one_le_two hp) hj
  ipra_rw [mB_at,factor_at,factor_at] using [subst_rowData,subst_digit,subst_cell,subst_scaleWord]
  refine (rem_mul_congr pos (.eqRefl _) (rem_eq_of_eq_rem pos e)).eqTrans ?_
  exact congrAp2 remF ((mul_assoc _ _ _).eqSymm.eqTrans
    ((congrMul (mul_comm _ _) (.eqRefl _)).eqTrans (mul_assoc _ _ _))) (.eqRefl _)

theorem scale_kernel (p N w l u c : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] vanishes p N w l u ≐ one) :
    Γ ⊢[PRAAx] vanishes p N w l (scaleWord p N c u) ≐ one := by
  refine all_rows _ _ _ _ _ ?_
  ipra_enter [hi] with [hp,h] using [subst_rowValue,subst_vanishes,subst_scaleWord]
  refine (scale_row _ _ _ _ _ _ _ hp).eqTrans ?_
  have e := (read_row _ _ _ _ _ _ h hi).eqTrans (rem_zero (Syn.shift p)).eqSymm
  refine (rem_mul_congr (Common.pos_of_two_le hp) (.eqRefl _) e).eqTrans ?_
  exact (congrAp2 remF (mul_zero _) (.eqRefl _)).eqTrans (rem_zero _)

/-! At a prime, normalize the first nonzero digit by
multiplying the entire vector by its inverse. Every earlier
coefficient remains zero. -/

theorem scaled_pivot (p N u c : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hq : Γ ⊢[PRAAx] lt (pivot p N u) N)
    (unit : Γ ⊢[PRAAx] digit p (psmul p N c u) (pivot p N u) ≐ one) :
    Γ ⊢[PRAAx] pivot p N (psmul p N c u) ≐ pivot p N u := by
  let v := psmul p N c u
  let q := pivot p N u
  let r := pivot p N v
  have a := first_nonzero p N v q hq (nz_of_one unit)
  refine le_antisymm ?_ ?_
  · ipra_cases (lt_or_le q r) as [early,ok] with [unit]
    · exact one_ne_zero _ (unit.eqSymm.eqTrans (digit_before p N v q early))
    · exact ok
  · ipra_cases (lt_or_le r q) as [early,ok] with [hp,a]
    · have z := psmul_coef_zero (c := c) (le_trans Common.one_le_two hp)
        a.andE₁ (digit_before p N u r early)
      exact .botE _ (a.andE₂.impE z)
    · exact ok

theorem unit_at_pivot (p N u : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (prime : Γ ⊢[PRAAx] Primes.prime p)
    (hq : Γ ⊢[PRAAx] lt (pivot p N u) N)
    (hn : Γ ⊢[PRAAx] neg (digit p u (pivot p N u) ≐ zero)) :
    let q := pivot p N u
    let c := PowerResidue.inv (digit p u q) p
    Γ ⊢[PRAAx] digit p (psmul p N c u) q ≐ one := by
  intro q c
  have e := inv_unit hp prime hn (div_mod_at (Common.pos_of_two_le hp)).andE₂
  exact (psmul_coef p N c u (le_trans Common.one_le_two hp) hq).eqTrans
    ((congrAp2 remF (mul_comm _ _) (.eqRefl _)).eqTrans e)

theorem reject_nonzero (p N s t w l u j : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (prime : Γ ⊢[PRAAx] Primes.prime p)
    (hl : Γ ⊢[PRAAx] lt l s) (hj : Γ ⊢[PRAAx] lt j N)
    (hn : Γ ⊢[PRAAx] neg (digit p u j ≐ zero))
    (hv : Γ ⊢[PRAAx] vanishes p N w l u ≐ one) :
    Γ ⊢[PRAAx] inst2 rejects w (args p N s t) ≐ one := by
  have a := first_nonzero _ _ _ _ hj hn
  let c := PowerResidue.inv (digit p u (pivot p N u)) p
  have unit := unit_at_pivot _ _ _ hp prime a.andE₁ a.andE₂
  have eq := scaled_pivot p N u c hp a.andE₁ unit
  refine reject p N s t w l (psmul p N c u) hl (psmul_lt _ _ _ _ (le_trans Common.one_le_two hp))
    (lt_congr eq.eqSymm (.eqRefl _) a.andE₁) ?_ (scale_kernel _ _ _ _ _ _ hp hv)
  ipra_rw [eq] using [subst_digit]
  exact unit

#print axioms scale_row
#print axioms scale_kernel
#print axioms scaled_pivot
#print axioms unit_at_pivot
#print axioms reject_nonzero

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular
