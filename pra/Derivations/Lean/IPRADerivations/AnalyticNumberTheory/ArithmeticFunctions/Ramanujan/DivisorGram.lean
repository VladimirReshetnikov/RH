import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.ComplementaryDivisors
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.Trace
import IPRADerivations.Foundations.NaturalGram

/-! # The finite transform of a divisor column

Replace the mask of multiples of d by the mask of multiples of
P/d weighted by P/d. This scales the dot product of every pair
of divisor columns by P, hence also that of the two Möbius folds. -/

set_option autoImplicit false
set_option maxHeartbeats 510000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan

open_ipra exports
open CoprimeMask (coefficient subst_coefficient divisorBody divisor_at)
open ComplementaryDivisors (count both_at duality)
open LeanProofs.IPRA.Foundations.NaturalGram

variable {n : ℕ} {Γ : List (Fm PTm n)} {P d : PTm n}

def period (dual : Bool) (P d : PTm n) := if dual then quo P d else d

def weight (dual side : Bool) (P d : PTm n) :=
  if dual then coefficient (mobius side) P d * quo P d else coefficient (mobius side) P d

def matrix (dual side : Bool) : PTm 3 :=
  weight dual side (var 2) (var 1) * eqb (rem (var 0) (period dual (var 2) (var 1))) zero

theorem subst_period {m : ℕ} (σ : Fin n → PTm m) (dual : Bool) (P d : PTm n) :
    Syn.subst σ (period dual P d) = period dual (Syn.subst σ P) (Syn.subst σ d) := by
  cases dual <;> simp [period]

theorem subst_weight {m : ℕ} (σ : Fin n → PTm m) (dual side : Bool) (P d : PTm n) :
    Syn.subst σ (weight dual side P d) = weight dual side (Syn.subst σ P) (Syn.subst σ d) := by
  cases dual <;> simp [weight,subst_coefficient]

theorem matrix_at (dual side : Bool) (u d P : PTm n) :
    inst3 (matrix dual side) u d P = weight dual side P d * eqb (rem u (period dual P d)) zero := by
  simp only [inst3,matrix,PTm.subst_mul,subst_weight,subst_period,subst_eqb,rem,subst_ap2,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,PTm.subst_zero]

theorem column_pair (dual l r : Bool) (P d e : PTm n) :
    Γ ⊢[PRAAx] dot (colB (matrix dual l)) (colB (matrix dual r)) P (pairT d P) (pairT e P) ≐
      weight dual l P d * weight dual r P e * count P (period dual P d) (period dual P e) := by
  unfold dot count
  apply sum_scale_bounded
  ipra_enter [_hu] using [subst_weight,subst_period]
  refine (terms_at _ _ _ _ _).eqTrans ((congrMul (col_at _ _ _ _) (col_at _ _ _ _)).eqTrans ?_)
  rw [matrix_at,matrix_at]
  exact Prf.eqTrans (by ipra_ring) (congrMul (.eqRefl _) (both_at _ _ _).eqSymm)

private theorem divides (side : Bool)
    (h : Γ ⊢[PRAAx] neg (coefficient (mobius side) P d ≐ zero)) :
    Γ ⊢[PRAAx] P ≐ d*quo P d := by
  ipra_cases (zero_or_succ d) as [z,pos] with [h]
  · exact .botE _ (h.impE (coefficient_zero_index _ _ _ z))
  ipra_cases (eq_or_ne (rem P d) zero) as [yes,no] with [h,pos]
  · exact eq_of_dvd' pos yes
  exact .botE _ (h.impE (coefficient_nondivisor _ _ _ no))

theorem scaled_pair (l r : Bool) (d e : PTm n) (hp : Γ ⊢[PRAAx] P ≐ succ (pred P)) :
    Γ ⊢[PRAAx] dot (colB (matrix true l)) (colB (matrix true r)) P (pairT d P) (pairT e P) ≐
      P*dot (colB (matrix false l)) (colB (matrix false r)) P (pairT d P) (pairT e P) := by
  refine (column_pair _ _ _ _ _ _).eqTrans (Prf.eqTrans ?_
    (congrMul (.eqRefl _) (column_pair _ _ _ _ _ _).eqSymm))
  simp only [weight,period,if_true,Bool.false_eq_true,if_false]
  ipra_cases (eq_or_ne (coefficient (mobius l) P d) zero) as [z,a] with [hp]
  · ipra_rw! [z]
  ipra_cases (eq_or_ne (coefficient (mobius r) P e) zero) as [z,b] with [hp,a]
  · ipra_rw! [z]
  have eq := duality hp (divides _ a) (divides _ b)
  refine Prf.eqTrans ?_ ((congrMul (.eqRefl
    (coefficient (mobius l) P d * coefficient (mobius r) P e)) eq).eqTrans ?_)
  · ipra_ring
  · ipra_ring

theorem paired_folds (l r : Bool) (hp : Γ ⊢[PRAAx] P ≐ succ (pred P)) :
    let z := pairT (succ P) P
    Γ ⊢[PRAAx] dot (oB (matrix true l)) (oB (matrix true r)) P z z ≐
      P*dot (oB (matrix false l)) (oB (matrix false r)) P z z := by
  intro z
  apply sum_gram
  unfold proportional pairedAt
  ipra_enter [_hd,_he] with [hp] using [subst_dot]
  exact scaled_pair _ _ _ _ hp

#print axioms paired_folds

end LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan
