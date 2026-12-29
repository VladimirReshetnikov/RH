import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCharacteristicNewton
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCharacteristicIntegral
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPowerSignature
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.RationalNaturalAgreementLoss
import IPRADerivations.Foundations.BoundedInductTactic

/-! # Characteristic coefficients from finite-precision traces

At coefficient j the Newton recurrence divides by j. We reserve
m digits per step for a matrix of order m. The diagonal recurrence
uses only integral factors, so it incurs no additional loss. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 27000

namespace LeanProofs.IPRA.Analysis.RationalCharacteristicVariation

open_ipra

open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open RationalCyclicAction (power subst_power power_zero power_succ power_integral)
open RationalGaussianEmbedding (scalarZero)
open RationalMatrixAlgebra (integralRect subst_integralRect subst_matMul)
open RationalMatrixValuation (traceSignature subst_traceSignature traceDigit_eq trace_integral)
open RationalPrimeDivisibility (agreesAt subst_agreesAt agree_self agree_add agree_mul
  agree_negative agree_congr agree_cancel_nat agreement_of_scalar_residue_eq sDivisible_mono)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p k t A B m i j r : PTm n}

def coeffPrefixAt (p k A B m j : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift j) ⟶
    agreesAt (Syn.shift p) (Syn.shift k) (coeff (Syn.shift A) (Syn.shift m) (var 0))
      (coeff (Syn.shift B) (Syn.shift m) (var 0)))

ipra_subst coeffPrefixAt [Syn.shift_subst,Syn.subst_shift,subst_agreesAt,subst_coeff]

theorem coeffPrefixAt.atIndex (h : Γ ⊢[PRAAx] coeffPrefixAt p k A B m j)
    (hi : Γ ⊢[PRAAx] lt i j) :
    Γ ⊢[PRAAx] agreesAt p k (coeff A m i) (coeff B m i) := by
  ipra_elim h at i with [hi] using [coeffPrefixAt,subst_agreesAt,subst_coeff]

private theorem diagonalAt (hp : Γ ⊢[PRAAx] prime p)
    (ia : Γ ⊢[PRAAx] integralRect p A m m) (ib : Γ ⊢[PRAAx] integralRect p B m m)
    (eq : Γ ⊢[PRAAx] traceSignature p t m m A ≐ traceSignature p t m m B)
    (ht : Γ ⊢[PRAAx] le k t) (hj : Γ ⊢[PRAAx] le j m)
    (prev : Γ ⊢[PRAAx] coeffPrefixAt p k A B m j) (hr : Γ ⊢[PRAAx] le r j) :
    Γ ⊢[PRAAx] agreesAt p k (value A (power A m (succ (monus j r))) m r)
      (value B (power B m (succ (monus j r))) m r) := by
  ipra_induct_upto r using [subst_agreesAt,subst_value,subst_power]
  · exact agree_congr (value_zero _ _ _).eqSymm (value_zero _ _ _).eqSymm (agree_self _ _ _ hp)
  ipra_step [ih,hi] with [hp,ia,ib,eq,ht,hj,prev,hr] using [subst_prime,subst_integralRect,
    subst_traceSignature,subst_coeffPrefixAt,subst_agreesAt,subst_value,subst_power]
  ipra_scope l _ _ shifting [A,B,j,m]
  have low := le_trans hi hr
  have high := le_trans low hj
  have d := Common.monus_succ_of_lt low
  have u := le_congr d (.eqRefl _) (le_trans (Common.monus_le_self _ _) hj)
  let e := succ (monus j' (succ l))
  have it := trace_integral hp (power_integral _ _ _ e hp ia)
  have tr := agreement_of_scalar_residue_eq hp it (trace_integral hp (power_integral _ _ _ e hp ib))
    (traceDigit_eq hp u eq)
  ipra_rw [d,power_succ A' m' (succ (monus j' (succ l))),
    power_succ B' m' (succ (monus j' (succ l)))] at ih using [subst_agreesAt,subst_value,subst_power]
  exact agree_congr (value_succ _ _ high).eqSymm (value_succ _ _ high).eqSymm
    (agree_add hp ih (agree_mul hp it (coeff_integral hp ib (le_of_lt high))
      (sDivisible_mono hp ht tr) (coeffPrefixAt.atIndex prev low)))

theorem next_coeff_agrees (hp : Γ ⊢[PRAAx] prime p)
    (ia : Γ ⊢[PRAAx] integralRect p A m m) (ib : Γ ⊢[PRAAx] integralRect p B m m)
    (eq : Γ ⊢[PRAAx] traceSignature p t m m A ≐ traceSignature p t m m B)
    (ht : Γ ⊢[PRAAx] le (k+m) t) (pos : Γ ⊢[PRAAx] le one j) (hj : Γ ⊢[PRAAx] le j m)
    (prev : Γ ⊢[PRAAx] coeffPrefixAt p (k+m) A B m j) :
    Γ ⊢[PRAAx] agreesAt p k (coeff A m j) (coeff B m j) := by
  have v := diagonalAt hp ia ib eq ht hj prev (le_refl j)
  ipra_rw [monus_self,power_succ A m zero,power_succ B m zero,power_zero A m,power_zero B m]
    at v using [subst_agreesAt,subst_value,subst_power,subst_matMul]
  refine agree_cancel_nat hp pos hj (coeff_integral hp ia hj) (coeff_integral hp ib hj) ?_
  exact agree_congr (newton_scaled A hj) (newton_scaled B hj)
    (agree_add hp (agree_self _ _ scalarZero hp) (agree_negative hp v))

private theorem extendAt (hp : Γ ⊢[PRAAx] prime p)
    (prev : Γ ⊢[PRAAx] coeffPrefixAt p (k+m) A B m j)
    (step : Γ ⊢[PRAAx] agreesAt p k (coeff A m j) (coeff B m j)) :
    Γ ⊢[PRAAx] coeffPrefixAt p k A B m (succ j) := by
  unfold coeffPrefixAt
  ipra_enter [hi] with [hp,prev,step] using [subst_prime,subst_coeffPrefixAt,subst_agreesAt,subst_coeff]
  ipra_cases lt_or_eq_of_le (Order.le_of_lt_succ hi) as [low,eq] with [hp,prev,step]
  · exact sDivisible_mono hp (le_add_right _ _) (coeffPrefixAt.atIndex prev low)
  ipra_rw [eq] using [subst_agreesAt,subst_coeff]
  exact step

private theorem prefix_budget (hp : Γ ⊢[PRAAx] prime p)
    (ia : Γ ⊢[PRAAx] integralRect p A m m) (ib : Γ ⊢[PRAAx] integralRect p B m m)
    (eq : Γ ⊢[PRAAx] traceSignature p (k+m*m) m m A ≐ traceSignature p (k+m*m) m m B)
    (hj : Γ ⊢[PRAAx] le j m) :
    Γ ⊢[PRAAx] coeffPrefixAt p (k+monus m j*m) A B m (succ j) := by
  ipra_binduct_upto j using [subst_coeffPrefixAt,subst_ap2]
  · unfold coeffPrefixAt
    ipra_enter [hi] with [hp] using [subst_prime,subst_agreesAt,subst_coeff]
    have z := le_antisymm (Order.le_of_lt_succ hi) (zero_le _)
    ipra_rw [z] using [subst_agreesAt,subst_coeff]
    exact agree_congr (coeff_zero _ _).eqSymm (coeff_zero _ _).eqSymm (agree_self _ _ _ hp)
  ipra_step [ih,hi] with [hp,ia,ib,eq,hj] using [subst_prime,subst_integralRect,
    subst_traceSignature,subst_coeffPrefixAt,subst_ap2]
  ipra_scope l _ Δ shifting [k,m]
  have h := le_trans hi hj
  have budget := add_le_add_left k' (mul_le_mul_right m' (Common.monus_le_self (Γ := Δ) m' l))
  have shift := (congrAdd (.eqRefl k') (congrMul (Common.monus_succ_of_lt h) (.eqRefl m'))).eqTrans
    ((congrAdd (.eqRefl k') (succ_mul _ _)).eqTrans (add_assoc _ _ _).eqSymm)
  ipra_rw [shift] at ih using [subst_coeffPrefixAt]
  exact extendAt hp ih (next_coeff_agrees hp ia ib eq (le_congr shift (.eqRefl _) budget)
    (Common.one_le_succ l) h ih)

theorem coeff_of_traceSignature (hp : Γ ⊢[PRAAx] prime p)
    (ia : Γ ⊢[PRAAx] integralRect p A m m) (ib : Γ ⊢[PRAAx] integralRect p B m m)
    (eq : Γ ⊢[PRAAx] traceSignature p (k+m*m) m m A ≐ traceSignature p (k+m*m) m m B)
    (hj : Γ ⊢[PRAAx] le j m) :
    Γ ⊢[PRAAx] agreesAt p k (coeff A m j) (coeff B m j) :=
  sDivisible_mono hp (le_add_right _ _)
    (coeffPrefixAt.atIndex (prefix_budget hp ia ib eq (le_refl m)) (Common.lt_succ_of_le hj))

#print axioms coeffPrefixAt.atIndex
#print axioms next_coeff_agrees
#print axioms coeff_of_traceSignature

end LeanProofs.IPRA.Analysis.RationalCharacteristicVariation
