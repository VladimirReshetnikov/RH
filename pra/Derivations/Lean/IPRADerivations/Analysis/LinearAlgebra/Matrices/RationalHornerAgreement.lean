import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalHornerTrace
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalScalarHornerIntegral
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPowerSignature

/-! # Trace residues of a polynomial evaluation

For a polynomial of degree d, equality of the first d power trace
residues suffices. Integrality of the coefficients preserves the
precision. The argument uses no division by the degree or by any
of the power indices. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 25200

namespace LeanProofs.IPRA.Analysis.RationalMatrixHorner

open_ipra


open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open RationalAlgebra (multiply_commutative)
open RationalCyclicAction (power subst_power power_zero power_succ power_integral)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matTrace subst_matTrace matTrace_congr_matEq)
open RationalMatrixValuation (traceSignature subst_traceSignature traceDigit_eq trace_integral)
open RationalPrimeDivisibility (agreesAt subst_agreesAt agree_self agree_add agree_integral_factor
  agree_congr agreement_of_scalar_residue_eq scalar_residue_eq_of_agreement scalarResidue)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F : PTm 2} {p k A B m d y i N : PTm n}

private theorem prefix_agreement (hp : Γ ⊢[PRAAx] prime p)
    (ia : Γ ⊢[PRAAx] integralRect p A m m) (ib : Γ ⊢[PRAAx] integralRect p B m m)
    (hf : Γ ⊢[PRAAx] coefficientsIntegral F p d y)
    (eq : Γ ⊢[PRAAx] traceSignature p k m N A ≐ traceSignature p k m N B)
    (hd : Γ ⊢[PRAAx] le d N) (hi : Γ ⊢[PRAAx] le i d) :
    Γ ⊢[PRAAx] agreesAt p k
      (matTrace (matMul (scalarHorner F A m d y i) (power A m (succ (monus d i))) m m m) m)
      (matTrace (matMul (scalarHorner F B m d y i) (power B m (succ (monus d i))) m m m) m) := by
  ipra_induct_upto i using [subst_agreesAt,subst_matTrace,subst_matMul,subst_scalarHorner,subst_power]
  · have z (X Y : PTm n) := (matTrace_congr_matEq (matMul_congr_left Y m m m
      (scalarHorner_zero (Γ := Γ) F X m d y))).eqTrans (trace_zero Y m)
    exact agree_congr (z A _).eqSymm (z B _).eqSymm (agree_self _ _ _ hp)
  ipra_step [ih,hj] with [hp,ia,ib,hf,eq,hd,hi] using [subst_prime,subst_integralRect,
    subst_coefficientsIntegral,subst_traceSignature,subst_agreesAt,subst_matTrace,subst_matMul,
    subst_scalarHorner,subst_power]
  ipra_scope j _ _ shifting [A,B,m,d,y]
  have lt := lt_of_lt_of_le hj hi
  let r := succ (monus d' (succ j))
  have digit := traceDigit_eq hp (lt_of_lt_of_le (Common.monus_succ_lt _ _ lt) hd) eq
  have h := agreement_of_scalar_residue_eq hp
    (trace_integral hp (power_integral _ _ _ r hp ia))
    (trace_integral hp (power_integral _ _ _ r hp ib)) digit
  have factor := agree_integral_factor hp (coefficientsIntegral_at F hf (le_of_lt lt)) h
  ipra_rw [Common.monus_succ_of_lt lt,power_succ A' m' r,power_succ B' m' r] at ih
    using [subst_agreesAt,subst_matTrace,subst_matMul,subst_power]
  exact agree_congr (trace_scalarHorner_succ F A' (power A' m' r) m' y' (le_of_lt lt)).eqSymm
    (trace_scalarHorner_succ F B' (power B' m' r) m' y' (le_of_lt lt)).eqSymm
    (agree_add hp ih (agree_congr (multiply_commutative _ _) (multiply_commutative _ _) factor))

theorem scalarHorner_traceResidue (hp : Γ ⊢[PRAAx] prime p)
    (ia : Γ ⊢[PRAAx] integralRect p A m m) (ib : Γ ⊢[PRAAx] integralRect p B m m)
    (hf : Γ ⊢[PRAAx] coefficientsIntegral F p d y)
    (eq : Γ ⊢[PRAAx] traceSignature p k m N A ≐ traceSignature p k m N B)
    (hd : Γ ⊢[PRAAx] le d N) :
    Γ ⊢[PRAAx] scalarResidue p k (matTrace (scalarHorner F A m d y (succ d)) m) ≐
      scalarResidue p k (matTrace (scalarHorner F B m d y (succ d)) m) := by
  refine scalar_residue_eq_of_agreement hp
    (trace_integral hp (scalarHorner_integral _ _ hp ia hf))
    (trace_integral hp (scalarHorner_integral _ _ hp ib hf)) ?_
  have e := prefix_agreement hp ia ib hf eq hd (le_refl d)
  ipra_rw [monus_self d,power_succ A m zero,power_succ B m zero,power_zero A m,power_zero B m]
    at e using [subst_agreesAt,subst_matTrace,subst_matMul,subst_power]
  have last (X : PTm n) := (trace_scalarHorner_succ (Γ := Γ) F X (identityMat m) m y (le_refl d)).eqSymm.eqTrans
    (matTrace_congr_matEq (matMul_id_right _ _ _))
  exact agree_congr (last A) (last B) (agree_add hp e (agree_self _ _ _ hp))

#print axioms scalarHorner_traceResidue

end LeanProofs.IPRA.Analysis.RationalMatrixHorner
