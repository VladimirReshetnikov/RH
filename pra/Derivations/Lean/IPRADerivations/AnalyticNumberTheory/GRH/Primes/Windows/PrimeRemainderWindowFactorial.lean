import IPRADerivations.AnalyticNumberTheory.HarmonicSums.Elementary.ReciprocalWindowProjection
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderWindowClassProduct

/-! # A factorial comparison for the progression selected at the base prime

The character and progression are tested at `p` for all its powers.
The weighted factorial product runs over primes up to `Y`. Moving both
corrections to the left gives exactly the same test as `classBound`.
This identity leaves the lower estimate open.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 9000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderWindowMultiplicity

open_ipra
open PrimeRemainderHarmonicBound (twistedResidue)
open ReciprocalWindow (classAllowance projectedRow projectedProduct projected_row_at
  projected_positive factorialProfile windowProfile correctionProfile window_profile_at
  projected_factorial)
open Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def classCoefficient (d q i : PTm n) := phi q * twistedResidue d q (succ i)

ipra_subst classCoefficient [phi,twistedResidue,subst_eqb,subst_inst2,subst_ap2,
  PTm.subst_mul,PTm.subst_monus,PTm.subst_add,PTm.subst_succ,PTm.subst_zero]

def classWeight : PTm 2 := classCoefficient (fstT (var 1)) (sndT (var 1)) (var 0)

theorem class_weight_at (d q i : PTm n) :
    Γ ⊢[PRAAx] inst2 classWeight i (pairT d q) ≐ classCoefficient d q i := by
  ipra_eval [classWeight,subst_classCoefficient]

private theorem class_row (d q X Y i : PTm n) :
    Γ ⊢[PRAAx] inst2 (projectedRow classWeight windowProfile) i (args d q X Y) ≐
      inst2 factor (succ i) (args d q X Y) * inst2 classFactor i (args d q X Y) := by
  refine (projected_row_at _ _ i (pairT d q) (pairT X Y)).eqTrans
    (.eqTrans ?_ (class_factor_merge d q X Y i).eqSymm)
  refine congrAp2 powF ((congrMul (.eqRefl _) (congrMul (class_weight_at d q i)
    (window_profile_at X Y (succ i)))).eqTrans ?_) (.eqRefl _)
  unfold classCoefficient
  ipra_ring

/-- The prime-only table includes index zero. Its factor there is one. -/
private theorem positive_slots (d q X Y : PTm n) :
    Γ ⊢[PRAAx] primeProduct d q X Y ≐
      ap2 (prodF (offB factor)) Y (pairT one (args d q X Y)) := by
  have off : Γ ⊢[PRAAx] multiplicity d q X Y zero ≐ zero :=
    mul_eq_zero_of_left (mul_eq_zero_of_left (mul_eq_zero_of_right Mobius.isP_zero))
  have start := (SumTactics.prod_singleton factor (args d q X Y)).eqTrans
    ((factor_at d q X Y zero).eqTrans ((congrAp2 powF off (.eqRefl _)).eqTrans (pw_zero _)))
  exact (prod_split_of_eq factor ((succ_eq_add_one Y).eqTrans (add_comm _ _))).eqTrans
    ((congrMul start (.eqRefl _)).eqTrans (one_mul _))

theorem class_projection (d q X Y : PTm n) :
    Γ ⊢[PRAAx] projectedProduct classWeight windowProfile X Y (pairT d q) ≐
      classProduct d q X Y := by
  refine Prf.eqTrans ?_ (congrMul (positive_slots d q X Y).eqSymm (.eqRefl _))
  unfold projectedProduct
  refine prod_mul_of ?_
  ipra_enter [_hi] using [subst_args,subst_pairT,one]
  ipra_scope i _ Δ shifting [d,q,X,Y]
  have index : Δ ⊢[PRAAx] one+i ≐ succ i := (add_comm _ _).eqTrans (succ_eq_add_one i).eqSymm
  exact (class_row d' q' X' Y' i).eqTrans
    (congrMul ((inst2_offB_pair factor i one _).eqTrans
      (congrInst2 factor index (.eqRefl _))).eqSymm (.eqRefl _))

def classFactorial (d q X Y : PTm n) :=
  projectedProduct classWeight factorialProfile X Y (pairT d q)

def classCorrection (d q X Y : PTm n) :=
  projectedProduct classWeight correctionProfile X Y (pairT d q)

/-- Factorization with the actual class product, including the higher powers. -/
theorem class_factorial (d q X Y : PTm n) (hx : Γ ⊢[PRAAx] le one X)
    (hxy : Γ ⊢[PRAAx] le X Y) :
    Γ ⊢[PRAAx] classFactorial d q X Y ≐ classProduct d q X Y * classCorrection d q X Y :=
  (projected_factorial classWeight X Y (pairT d q) hx hxy).eqTrans
    (congrMul (class_projection d q X Y) (.eqRefl _))

theorem correction_positive (d q X Y : PTm n) : Γ ⊢[PRAAx] le one (classCorrection d q X Y) :=
  projected_positive _ _ _ _ _

/-- Both corrections appear as a single positive factor on the left. -/
def factorialBound (d q X Y a m : PTm n) :=
  le (classCorrection d q X Y * pw Y (X*Y))
    (classFactorial d q X Y * pw X (X*Y) * pw two (classAllowance m Y a))

theorem factorial_iff_class (d q X Y a m : PTm n)
    (hx : Γ ⊢[PRAAx] le one X) (hxy : Γ ⊢[PRAAx] le X Y) :
    Γ ⊢[PRAAx] Fm.iff (factorialBound d q X Y a m) (classBound d q X Y a m) := by
  let C := classCorrection d q X Y
  let A := pw X (X*Y)
  let B := pw two (classAllowance m Y a)
  have scale : Γ ⊢[PRAAx] classFactorial d q X Y * A * B ≐ C * (classProduct d q X Y * A * B) := by
    refine (congrMul (congrMul (class_factorial d q X Y hx hxy) (.eqRefl A)) (.eqRefl B)).eqTrans ?_
    unfold C
    ipra_ring
  refine .iffI (.impI ?_) (.impI ?_)
  · exact Common.mul_cancel_le (correction_positive d q X Y).wk
      (le_congr (.eqRefl _) scale.wk Prf.hyp0)
  · exact le_congr (.eqRefl _) scale.eqSymm.wk (mul_le_mul_left C Prf.hyp0)

#print axioms class_projection
#print axioms class_factorial
#print axioms factorial_iff_class

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderWindowMultiplicity
