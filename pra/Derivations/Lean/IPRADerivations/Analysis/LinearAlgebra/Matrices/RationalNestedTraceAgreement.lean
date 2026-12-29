import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalHornerAgreement
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalIntegralComposition
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.RationalResidueTriangle

/-! # Reading a composed trace from finitely many power traces

Two nested scalar polynomials have a common representation of
bounded degree on all matrices of the given size. This lets us
read their trace through a single power signature. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 21100

namespace LeanProofs.IPRA.Analysis.RationalMatrixHorner

open_ipra


open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalMatrixAlgebra (integralRect)
open RationalMatrixTraceAndProjectors (matTrace matTrace_congr_matEq)
open RationalMatrixValuation (traceSignature trace_integral)
open RationalPrimeDivisibility (scalarResidue subst_scalarResidue subtract_of_residue_eq)
open RationalPrimeSumFloor (atLeast)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F G : PTm 2} {p k A B m d e y z D : PTm n}

theorem nestedHorner_integral (hp : Γ ⊢[PRAAx] prime p)
    (ha : Γ ⊢[PRAAx] integralRect p A m m)
    (hf : Γ ⊢[PRAAx] coefficientsIntegral F p d y)
    (hg : Γ ⊢[PRAAx] coefficientsIntegral G p e z) :
    Γ ⊢[PRAAx] integralRect p (nestedHorner F G A m d y e z) m m :=
  scalarHorner_integral _ _ hp (scalarHorner_integral _ _ hp ha hg) hf

theorem nestedHorner_traceResidue (hp : Γ ⊢[PRAAx] prime p)
    (hm : Γ ⊢[PRAAx] le m (succ D)) (hd : Γ ⊢[PRAAx] le (nestingBound d e) D)
    (ha : Γ ⊢[PRAAx] integralRect p A m m) (hb : Γ ⊢[PRAAx] integralRect p B m m)
    (hf : Γ ⊢[PRAAx] coefficientsIntegral F p d y) (hg : Γ ⊢[PRAAx] coefficientsIntegral G p e z)
    (eq : Γ ⊢[PRAAx] traceSignature p k m D A ≐ traceSignature p k m D B) :
    Γ ⊢[PRAAx] scalarResidue p k (matTrace (nestedHorner F G A m d y e z) m) ≐
      scalarResidue p k (matTrace (nestedHorner F G B m d y e z) m) := by
  have tr (X : PTm n) := matTrace_congr_matEq (scalarHorner_composition F G X y z hm hd)
  ipra_rw [← tr A,← tr B] using [subst_scalarResidue]
  exact scalarHorner_traceResidue hp ha hb (composition_integral D hp hf hg) eq (le_refl D)

theorem nestedHorner_traceAt (hp : Γ ⊢[PRAAx] prime p)
    (hm : Γ ⊢[PRAAx] le m (succ D)) (hd : Γ ⊢[PRAAx] le (nestingBound d e) D)
    (ha : Γ ⊢[PRAAx] integralRect p A m m) (hb : Γ ⊢[PRAAx] integralRect p B m m)
    (hf : Γ ⊢[PRAAx] coefficientsIntegral F p d y) (hg : Γ ⊢[PRAAx] coefficientsIntegral G p e z)
    (eq : Γ ⊢[PRAAx] traceSignature p k m D A ≐ traceSignature p k m D B) :
    Γ ⊢[PRAAx] atLeast p (ZT.ofNat k) (RationalDivision.subtract
      (matTrace (nestedHorner F G A m d y e z) m) (matTrace (nestedHorner F G B m d y e z) m)) :=
  subtract_of_residue_eq hp (trace_integral hp (nestedHorner_integral hp ha hf hg))
    (trace_integral hp (nestedHorner_integral hp hb hf hg))
    (nestedHorner_traceResidue hp hm hd ha hb hf hg eq)

#print axioms nestedHorner_integral
#print axioms nestedHorner_traceResidue
#print axioms nestedHorner_traceAt

end LeanProofs.IPRA.Analysis.RationalMatrixHorner
