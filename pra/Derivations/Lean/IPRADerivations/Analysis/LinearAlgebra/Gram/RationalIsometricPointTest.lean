import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalIsometricPoint
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalIsometryTests
import IPRADerivations.AnalyticNumberTheory.Primes.Elementary.BoundedPrimeTests
import IPRADerivations.Foundations.BoundedRetention

/-! # Deciding whether a finite family consists of local isometries

Compile the isometry test at each prime through D. The positive bit
serves as a row mask. The complementary test returns zero on valid
points, matching the convention for equivalence tests. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 38000

namespace LeanProofs.IPRA.Analysis.RationalDoubleCoset

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (allPrimeB formula_allPrimeB)
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula bit bit_subst bit_nonzero_iff)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def isometricPointB (L : PTm 2) (E a H U h D t : PTm n) : BFm n :=
  let s := fun z : PTm n => Syn.shift z
  allPrimeB D (isometryB (s E) (s a) (s H) (s U) (s h) (inst2 L (var 0) (s t)))

theorem formula_isometricPointB (L : PTm 2) (E a H U h D t : PTm n) :
    Γ ⊢[PRAAx] Fm.iff (formula (isometricPointB L E a H U h D t))
      (isometricPoint L E a H U h D t) :=
  formula_allPrimeB D (formula_isometryB _ _ _ _ _ _)

private def pointSyntax (L : PTm 2) : BFm 7 :=
  isometricPointB L (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6)

def isometricPointBit (L : PTm 2) (E a H U h D t : PTm n) :=
  bit (pointSyntax L) ![E,a,H,U,h,D,t]

def isometricPointTest (L : PTm 2) (E a H U h D t : PTm n) :=
  eqb (isometricPointBit L E a H U h D t) zero

ipra_subst isometricPointBit [bit_subst]
ipra_subst isometricPointTest [subst_eqb,subst_isometricPointBit]

theorem isometricPointBit_iff (L : PTm 2) (E a H U h D t : PTm n) :
    Γ ⊢[PRAAx] Fm.iff (neg (isometricPointBit L E a H U h D t ≐ zero))
      (isometricPoint L E a H U h D t) := by
  refine (bit_nonzero_iff (Γ := Γ) (pointSyntax L) ![E,a,H,U,h,D,t]).iffTrans ?_
  have e := inst (Γ := Γ) (formula_isometricPointB L (var 0) (var 1) (var 2) (var 3)
    (var 4) (var 5) (var 6)) ![E,a,H,U,h,D,t]
  simp only [Fm.iff,Fm.subst_and,Fm.subst_imp,subst_isometricPoint] at e
  exact e

theorem isometricPointTest_iff (L : PTm 2) (E a H U h D t : PTm n) :
    Γ ⊢[PRAAx] Fm.iff (isometricPointTest L E a H U h D t ≐ zero)
      (isometricPoint L E a H U h D t) := by
  refine Prf.iffTrans ?_ (isometricPointBit_iff L E a H U h D t)
  exact .iffI (.impI (Common.ne_of_eqb_zero .hyp0)) (.impI (eqb_of_ne .hyp0))

#print axioms formula_isometricPointB
#print axioms subst_isometricPointBit
#print axioms subst_isometricPointTest
#print axioms isometricPointBit_iff
#print axioms isometricPointTest_iff

end LeanProofs.IPRA.Analysis.RationalDoubleCoset
