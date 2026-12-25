import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.RealTrace

/-! One precision depending only on the conductor and the desired
denominator suffices for every frequency in the power basis. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan

open_ipra
open LeanProofs.IPRA.Analysis
open GRH.CharacterRootConjugateComplement (conjugateBudget)
open GRH.TerminalVacuumCyclotomicCompactTrace (compactBody)
open GRH.TerminalVacuumRamanujanMobius (data)
open GRH.TerminalVacuumRamanujanSchedule (phase subst_phase)
open GaussianCoefficientNameBounds (unit_positive)
open GaussianExponentialRealPart (projection)
open GaussianRationalDistanceOrder (distance_radius_mono)
open GaussianRationalFiniteSum (sum)
open GaussianRationalMetric (distanceBounded qsub)
open GaussianRationalNaturalScale (natScale naturalPoint)
open GaussianRootSchedule (binaryLength binary_length_correct subst_binaryLength)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def realPrecision (P Q : PTm n) :=
  phase P (binaryLength ((halfDegree P * conjugateBudget + one) * Q))

ipra_subst realPrecision [subst_phase,subst_binaryLength,subst_halfDegree,subst_conjugateBudget,one]

theorem real_trace_at (p P k Q : PTm n)
    (hP : Γ ⊢[PRAAx] le (succ two) P) (hQ : Γ ⊢[PRAAx] le one Q)
    (hp : Γ ⊢[PRAAx] le (realPrecision P Q) p) :
    Γ ⊢[PRAAx] distanceBounded
      (natScale two (projection (sum compactBody (halfDegree P) (data p P k))))
      (qsub (naturalPoint (part true P k)) (naturalPoint (part false P k))) one Q := by
  let x := (halfDegree P * conjugateBudget + one) * Q
  have fit := (binary_length_correct (Γ := Γ) x).andE₁
  exact distance_radius_mono _ _ _ _ _ _ (unit_positive (binaryLength x)) hQ
    (le_congr (.eqRefl _) (one_mul _).eqSymm fit)
    (real_trace p P k (binaryLength x) hP hp)

#print axioms subst_realPrecision
#print axioms real_trace_at

end LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan
