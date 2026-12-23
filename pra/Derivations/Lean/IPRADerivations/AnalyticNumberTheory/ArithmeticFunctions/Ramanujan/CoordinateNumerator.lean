import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.CoefficientTrace

/-! # Ramanujan coordinates with a conjugate power shift -/

set_option autoImplicit false
set_option maxHeartbeats 280000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumZetaCoordinate

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianBalancedRadiusSyntax (coefficient)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (qsub)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianRationalSyntheticDivision (qmul_congr)
open TerminalVacuumCyclotomicEvaluation (coeffBody coefficient_at)
open TerminalVacuumRamanujanTrace (part)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def exponent (P k i : PTm n) := monus (i+P) k

def data (P k x : PTm n) := pairT (pairT P k) x

def arithmetic (P k i : PTm n) :=
  qsub (naturalPoint (part true P (exponent P k i))) (naturalPoint (part false P (exponent P k i)))

def exactBody (f : PTm 2) : PTm 2 :=
  qmul (inst2 f (var 0) (sndT (var 1)))
    (arithmetic (fstT (fstT (var 1))) (sndT (fstT (var 1))) (var 0))

def numerator (f : PTm 2) (P k N x : PTm n) := sum (exactBody f) N (data P k x)

ipra_subst exponent
ipra_subst data
ipra_subst arithmetic [subst_exponent,TerminalVacuumRamanujanTrace.subst_part]

/-- Adding one period converts the exponent of the conjugated power
into a nonnegative exponent before evaluating its trace. -/
theorem exponent_read (P k i : PTm n) (hk : Γ ⊢[PRAAx] le k P) :
    Γ ⊢[PRAAx] exponent P k i+k ≐ i+P :=
  (add_comm _ _).eqTrans (eq_add_of_le (le_trans hk (le_add_left _ _))).eqSymm

theorem exact_body_at (f : PTm 2) (P k x i : PTm n) :
    Γ ⊢[PRAAx] inst2 (exactBody f) i (data P k x) ≐ qmul (inst2 f i x) (arithmetic P k i) := by
  ipra_eval [exactBody,data,subst_arithmetic]
  exact qmul_congr (congrInst2 f (.eqRefl i) (snd_pair (pairT P k) x)) (.eqRefl _)

theorem coefficient_product (C N P k i : PTm n) :
    Γ ⊢[PRAAx] inst2 (exactBody coeffBody) i (data P k (pairT C N)) ≐
      qmul (coefficient C N i) (arithmetic P k i) :=
  (exact_body_at coeffBody P k (pairT C N) i).eqTrans
    (qmul_congr (coefficient_at C N i) (.eqRefl _))

theorem arithmetic_shift (P k i : PTm n) (hk : Γ ⊢[PRAAx] le k P) :
    Γ ⊢[PRAAx] arithmetic P k i ≐ TerminalVacuumCyclotomicHornerTrace.arithmetic P (i+monus P k) := by
  have e : Γ ⊢[PRAAx] exponent P k i ≐ i+monus P k :=
    add_right_cancel ((exponent_read P k i hk).eqTrans
      ((congrAdd (.eqRefl _) (eq_add_of_le hk)).eqTrans (by ipra_ring)))
  change Γ ⊢[PRAAx] TerminalVacuumCyclotomicHornerTrace.arithmetic P (exponent P k i) ≐ _
  ipra_rw [e] using [TerminalVacuumCyclotomicHornerTrace.subst_arithmetic]

#print axioms exponent_read
#print axioms exact_body_at
#print axioms coefficient_product
#print axioms arithmetic_shift

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumZetaCoordinate
