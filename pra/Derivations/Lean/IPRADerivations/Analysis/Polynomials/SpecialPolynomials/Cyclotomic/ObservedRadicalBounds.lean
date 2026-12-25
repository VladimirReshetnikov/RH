import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.ObservedRadicalProgram

/-! # Size and lower restriction of the radical sample program -/

set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.Analysis.CyclotomicPowerColumn

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open CharacterRootObservation (rootSample_canonical)
open GaussianRationalMetric (bounded)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalReciprocal (power_zero)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReciprocalHorner (qmul_one_right)
open RationalKroneckerProduct (kron_quo_lt)
open TerminalVacuumCyclotomicCompactTrace (compactTerm)
open TerminalVacuumCyclotomicPowers (cap)

variable {Γ : List (Fm PTm 1)} {N P d i j Q : PTm 1}

theorem program_bounded (A p : PTm 1) (hP : Γ ⊢[PRAAx] le one P)
    (hj : Γ ⊢[PRAAx] lt j (phi P)) (dim : Γ ⊢[PRAAx] d ≐ N*phi P)
    (hi : Γ ⊢[PRAAx] lt i d) (hQ : Γ ⊢[PRAAx] le one Q) :
    Γ ⊢[PRAAx] bounded (inst3 (program N P A p Q) i j (var 0)) (powerCap N P A * cap) one := by
  rw [program_at]
  exact sample_bounded A p _ hP hj (kron_quo_lt (lt_congr (.eqRefl i) dim hi)) hQ

theorem program_lower (N P A p Q j : PTm 1) {i : PTm 1} (hi : Γ ⊢[PRAAx] lt i (phi P)) :
    Γ ⊢[PRAAx] inst3 (program N P A p Q) i j (var 0) ≐ compactTerm p P i j := by
  have first : Γ ⊢[PRAAx] i ≐ zero*phi P+i := by ipra_ring
  have entry := (congrInst3 (program N P A p Q) first (.eqRefl j) (.eqRefl (var 0))).eqTrans
    (program_block N P A p Q j zero hi)
  exact entry.eqTrans ((qmul_commutative _ _).eqTrans
    ((qmul_congr (.eqRefl _) (power_zero _)).eqTrans
      (qmul_one_right (compactTerm p P i j) (rootSample_canonical _ _ _))))

#print axioms program_bounded
#print axioms program_lower

end LeanProofs.IPRA.Analysis.CyclotomicPowerColumn
