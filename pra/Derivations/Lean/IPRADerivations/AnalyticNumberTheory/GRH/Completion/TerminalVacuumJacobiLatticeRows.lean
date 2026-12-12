import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiLatticeLaw
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumSignedPhaseAdd
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiDyadicDecay
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiIndex
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.QSumTactics

/-! The original finite Gaussian and additive phase samples satisfy
the degree-one lattice law, with the explicit native root-product
error. Both signed halves of the Jacobi window share one multiplier. -/

set_option autoImplicit false
set_option maxHeartbeats 270000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiLatticeRows

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (euclidean quotient remainder)
open LeanProofs.IPRA.DiophantineNumberTheory.MinkowskiCenters (integer_cancel)
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_congr)
open CharacterRootObservation (rootSample)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianEulerIntegrandName (decayF decayData)
open GaussianFourierMomentCommonGrid (weight subst_weight)
open GaussianRationalCoefficientScaling (qmul_add)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric)
open GaussianRationalHorner (qadd qmul)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReciprocalHorner (qmul_associative)
open QSumTactics (qsum_distance_add_same)
open TerminalVacuumJacobiDyadicDecay (decay_at)
open TerminalVacuumJacobiIndex (mode paired)
open TerminalVacuumJacobiLatticeLaw (displace multiplierIndex multiplier wave_lattice_shift phase_lattice_shift)
open TerminalVacuumJacobiSummand (wave phaseOrder phaseIndex sample order_positive)
open TerminalVacuumSignedPhaseAdd (budget subst_budget phase_product)
open TerminalVacuumSignedPhaseMod (same_residue phase_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def rowBudget : PTm n := num 3*budget+num 3*budget
ipra_subst rowBudget

/-- The actual damped Gaussian row remains uniformly bounded,
including when the spatial term is exactly zero. -/
theorem weight_bound (q A D c d : PTm n) (hD : Γ ⊢[PRAAx] le one D) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] bounded (weight q A D c d) (num 3) one := by
  let U := unit q
  let B := d*(D*D)
  have hB : Γ ⊢[PRAAx] le one B := Common.one_le_mul _ _ hd (Common.one_le_mul _ _ hD hD)
  have hz : Γ ⊢[PRAAx] le (zero*B) (c*(A*A)) := le_congr (zero_mul _).eqSymm (.eqRefl _) (zero_le _)
  have raw := decay_at zero (c*(A*A)) B q hB hz
  have E : Γ ⊢[PRAAx] unit (zero : PTm n) ≐ one := pw_zero _
  have sized := bound_congr (.eqRefl _)
    (congrAdd (.eqRefl U) (congrMul (.eqRefl two) E))
    ((congrMul E (.eqRefl U)).eqTrans (one_mul U)) raw
  exact bounded_radius_mono _ _ _ _ _ (unit_positive q) (le_refl one) (by ipra_le 2*sl (unit_positive (Γ := Γ) q)) sized

private theorem quotient_translate (N : PTm n) (b v : ZT n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] ZT.eq (quotient (displace N b v) N) (quotient b N+v) := by
  have a := (euclidean (displace N b v) N hN).andE₁
  have c := (euclidean b N hN).andE₁
  have small := same_residue N (displace N b v) b v hN (by ipra_lc [displace])
  apply integer_cancel N _ _ hN
  ipra_lc [displace] -ZT.toZ_eq a+ZT.toZ_eq c-natEq small

theorem mode_lattice_shift (back : Bool) (N j : PTm n) (b v : ZT n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] ZT.eq (mode back N (displace N b v) j+v) (mode back N b j) := by
  ipra_lc [mode] -ZT.toZ_eq (quotient_translate N b v hN)

theorem sample_lattice_shift (p q N c d t : PTm n) (a b i j u v : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le one d)
    (late : Γ ⊢[PRAAx] le (phasePrecisionFloor t) p) (e : Γ ⊢[PRAAx] ZT.eq (i+v) j) :
    Γ ⊢[PRAAx] distanceBounded (sample p q N c d (displace N a u) (displace N b v) i)
      (qmul (multiplier p N a b u v) (sample p q N c d a b j)) (num 3*budget) (unit t) := by
  let O := phaseOrder N
  let s := multiplierIndex N a b u v
  let m := multiplier p N a b u v
  let y := phaseIndex N a b j
  let X := rootSample p O (remainder (phaseIndex N (displace N a u) (displace N b v) i) O)
  let Z := rootSample p O (remainder y O)
  let W := weight q (zabs (wave N b j)) (two*N) c d
  let W' := weight q (zabs (wave N (displace N b v) i)) (two*N) c d
  have hO := order_positive N hN
  have ht := unit_positive (Γ := Γ) t
  have waveRead : Γ ⊢[PRAAx] W' ≐ W := by
    ipra_congr (weight (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
      with [.eqRefl q,zabs_congr (ZT.toZ_eq (wave_lattice_shift N b i j v e)),.eqRefl _,.eqRefl c,.eqRefl d]
      using [subst_weight]
  have phaseRead : Γ ⊢[PRAAx] X ≐ rootSample p O (remainder (s+y) O) :=
    phase_congr p O _ _ _ hO (phase_lattice_shift N a b i j u v e)
  have close := distance_symmetric _ _ _ _ ht (phase_product p O t s y hO late)
  have rowDistance := distance_congr phaseRead.eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _) close
  have wb := weight_bound q (zabs (wave N b j)) (two*N) c d
    (Common.one_le_mul _ _ Common.one_le_two hN) hd
  have scaled := distance_mul_left_one ht wb rowDistance
  have rebracket : Γ ⊢[PRAAx] qmul W (qmul m Z) ≐ qmul m (qmul W Z) :=
    (qmul_associative W m Z).eqSymm.eqTrans
      ((qmul_congr (qmul_commutative W m) (.eqRefl Z)).eqTrans (qmul_associative m W Z))
  exact distance_congr (qmul_congr waveRead.eqSymm (.eqRefl X)) rebracket (.eqRefl _) (.eqRefl _) scaled

/-- Both signed modes in a centered row have the same lattice
multiplier and share the original independent observation clocks. -/
theorem paired_lattice_shift (p q N c d t j : PTm n) (a b u v : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le one d)
    (late : Γ ⊢[PRAAx] le (phasePrecisionFloor t) p) :
    Γ ⊢[PRAAx] distanceBounded (paired p q N c d (displace N a u) (displace N b v) j)
      (qmul (multiplier p N a b u v) (paired p q N c d a b j)) rowBudget (unit t) := by
  have aPair (back : Bool) :=
    sample_lattice_shift p q N c d t a b (mode back N (displace N b v) j) (mode back N b j) u v
      hN hd late (mode_lattice_shift back N j b v hN)
  have h := qsum_distance_add_same (unit_positive t) (aPair false) (aPair true)
  exact distance_congr (.eqRefl _) (qmul_add _ _ _).eqSymm (.eqRefl _) (.eqRefl _) h

#print axioms mode_lattice_shift
#print axioms sample_lattice_shift
#print axioms paired_lattice_shift

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiLatticeRows
