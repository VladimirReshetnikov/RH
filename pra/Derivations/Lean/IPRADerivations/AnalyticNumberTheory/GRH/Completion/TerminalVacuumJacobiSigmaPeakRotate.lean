import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaPeakOpposite

/-! Transport of a finite angular observation by a specified
phase, allowing a further sign prescribed by a half-turn. -/

set_option autoImplicit false
set_option maxHeartbeats 470000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaPeakRotate

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (remainder remainder_range)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open CharacterHalfTurnReadback (halfTurnClock)
open CharacterRootObservation (rootSample)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianEulerDecayGlobalIncrement (observation_bound)
open GaussianFourierMomentCommonGrid (weight)
open GaussianRationalDistanceOrder (distance_congr distance_triangle_same distance_radius_mono)
open GaussianRationalHorner (qmul qadd)
open GaussianRationalMetric (qnegative distanceBounded bounded)
open GaussianRationalRoundedPower (distance_mul_left_one)
open TerminalVacuumJacobiIndex (mode stepIndex)
open TerminalVacuumJacobiSigmaPeakOpposite (halfOrder opposite)
open TerminalVacuumJacobiSummand (phaseOrder order_positive phaseIndex halfIndex sample wave)
open TerminalVacuumSignedPhaseAdd (budget phase_product)
open TerminalVacuumSignedPhaseMod (phase_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

local notation "C" => pw (num 3) (num 8)
def phase (p N : PTm n) (i : ZT n) :=
  rootSample p (phaseOrder N) (remainder i (phaseOrder N))
def delta (back : Bool) (N : PTm n) := if back then halfOrder N else zero
def signed (back : Bool) (x : PTm n) := if back then qnegative x else x
def error : PTm n := budget+(budget+C)

theorem rotate (back : Bool) (p N t : PTm n) (u x y k : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hp : Γ ⊢[PRAAx] le (halfTurnClock (phaseOrder N) t) p)
    (rel : Γ ⊢[PRAAx] ZT.eq (u+x-(ZT.ofNat (delta back N)+y)) (ZT.ofNat (phaseOrder N)*k)) :
    Γ ⊢[PRAAx] distanceBounded (qmul (phase p N u) (phase p N x)) (signed back (phase p N y)) error (unit t) := by
  have hO := order_positive N hN
  have hU := unit_positive (Γ := Γ) t
  have lower : Γ ⊢[PRAAx] le (phasePrecisionFloor t) p := by
    unfold halfTurnClock phasePrecisionFloor at hp
    exact le_trans (add_le_add_right _ (le_trans (le_add_right _ _) (le_add_right _ _))) hp
  have product := phase_product p _ t u x hO lower
  cases back
  · simp only [delta,Bool.false_eq_true,if_false] at rel
    have eq := phase_congr p _ (u+x) y k hO (by ipra_lc ZT.toZ_eq rel)
    exact distance_radius_mono _ _ _ _ _ _ hU hU (mul_le_mul_right _ (le_add_right _ _))
      (distance_congr (.eqRefl _) eq (.eqRefl _) (.eqRefl _) product)
  · exact distance_triangle_same _ _ _ _ _ _ hU product (opposite p N t _ _ _ hN hp rel)

private theorem regroup (back : Bool) (r f g u : PTm n) :
    Γ ⊢[PRAAx] GaussianRationalMetric.qsub (qmul u (qmul r f)) (signed back (qmul r g)) ≐
      GaussianRationalMetric.qsub (qmul r (qmul u f)) (qmul r (signed back g)) := by
  cases back <;> simp only [signed,Bool.false_eq_true,if_true,if_false] <;> ipra_gauss_eq

theorem weighted (back : Bool) (p q N c d t : PTm n) (a b a' i u k : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le one d)
    (hp : Γ ⊢[PRAAx] le (halfTurnClock (phaseOrder N) t) p)
    (rel : Γ ⊢[PRAAx] ZT.eq (u+phaseIndex N a' b i-(ZT.ofNat (delta back N)+phaseIndex N a b i))
      (ZT.ofNat (phaseOrder N)*k)) :
    Γ ⊢[PRAAx] distanceBounded (qmul (phase p N u) (sample p q N c d a' b i))
      (signed back (sample p q N c d a b i)) (two*error) (unit t) := by
  let x := zabs (wave N b i)
  let r := weight q x (two*N) c d
  have h := Common.one_le_mul _ _ Common.one_le_two hN
  have hr : Γ ⊢[PRAAx] bounded r two one := observation_bound q _ _ (Common.one_le_mul _ _ hd (Common.one_le_mul _ _ h h))
  have step := rotate back p N t _ _ _ _ hN hp rel
  exact GaussianRationalReciprocal.bound_congr (regroup back r _ _ _).eqSymm (.eqRefl _) (.eqRefl _)
    (distance_mul_left_one (unit_positive t) hr step)

#print axioms rotate
#print axioms weighted

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaPeakRotate
