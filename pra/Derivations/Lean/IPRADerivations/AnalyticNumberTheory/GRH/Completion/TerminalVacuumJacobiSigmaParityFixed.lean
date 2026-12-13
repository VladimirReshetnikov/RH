import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaParityStability

/-! The gauged product of two fixed normalized Jacobi points is approximated by the raw window product times the same squared reciprocal at every address. -/

set_option autoImplicit false
set_option maxHeartbeats 185000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityFixed

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalMetric (distanceBounded bounded)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_triangle_same distance_radius_mono
  distance_radius_mono_den norm_from_distance_same)
open GaussianRationalHorner (qmul qadd)
open GaussianRationalSyntheticDivision (qmul_congr qadd_congr)
open GaussianEuclideanDistanceName (pointCN)
open GaussianNameArithmetic (multiplyF multiplyData multiplyModulus multiply_fast product_distance
  addF addData add_fast)
open GaussianNameBounds (U sample_bound)
open GaussianNameEquivalence (point_at_later crossEquivalent cross_trans cross_symm cross_diagonal_at)
open GaussianNameRingLaws (multiply_sample_error add_sample_error)
open GaussianRationalPowerAlgebra (qmul_shuffle)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalReciprocal (bounded_product_one)
open TerminalVacuumJacobiChartOverlap (jF jData)
open TerminalVacuumJacobiPointName (point_name)
open TerminalVacuumJacobiScheduled (tail)
open TerminalVacuumJacobiSigmaCoordinates (halfAddress)
open TerminalVacuumJacobiSigmaParityGauged (scalarF scalar scalar_name)
open TerminalVacuumJacobiSigmaParityQuotient (normalized rawWindow)
open TerminalVacuumJacobiSigmaParityPaidTable (native inner later finitePair reserve)
open TerminalVacuumJacobiSigmaParityRectangle (rectangleF)
open TerminalVacuumJacobiSigmaParityStability (cost)
local notation "originInv" => TerminalVacuumJacobiSigmaParityQuotient.reciprocal

variable {n : ℕ} {Γ : List (Fm PTm n)}

def atPoint (B d : PTm n) (a b : ZT n) := jData (two*B) d (halfAddress B a) b
def pairF := multiplyF jF jF
def pairData (B d : PTm n) (a b r s : ZT n) :=
  multiplyData jF jF (atPoint B d (a+r) (b+s)) (atPoint B d (a-r) (b-s))

def fixedF := multiplyF scalarF pairF
def fixed (B d : PTm n) (a b r s : ZT n) :=
  multiplyData scalarF pairF (scalar B b s) (pairData B d a b r s)

def price (B d : PTm n) (a b r s : ZT n) :=
  cost scalarF pairF (scalar B b s) (pairData B d a b r s) two
    (cost jF jF (atPoint B d (a+r) (b+s)) (atPoint B d (a-r) (b-s)) one one)

def square (B d T m h : PTm n) :=
  let R := originInv (two*B) d T m h
  qmul R R

def windows (B d T m h : PTm n) (a b r s : ZT n) :=
  qmul (rawWindow (two*B) d T m h (halfAddress B (a+r)) (b+s))
    (rawWindow (two*B) d T m h (halfAddress B (a-r)) (b-s))

theorem at_name (B d : PTm n) (a b : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] pointCN jF (atPoint B d a b) :=
  point_name _ _ _ _ (Common.one_le_mul _ _ Common.one_le_two hB) hd

theorem fixed_name (B d : PTm n) (a b r s : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] pointCN fixedF (fixed B d a b r s) :=
  multiply_fast _ _ _ _ (scalar_name B b s hB)
    (multiply_fast _ _ _ _ (at_name B d (a+r) (b+s) hB hd) (at_name B d (a-r) (b-s) hB hd))

theorem square_bound (B d T m h : PTm n) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (ht : Γ ⊢[PRAAx] le (tail d (unit m)) T) :
    Γ ⊢[PRAAx] bounded (square B d T m h)
      (TerminalVacuumJacobiNormalizedCofinal.inverseCap d*TerminalVacuumJacobiNormalizedCofinal.inverseCap d) one := by
  have z := TerminalVacuumJacobiSigmaParityQuotient.reciprocal_bound (two*B) d T m h hd ht
  exact bounded_product_one z z

private theorem reorder (g r x y : PTm n) : Γ ⊢[PRAAx]
    qmul g (qmul (qmul r x) (qmul r y)) ≐ qmul (qmul r r) (qmul g (qmul x y)) := by
  ipra_gauss_eq

theorem approximate (B d T m h : PTm n) (a b r s : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (ht : Γ ⊢[PRAAx] le (tail d (unit m)) T) (late : Γ ⊢[PRAAx] le m h) :
    Γ ⊢[PRAAx] distanceBounded (ap2 fixedF m (fixed B d a b r s))
      (qmul (square B d T m h) (qmul (ap2 scalarF h (scalar B b s)) (windows B d T m h a b r s)))
      (price B d a b r s) (unit m) := by
  have hN := Common.one_le_mul _ _ Common.one_le_two hB
  have first := TerminalVacuumJacobiSigmaParityQuotient.close (two*B) d T m h
    (halfAddress B (a+r)) (b+s) hN hd ht
  have last := TerminalVacuumJacobiSigmaParityQuotient.close (two*B) d T m h
    (halfAddress B (a-r)) (b-s) hN hd ht
  have x := at_name B d (a+r) (b+s) hB hd
  have y := at_name B d (a-r) (b-s) hB hd
  have z := scalar_name B b s hB
  have g := distance_symmetric _ _ _ _ (unit_positive _) (point_at_later _ _ _ _ z late)
  have pair := TerminalVacuumJacobiSigmaParityStability.multiply _ _ _ _ _ _ _ _ _ x y first last
  have all := TerminalVacuumJacobiSigmaParityStability.multiply _ _ _ _ _ _ _ _ _ z
    (multiply_fast _ _ _ _ x y) g pair
  exact distance_congr (.eqRefl _) (reorder _ _ _ _) (.eqRefl _) (.eqRefl _) all

#print axioms at_name
#print axioms fixed_name
#print axioms square_bound
#print axioms approximate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityFixed
