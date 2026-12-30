import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumQuadraticGaussName
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumQuadraticGaussSquare
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.GaussianNamedCyclotomicMeasure
import IPRADerivations.Analysis.Polynomials.Coefficients.NamedCoefficients.GaussianNamedQuadraticPolynomial
import IPRADerivations.Analysis.Exponential.Estimates.Shells.GaussianEnergyEntry

/-! # Escape from a box via the ordinary quadratic Gauss basis

The choice of a phase precision and the quadratic square estimate are
internal to this derivation. The measurement input compares the named
polynomial at each primitive phase with a named linear form on the
coordinates, with no timing hypotheses. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumQuadraticGaussBox

open_ipra

open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianNamedFiniteProductFamily (regularRows)
open GaussianNamedCyclotomicMeasure (valueF point phaseClock measurements observations late)
open GaussianNamedQuadraticPolynomial (coefficients data caps read)
open GaussianGeneralPolynomialSamples (sample sample_length ascending_coefficient)
open GaussianGeneralPolynomialValueName (nameData exponent)
open GaussianCyclotomicRecovery (amplification)
open GaussianBoundedConstantProductName (clock)
open GaussianEnergyShell (vector threshold escapes_at)
open TerminalVacuumQuadraticGaussName (nameF precision name_at le_precision name_bound point_name)
open TerminalVacuumQuadraticGaussBasis (radius)
open TerminalVacuumQuadraticGaussSquare (squareClock signed_square_paid)
open TerminalVacuumCyclotomicPowers (cap)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def scale (P d H : PTm n) := succ (amplification P * (H+one) * (two*(one+radius d)))

def test (f g : PR 2) (t u w : PTm 2) (N x y H P d r A B C D : PTm n) :=
  measurements (coefficients nameF) f g t u w N x y H P (pred (phi P)) cap (data r d A B C D)

/-- Each evaluation is a fast complex name, including when the top coefficient vanishes. -/
theorem value_regular (P d r A B C D j : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hd : Γ ⊢[PRAAx] le one d) (hj : Γ ⊢[PRAAx] lt j (phi P))
    (h : Γ ⊢[PRAAx] caps (succ (pred (phi P))) r C D) :
    Γ ⊢[PRAAx] GaussianEuclideanDistanceName.pointCN (valueF (coefficients nameF))
      (nameData (coefficients nameF) (pred (phi P)) cap (data r d A B C D) (point P j)) :=
  GaussianNamedCyclotomicMeasure.value_fast _ _ _ _ _ hP hj
    (GaussianNamedQuadraticPolynomial.regular nameF _ _ _ _ _ _ _ (point_name d hd) h)

theorem outside (f g : PR 2) (t u w : PTm 2) (N x y H P d r A B C D i : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hd : Γ ⊢[PRAAx] Primes.prime d)
    (class7 : Γ ⊢[PRAAx] rem d (num 8) ≐ num 7)
    (hr : Γ ⊢[PRAAx] le (two*(two*scale P d H)) r)
    (hf : Γ ⊢[PRAAx] regularRows f t N x)
    (measured : Γ ⊢[PRAAx] test f g t u w N x y H P d r A B C D)
    (hi : Γ ⊢[PRAAx] lt i (phi P))
    (ha : Γ ⊢[PRAAx] le (Common.ad (entry A i) (entry B i)) r)
    (hc : Γ ⊢[PRAAx] le (Common.ad (entry C i) (entry D i)) r)
    (top : Γ ⊢[PRAAx] (Common.ad (entry A i) (entry B i) ≐ r) ⋎
      (Common.ad (entry C i) (entry D i) ≐ r)) :
    Γ ⊢[PRAAx] neg (GaussianNamedEnergy.inside f t N x zero r (two*scale P d H)) := by
  let m := pred (phi P)
  let a := coefficients nameF
  let z := data r d A B C D
  let q := TerminalVacuumCyclotomicPairSeparation.clock P + squareClock d two
  let s := exponent a m cap z q
  let p := phaseClock s
  let l := clock s r
  have pos := le_trans Common.one_le_two hd.andE₁
  have hp := le_trans (le_add_right _ _) (late (Γ := Γ) a m cap z q)
  have hq : Γ ⊢[PRAAx] le q s := le_add_right _ _
  have hl : Γ ⊢[PRAAx] le (squareClock d two) (precision d l) :=
    le_trans (le_add_left _ _) (le_trans hq (le_trans (le_add_right _ _) (le_precision d l)))
  have len := (sample_length (Γ := Γ) a m s z).eqTrans
    (Common.pos_of_one_le (le_trans (Common.one_le_succ i) hi)).eqSymm
  have coeff := (ascending_coefficient (Γ := Γ) a m s z i (Common.le_pred_of_lt hi)).eqTrans
    (read nameF i s r d A B C D)
  have raw := observations a f g t u w zero N x y H P m cap z q measured
  have sq := signed_square_paid d (precision d l) two hd class7 Common.one_le_two hl
  exact GaussianCyclotomicBox.signed_outside f g t u w zero N x y H (sample a m s z) p P i r
    (scale P d H) (ap2 nameF l d) d (radius d) (entry A i) (entry B i) (entry C i) (entry D i)
    hP hp len hi (le_refl _) hr hf raw pos (name_bound d l pos)
    (GaussianRationalDistanceOrder.distance_congr
      (GaussianRationalSyntheticDivision.qmul_congr (name_at d l).eqSymm (name_at d l).eqSymm)
      (.eqRefl _) (.eqRefl _) (.eqRefl _) sq)
    coeff ha hc top

/-- Small shells require only regular coordinates. In the tail, the
measurements for one extremal polynomial suffice for the energy test. -/
theorem vector_of_measurements (f g : PR 2) (t u w : PTm 2) (N x y H P d r A B C D i base : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hd : Γ ⊢[PRAAx] Primes.prime d)
    (class7 : Γ ⊢[PRAAx] rem d (num 8) ≐ num 7)
    (cut : Γ ⊢[PRAAx] le (threshold (GaussianOrderedTimeShell.rank base) (two*scale P d H)) (fstT base))
    (hf : Γ ⊢[PRAAx] regularRows f t N x)
    (tail : Γ ⊢[PRAAx] le (fstT base) r ⟶
      test f g t u w N x y H P d r A B C D ⋏ lt i (phi P) ⋏
      le (Common.ad (entry A i) (entry B i)) r ⋏ le (Common.ad (entry C i) (entry D i)) r ⋏
      ((Common.ad (entry A i) (entry B i) ≐ r) ⋎ (Common.ad (entry C i) (entry D i) ≐ r))) :
    Γ ⊢[PRAAx] vector f t N x r base (two*scale P d H) := by
  let b := scale P d H
  have pos : Γ ⊢[PRAAx] le one b := Common.one_le_succ _
  have small : Γ ⊢[PRAAx] le (two*(two*b)) (fstT base) := by
    have mono : Γ ⊢[PRAAx] le b (two*b) :=
      le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right b Common.one_le_two)
    exact le_trans (mul_le_mul_left two (mul_le_mul_left two mono))
      (le_trans (GaussianEnergyShell.four_le _ (two*b) (Common.one_le_two_mul _ pos)) cut)
  refine .andI hf (.impI (escapes_at f t N x r (two*b) zero ?_))
  have h := tail.wk.impE Prf.hyp0
  ipra_rcases h as ⟨obs,hi,ha,hc,top⟩
  exact outside f g t u w N x y H P d r A B C D i hP.wk hd.wk class7.wk
    (le_trans small.wk Prf.hyp0) hf.wk obs hi ha hc top

#print axioms value_regular
#print axioms outside
#print axioms vector_of_measurements

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumQuadraticGaussBox
