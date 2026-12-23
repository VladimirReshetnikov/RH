import IPRADerivations.Algebra.DividedPowers.HorizontalThetaFormula
import IPRADerivations.Algebra.DividedPowers.TranslatedThetaAction
import IPRADerivations.Algebra.DividedPowers.NegativeRootInverse
import IPRADerivations.Algebra.DividedPowers.MarkedBalance
import IPRADerivations.Algebra.FiniteSeries.IntegralTwistMap

/-! # A horizontal equation giving a coordinate action after base change

The source ring needs only the square of the speed. The longer
identity gives an action on the translated coordinate over the
target ring as well as the polynomial test at the requested length. -/

set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 15000

namespace LeanProofs.IPRA.Algebra.DividedPowers.Cleared

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open Coefficients TableRing

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def mappedThetaAction (f : PTm 2) (q J r s x d a z δ j m P e : PTm n) :=
  let Q := jetMap f (succ (succ (succ m))) x P
  let w := negativeRootInverse q J j z
  OrdinaryRing.thetaAction q J r s d (inst2 f a x) δ m Q (inst2 f e x) w

omit [Coefficients] in
ipra_subst mappedThetaAction [subst_jetMap,subst_negativeRootInverse,subst_inst2,
  OrdinaryRing.subst_thetaAction]

variable [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]

theorem horizontal_action_map (f : PTm 2) (p k D R S J r s x d a z δ j m P e : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (odd : Γ ⊢[PRAAx] rem p two ≐ one)
    (hd : Γ ⊢[PRAAx] le one d) :
    let q := pw p k
    ∀ (hq : Γ ⊢[PRAAx] le two q) (_ : Γ ⊢[PRAAx] le one D)
      (_ : Γ ⊢[PRAAx] lt R (pw q D))
      (hJ : Γ ⊢[PRAAx] le one J) (hr : Γ ⊢[PRAAx] lt r (pw q J)),
    let B := coeffScalar q D R S (pred q * δ)
    let A := inst2 f a x
    let Q := jetMap f (succ (succ (succ m))) x P
    let g := mappedThetaAction f q J r s x d a z δ j m P e
    let Y := translatedCoordinate p k J r s d A
    let b : TableContext Γ := ⟨q,J,r,s,d,hq,hJ,hr⟩
    (Γ ⊢[PRAAx] coeffHom f q D R S q J r s x) →
    (Γ ⊢[PRAAx] coeffMul q J r s z z ≐ coeffScale q J (pred q) (coeffScalar q J r s δ)) →
    (Γ ⊢[PRAAx] rem (j*δ) q ≐ one) →
    (Γ ⊢[PRAAx] entry P zero ≐ coeffUnit q D R S) →
    (Γ ⊢[PRAAx] horizontalThetaFormula q D R S (succ (succ d)) a B δ m P e) →
    (Γ ⊢[PRAAx] jetRescale q J r s (succ d) z Y ≐ evalJet q J r s d (succ d) Y g) ∧
    (Γ ⊢[PRAAx] entry Q zero ≐ coeffUnit q J r s) ∧
    constantTable b (entry Q one) = constantTable b (inst2 f (entry P one) x) ∧
    curveThetaTest b A (coeffZero q J) z δ m Q (constantTable b (inst2 f e x)) := by
  intro q hq hD hR hJ hr B A Q g Y b hom root inv hP formula
  let : UnitalCoefficients := ⟨MonicCoefficients.monic_unit_action⟩
  let N := succ (succ d)
  let src : TableContext Γ := ⟨q,D,R,S,N,hq,hD,hR⟩
  let dst : TableContext Γ := ⟨q,J,r,s,N,hq,hJ,hr⟩
  let mid := atLength dst (succ d)
  let w := negativeRootInverse q J j z
  have sq : constantTable dst (inst2 f B x) = constantTable dst z ^ 2 := by
    have eq := coeff_map_scalar f q D R S q J r s x (pred q * δ) hq hD hR hq hJ hr hom
    rw [_root_.pow_two, ← constant_table_mul]
    exact constant_table_congr dst (eq.eqTrans (root.eqTrans
      (scale_mul q J (pred q) δ (coeffUnit q J r s) (le_trans Common.one_le_two hq))).eqSymm)
  have moved := horizontal_theta_map f q D R S J r s x N a B z δ m P e hq hD hR hJ hr hom sq
    (horizontal_theta_of_formula src a B δ m P e formula)
  have unit := jet_map_initial_unit f q D R S q J r s x (succ (succ (succ m))) P hom
    (Common.one_le_succ _) hP
  have speed := negative_root_inverse mid z δ j root inv
  have act := translated_theta_action p k J r s d A z δ m Q (inst2 f e x) w
    hp hq hJ hr hd odd unit speed moved
  have short := curve_theta_restrict dst d (le_trans (le_succ_self _) (le_succ_self _))
    A (coeffZero q J) z δ m Q (constantTable dst (inst2 f e x)) moved
  rw [restrict_constant] at short
  exact ⟨act,unit,constant_table_congr b
    (jet_map_at f _ x P one (Common.succ_le_succ (Common.one_le_succ _))),short⟩

#print axioms horizontal_action_map

end LeanProofs.IPRA.Algebra.DividedPowers.Cleared
