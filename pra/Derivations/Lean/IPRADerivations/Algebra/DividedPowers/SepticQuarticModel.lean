import IPRADerivations.Algebra.DividedPowers.SepticSquareUnit
import IPRADerivations.Algebra.DividedPowers.SepticSquareLeading
import IPRADerivations.Algebra.DividedPowers.SepticScalarLeading
import IPRADerivations.Algebra.DividedPowers.ScalarActionMap
import IPRADerivations.Algebra.DividedPowers.QuarticPrime
import IPRADerivations.Algebra.DividedPowers.SepticSquareRows

/-! # The quartic action from the degree-`p²` model

For a prime `p` in the classes `5, 13, 17 (mod 28)`, the row `p²` of `[p]` in the
algebra of `X⁴ = 63` is fixed by the unit (`scalar_action_fixed`) and squares to
one given the global model (`septic_leading_square`). A square root of one there
is a scalar `b_0·1` with `p ∤ b_0` (`septic_root_scalar`, `septic_root_unit`).
With the vanishing below `p²` (`septic_prime_square`) this is
`septicLeading p (p*p) b_0`, the input of `quartic_action_of_leading`.

The only hypothesis left is `squareModel`: the Kummer multiple of degree `p²`. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.Cleared

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (basis)
open LeanProofs.IPRA.Algebra.PolynomialWords (weightedRoot weighted_root_lt septicSquareClass
  septic_square_conditions_at)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open Coefficients
open OrdinaryRing TableRing
open LeanProofs.IPRA.PTm (num)
open LeanProofs.IPRA.Foundations.NumeralPrimes (num_le)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)

variable [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  [PackedMonicCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-- The leading row of the quartic action, from the degree-`p²` model. -/
theorem septic_leading_of_model (p Φ Ψ e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (residue : Γ ⊢[PRAAx] septicSquareClass p) (model : Γ ⊢[PRAAx] squareModel p Φ Ψ e) :
    let b := entry (scalarAction p (num 4) (weightedRoot p (num 63) one) zero (p * p)
      (basis p (num 4) one) p) (p * p)
    Γ ⊢[PRAAx] septicLeading p (p * p) (entry b zero) ⋏ neg (dvd p (entry b zero)) := by
  intro b
  let W := weightedRoot p (num 63) one
  let u := coeffUnit p (num 4) W zero
  let A := scalarAction p (num 4) W zero (p * p) (basis p (num 4) one) p
  have conds := septic_square_conditions_at hp residue
  have h2 := hp.andE₁
  have pos := le_trans Common.one_le_two h2
  have hD : Γ ⊢[PRAAx] le one (num 4) := num_le (a := 1) (b := 4) (by decide)
  have hW : Γ ⊢[PRAAx] lt W (pw p (num 4)) := weighted_root_lt p (num 63) (num 4) one pos hD
  let c : TableContext Γ := ⟨p, num 4, W, zero, p * p, h2, hD, hW⟩
  have fixA : Γ ⊢[PRAAx] jetAct p (num 4) W zero (succ (p * p)) u A ≐ A :=
    scalar_action_fixed c (basis p (num 4) one) p
  have hi : Γ ⊢[PRAAx] lt (p * p) (succ (p * p)) := Common.lt_succ_of_le (le_refl _)
  have fix : Γ ⊢[PRAAx] coeffMul p (num 4) W zero u b ≐ b :=
    (jet_act_at _ _ _ _ _ _ _ _ hi).eqSymm.eqTrans (entry_congr fixA (.eqRefl _))
  have sq := septic_leading_square p Φ Ψ e hp residue model
  have bs := septic_root_scalar p b hp conds.andE₁ conds.andE₂ fix sq
  have unit := septic_root_unit p b hp conds.andE₁ conds.andE₂ fix sq
  refine .andI ?_ unit.andE₂
  unfold septicLeading scalarLeading
  exact .impI (.andI (septic_prime_square p hp residue).wk bs.wk)

/-- The leading row of the quartic action, from the degree-`p²` model in the rows up to `2p²`. -/
theorem septic_leading_of_rows_model (p D Φ Ψ e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (residue : Γ ⊢[PRAAx] septicSquareClass p) (hDm : Γ ⊢[PRAAx] le (p * p + p * p) D)
    (model : Γ ⊢[PRAAx] squareRowsModel p D Φ Ψ e) :
    let b := entry (scalarAction p (num 4) (weightedRoot p (num 63) one) zero (p * p)
      (basis p (num 4) one) p) (p * p)
    Γ ⊢[PRAAx] septicLeading p (p * p) (entry b zero) ⋏ neg (dvd p (entry b zero)) := by
  intro b
  let W := weightedRoot p (num 63) one
  let u := coeffUnit p (num 4) W zero
  let A := scalarAction p (num 4) W zero (p * p) (basis p (num 4) one) p
  have conds := septic_square_conditions_at hp residue
  have h2 := hp.andE₁
  have pos := le_trans Common.one_le_two h2
  have hD : Γ ⊢[PRAAx] le one (num 4) := num_le (a := 1) (b := 4) (by decide)
  have hW : Γ ⊢[PRAAx] lt W (pw p (num 4)) := weighted_root_lt p (num 63) (num 4) one pos hD
  let c : TableContext Γ := ⟨p, num 4, W, zero, p * p, h2, hD, hW⟩
  have fixA : Γ ⊢[PRAAx] jetAct p (num 4) W zero (succ (p * p)) u A ≐ A :=
    scalar_action_fixed c (basis p (num 4) one) p
  have hi : Γ ⊢[PRAAx] lt (p * p) (succ (p * p)) := Common.lt_succ_of_le (le_refl _)
  have fix : Γ ⊢[PRAAx] coeffMul p (num 4) W zero u b ≐ b :=
    (jet_act_at _ _ _ _ _ _ _ _ hi).eqSymm.eqTrans (entry_congr fixA (.eqRefl _))
  have sq := septic_leading_square_rows p D Φ Ψ e hp residue hDm model
  have bs := septic_root_scalar p b hp conds.andE₁ conds.andE₂ fix sq
  have unit := septic_root_unit p b hp conds.andE₁ conds.andE₂ fix sq
  refine .andI ?_ unit.andE₂
  unfold septicLeading scalarLeading
  exact .impI (.andI (septic_prime_square p hp residue).wk bs.wk)

/-- The leading row of the quartic action, from the degree-`p²` model with `Φ` at length `D + 1`. -/
theorem septic_leading_of_rows_model_at (p D Φ Ψ e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (residue : Γ ⊢[PRAAx] septicSquareClass p) (hDm : Γ ⊢[PRAAx] le (p * p + p * p) D)
    (model : Γ ⊢[PRAAx] squareRowsModelAt p D Φ Ψ e) :
    let b := entry (scalarAction p (num 4) (weightedRoot p (num 63) one) zero (p * p)
      (basis p (num 4) one) p) (p * p)
    Γ ⊢[PRAAx] septicLeading p (p * p) (entry b zero) ⋏ neg (dvd p (entry b zero)) := by
  intro b
  let W := weightedRoot p (num 63) one
  let u := coeffUnit p (num 4) W zero
  let A := scalarAction p (num 4) W zero (p * p) (basis p (num 4) one) p
  have conds := septic_square_conditions_at hp residue
  have h2 := hp.andE₁
  have pos := le_trans Common.one_le_two h2
  have hD : Γ ⊢[PRAAx] le one (num 4) := num_le (a := 1) (b := 4) (by decide)
  have hW : Γ ⊢[PRAAx] lt W (pw p (num 4)) := weighted_root_lt p (num 63) (num 4) one pos hD
  let c : TableContext Γ := ⟨p, num 4, W, zero, p * p, h2, hD, hW⟩
  have fixA : Γ ⊢[PRAAx] jetAct p (num 4) W zero (succ (p * p)) u A ≐ A :=
    scalar_action_fixed c (basis p (num 4) one) p
  have hi : Γ ⊢[PRAAx] lt (p * p) (succ (p * p)) := Common.lt_succ_of_le (le_refl _)
  have fix : Γ ⊢[PRAAx] coeffMul p (num 4) W zero u b ≐ b :=
    (jet_act_at _ _ _ _ _ _ _ _ hi).eqSymm.eqTrans (entry_congr fixA (.eqRefl _))
  have sq := septic_leading_square_rows_at p D Φ Ψ e hp residue hDm model
  have bs := septic_root_scalar p b hp conds.andE₁ conds.andE₂ fix sq
  have unit := septic_root_unit p b hp conds.andE₁ conds.andE₂ fix sq
  refine .andI ?_ unit.andE₂
  unfold septicLeading scalarLeading
  exact .impI (.andI (septic_prime_square p hp residue).wk bs.wk)

/-- The quartic action from the model with `Φ` at length `D + 1`. -/
theorem quartic_action_of_rows_model_at (p D Φ Ψ e : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (residue : Γ ⊢[PRAAx] septicSquareClass p)
    (hDm : Γ ⊢[PRAAx] le (p * p + p * p) D) (model : Γ ⊢[PRAAx] squareRowsModelAt p D Φ Ψ e) :
    QuarticAction Γ p := by
  have h := septic_leading_of_rows_model_at p D Φ Ψ e hp residue hDm model
  exact quartic_action_of_leading p _ hp residue h.andE₂ h.andE₁

/-- The quartic action at a prime `p ≡ 5, 13, 17 (mod 28)`, from the degree-`p²` model in the rows
up to `2p²` at any length `D + 1 ≥ 2p² + 1`. -/
theorem quartic_action_of_rows_model (p D Φ Ψ e : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (residue : Γ ⊢[PRAAx] septicSquareClass p)
    (hDm : Γ ⊢[PRAAx] le (p * p + p * p) D) (model : Γ ⊢[PRAAx] squareRowsModel p D Φ Ψ e) :
    QuarticAction Γ p := by
  have h := septic_leading_of_rows_model p D Φ Ψ e hp residue hDm model
  exact quartic_action_of_leading p _ hp residue h.andE₂ h.andE₁

/-- The quartic action at a prime `p ≡ 5, 13, 17 (mod 28)`, from the degree-`p²` model. -/
theorem quartic_action_of_model (p Φ Ψ e : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (residue : Γ ⊢[PRAAx] septicSquareClass p)
    (model : Γ ⊢[PRAAx] squareModel p Φ Ψ e) :
    QuarticAction Γ p := by
  have h := septic_leading_of_model p Φ Ψ e hp residue model
  exact quartic_action_of_leading p _ hp residue h.andE₂ h.andE₁

/-- The test formula of the model route. -/
def quarticModelTest (p Φ Ψ e : PTm n) : Fm PTm n :=
  prime p ⋏ septicSquareClass p ⋏ squareModel p Φ Ψ e

/-- `QuarticPrime` from the model test, in place of the leading-row test. -/
theorem QuarticPrime.of_model {Ω : Set (Fm PTm n)} {p Φ Ψ e : PTm n}
    (h : quarticModelTest p Φ Ψ e ∈ Ω) : QuarticPrime Ω p :=
  ⟨_, h, fun _ t => ⟨t.andE₁, t.andE₂.andE₁,
    quartic_action_of_model p Φ Ψ e t.andE₁ t.andE₂.andE₁ t.andE₂.andE₂⟩⟩

#print axioms septic_leading_of_model
#print axioms quartic_action_of_model
#print axioms QuarticPrime.of_model
#print axioms quartic_action_of_rows_model
#print axioms quartic_action_of_rows_model_at

end LeanProofs.IPRA.Algebra.DividedPowers.Cleared
