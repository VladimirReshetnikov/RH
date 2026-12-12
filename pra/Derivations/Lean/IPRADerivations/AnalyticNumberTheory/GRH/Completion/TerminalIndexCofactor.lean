import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexComposite

/-! An integral cofactor in the same monic quotient certifies an
index bound. If D Z is p^a modulo the field relation then the matrix
of Z sends the unit to a preimage, with exponent a or any higher
allowance. -/

set_option autoImplicit false
set_option maxHeartbeats 135000
set_option maxRecDepth 6600

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence_length)
open Primes (prime)
open RationalMonicScalarNorm (multiplicationMatrix)
open RationalMonicSplitProduct (productRemainder)
open RationalPrimeValuation (ratio)
open TerminalCrossScalar (rows shaped)
open TerminalIndexedAction (action subst_action)
open TerminalIndexedMatrix (same lift mul compose symm refl)
open TerminalIndexedCompanion (unit)
open TerminalLocalCoefficient (coefficients)
open TerminalLocalConstant (constant)
open TerminalInverseColumn (represented)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem cofactor_action (F D Z m c : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (e : Γ ⊢[PRAAx] productRemainder (rows F m) D (rows Z m) m ≐ constant c m) :
    Γ ⊢[PRAAx] same (mul (action (rows F m) D m)
      (lift (multiplicationMatrix (rows F m) (rows Z m) m) m) m) (scaleMatrix c m) m := by
  let f := rows F m
  let z := rows Z m
  have a := compose (refl (action f D m) m) (represented f z m hm (shaped _ _) (shaped _ _))
  have b := symm (TerminalIndexedAction.product f D z m hm (sequence_length _ _ _) (shaped _ _))
  have t := TerminalIndexedMatrix.trans a b
  have one := TerminalIndexedAction.start f D m c hm
  unfold TerminalIndexedAction.power at one
  ipra_rw [TerminalLocalRemainder.start f D m c] at one using [TerminalIndexedMatrix.subst_same,subst_action]
  change Γ ⊢[PRAAx] productRemainder f D z m ≐ constant c m at e
  ipra_rw [e] at t using [TerminalIndexedMatrix.subst_same,subst_action]
  exact TerminalIndexedMatrix.trans t one

def cofactor (p F D Z m a c : PTm n) :=
  le a c ⋏ coefficients p Z m ⋏
  productRemainder (rows F m) D (rows Z m) m ≐ constant (ratio p a zero) m

def extension (p F Z m a c : PTm n) :=
  dilate (slack p a c) (multiplicationMatrix (rows F m) (rows Z m) m) m

theorem unit_of_cofactor (p F D Z m a c : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (hf : Γ ⊢[PRAAx] coefficients p F m)
    (src : Γ ⊢[PRAAx] cofactor p F D Z m a c) :
    Γ ⊢[PRAAx] onUnit p (action (rows F m) D m) (extension p F Z m a c) m (ratio p c zero) := by
  let Y := multiplicationMatrix (rows F m) (rows Z m) m
  have h := cofactor_action F D Z m _ hm src.andE₂.andE₂
  have t : Γ ⊢[PRAAx] RationalDeterminantPrimeIntegral.integralMatrix p Y m :=
    TerminalLocalStandard.matrix p (rows F m) (rows Z m) m hp hm (shaped _ _) (shaped _ _)
      (TerminalLocalBasis.field _ _ _ hf) (TerminalLocalBasis.field _ _ _ src.andE₂.andE₁)
  have first : Γ ⊢[PRAAx] integralFirst p Y m := by
    unfold integralFirst
    ipra_enter [hi] with [t] using [RationalDeterminantPrimeIntegral.subst_integralMatrix]
    exact TerminalIndexedLattice.at_cell _ _ _ _ _ t hi (le_trans (Common.one_le_succ _) hi)
  exact enlarge_unit p a c (action (rows F m) D m) Y m hp src.andE₁
    (.andI (TerminalIndexedColumn.restrict (symm h)) first)

theorem inside_of_cofactor (p F D Z m a c B U : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (ha : Γ ⊢[PRAAx] le a c)
    (e : Γ ⊢[PRAAx] productRemainder (rows F m) D (rows Z m) m ≐ constant (ratio p a zero) m)
    (stable : Γ ⊢[PRAAx] TerminalLatticeMap.carries p
      (lift (multiplicationMatrix (rows F m) (rows Z m) m) m) B B U m) :
    Γ ⊢[PRAAx] inside p (ratio p c zero) (action (rows F m) D m) B
      (dilate (slack p a c) U m) m := by
  let A := action (rows F m) D m
  let H := lift (multiplicationMatrix (rows F m) (rows Z m) m) m
  have b := compose (refl A m) (symm stable.andE₂)
  have j := symm (TerminalIndexedMatrix.assoc (Γ := Γ) A H (lift B m) m)
  have k := compose (cofactor_action F D Z m _ hm e) (refl (lift B m) m)
  have r := TerminalIndexedMatrix.trans b j
  have t := TerminalIndexedMatrix.trans r k
  exact enlarge_inside p a c A B U m hp ha (.andI stable.andE₁ t)

#print axioms inside_of_cofactor
#print axioms cofactor_action
#print axioms unit_of_cofactor

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit
