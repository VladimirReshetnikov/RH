import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexedClearing

/-! The finite power-basis test from one monic annihilating relation.
The only local inputs are the integral coefficients of the recurrence
and its equality in the unscaled monic algebra. -/

set_option autoImplicit false
set_option maxHeartbeats 230000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexedAnnihilator

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence_length)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianPolynomialMonicCompanion (rowShape)
open GaussianScalarDiagonalDeterminant (diagonal)
open Primes (prime)
open RationalGaussianEmbedding (embed)
open RationalPrimeValuation (ratio)
open TerminalCrossScalar (rows shaped)
open TerminalIndexedCompanion (companion integral_companion unit integral_unit)
open TerminalIndexedIteration (stable)
open TerminalIndexedMatrix (lift mul same trans symm compose assoc refl)
open TerminalIndexedOrbit (basis vector)
open TerminalIndexedRelation (relation action initial factor)
open TerminalLocalCoefficient (coefficients)
open TerminalLocalIndex (repetitions)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def loss (p F m G S : PTm n) (a : ZT n) :=
  TerminalIndexedClearing.loss p (rows F m) (rows G m) m S a.pos a.neg

def test (p F m G S C : PTm n) (a : ZT n) :=
  coefficients p C m ⋏ relation p (rows F m) (rows G m) m S a.pos a.neg zero C

private theorem scale_commuting (A B H D T m : PTm n)
    (unscaled : Γ ⊢[PRAAx] same (mul A B m) (mul B H m) m)
    (cleared : Γ ⊢[PRAAx] same D (mul T B m) m)
    (comm : Γ ⊢[PRAAx] same (mul T A m) (mul A T m) m) :
    Γ ⊢[PRAAx] same (mul A D m) (mul D H m) m := by
  have left := trans (compose (refl A m) cleared) (symm (assoc A T B m))
  have shift := trans (compose (symm comm) (refl B m)) (assoc T A B m)
  have right := trans (symm (assoc T B H m)) (compose (symm cleared) (refl H m))
  exact trans (trans left shift) (trans (compose (refl T m) unscaled) right)

private theorem scale (A B H D d m : PTm n)
    (unscaled : Γ ⊢[PRAAx] same (mul A B m) (mul B H m) m)
    (cleared : Γ ⊢[PRAAx] same D (mul (diagonal d m m) B m) m) :
    Γ ⊢[PRAAx] same (mul A D m) (mul D H m) m :=
  scale_commuting A B H D (diagonal d m m) m unscaled cleared (TerminalIndexedScale.commute d A m)

theorem scaled (p F G m S a b v C : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (len : Γ ⊢[PRAAx] length F ≐ m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero)
    (h : Γ ⊢[PRAAx] relation p F G m S a b zero C) :
    Γ ⊢[PRAAx] stable p F G m S a b (basis p F G m S a b v) (companion C m) :=
  scale (factor p F G m S a b) (lift (basis p F G m S a b zero) m)
    (lift (companion C m) m) (lift (basis p F G m S a b v) m) (embed (ratio p v zero)) m
    (action p F G m S a b zero C hp len hf h)
    (TerminalIndexedClearing.agreement p F G m S a b v hp len hf)

theorem all_powers (p F m G S C : PTm n) (a : ZT n) (j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (h : Γ ⊢[PRAAx] test p F m G S C a) :
    Γ ⊢[PRAAx] TerminalLocalCompanion.rows p
      (vector p (rows F m) (rows G m) m S a.pos a.neg (loss p F m G S a) j) m := by
  let f := rows F m
  let g := rows G m
  let v := loss p F m G S a
  let B := basis p f g m S a.pos a.neg v
  have len := sequence_length (Γ := Γ) TerminalCrossScalar.body m F
  have hf := shaped (Γ := Γ) F m
  have ib := TerminalIndexedClearing.integral p f g m S a.pos a.neg hp len hf
  exact TerminalIndexedBasis.all_powers p f g m S a.pos a.neg v B (companion C m) (unit m) j
    hp hm len hf ib (integral_companion p C m hp h.andE₁) (integral_unit p m hp)
    (initial p f g m S a.pos a.neg v) (scaled p f g m S a.pos a.neg v C hp len hf h.andE₂)

theorem digits (p F m G S C : PTm n) (a : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (h : Γ ⊢[PRAAx] test p F m G S C a) :
    Γ ⊢[PRAAx] TerminalIndexedPrice.digits p F m G S (loss p F m G S a) a :=
  all_powers p F m G S C a (repetitions m (loss p F m G S a)) hp hm h

#print axioms all_powers
#print axioms digits

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexedAnnihilator
