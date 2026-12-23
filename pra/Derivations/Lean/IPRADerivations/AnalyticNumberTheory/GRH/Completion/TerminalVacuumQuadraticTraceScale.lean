import IPRADerivations.Analysis.RationalArithmetic.Representations.RationalCoprimeDenominators
import IPRADerivations.AnalyticNumberTheory.DirichletCharacters.Jacobi.TwistPrimeResidues

/-! The trace pairing of the integral quadratic basis `1, β` has
matrix `[[2,1],[1,−h]]` and determinant `−d`, where `h=(d−1)/2`.
This gives exact integer numerators for both coordinates over `d`. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumQuadraticTraceScale

open_ipra
open LeanProofs.IPRA.Analysis
open RationalArithmetic (add multiply represents)
open RationalIntegerNormalization (normalize normalize_preserves_value)
open RationalRepresentations (represents_self represents_multiply)
open RationalSignedCommonDenominator (rescale add_same)
open RationalSupMetric (denominatorOf numeratorOf)
open RationalNormalForm (positive_integer_cancel)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk _ t)

def trace (a b : PTm n) := add (multiply (normalize (ZT.ofNat two) one) a) b

def betaTrace (h a b : PTm n) := add a (multiply (normalize (-(ZT.ofNat h)) one) b)

def numeratorA (h : PTm n) (u v : ZT n) := ZT.ofNat h*u+v
def numeratorB (u v : ZT n) := u-ZT.ofNat two*v

private theorem integer_multiple (x E : PTm n) (u v : ZT n)
    (represent : Γ ⊢[PRAAx] represents x u E) (integer : Γ ⊢[PRAAx] represents x v one) :
    Γ ⊢[PRAAx] ZT.eq u (ZT.ofNat E*v) := by
  apply positive_integer_cancel (denominatorOf x) _ _ (RationalNormalForm.denominator_positive x)
  ipra_lc [represents] ZT.toZ_eq represent-𝔞(E)*ZT.toZ_eq integer

/-- Invert the two exact traces using the signed integer adjugate
of the quadratic trace pairing. -/
theorem coefficient_scales (d h a b : PTm n) (u v : ZT n)
    (disc : Γ ⊢[PRAAx] d ≐ two*h+one)
    (tu : Γ ⊢[PRAAx] represents (trace a b) u one)
    (tv : Γ ⊢[PRAAx] represents (betaTrace h a b) v one) :
    Γ ⊢[PRAAx] represents a (numeratorA h u v) d ⋏ represents b (numeratorB u v) d := by
  let A := denominatorOf a
  let B := denominatorOf b
  let E := A*B
  let ua := ZT.ofNat B*numeratorOf a
  let ub := ZT.ofNat A*numeratorOf b
  have hE : Γ ⊢[PRAAx] le one E := Common.one_le_mul _ _
    (RationalNormalForm.denominator_positive a) (RationalNormalForm.denominator_positive b)
  have ra : Γ ⊢[PRAAx] represents a ua E := by
    ipra_lc [represents,ua,E,A,B] ZT.toZ_eq (rescale a A B _ (represents_self (Γ := Γ) a))
  have rb : Γ ⊢[PRAAx] represents b ub E :=
    rescale b B A _ (represents_self b)
  have ru : Γ ⊢[PRAAx] represents (multiply (normalize (ZT.ofNat two) one) a) (ZT.ofNat two*ua) E := by
    let x := ZT.ofNat (two : PTm n)
    have rep := represents_multiply (normalize x one) a x ua one E
      (normalize_preserves_value x one (le_refl one)) ra
    ipra_lc [represents,x] ZT.toZ_eq rep
  have rv : Γ ⊢[PRAAx] represents (multiply (normalize (-(ZT.ofNat h)) one) b) ((-(ZT.ofNat h))*ub) E := by
    let x := -(ZT.ofNat h)
    have rep := represents_multiply (normalize x one) b x ub one E
      (normalize_preserves_value x one (le_refl one)) rb
    ipra_lc [represents,x] ZT.toZ_eq rep
  have t₁ : Γ ⊢[PRAAx] ZT.eq (ZT.ofNat two*ua+ub) (ZT.ofNat E*u) :=
    integer_multiple _ _ _ _ (add_same _ _ E _ _ hE ru rb) tu
  have t₂ : Γ ⊢[PRAAx] ZT.eq (ua+(-(ZT.ofNat h))*ub) (ZT.ofNat E*v) :=
    integer_multiple _ _ _ _ (add_same _ _ E _ _ hE ra rv) tv
  have clearA : Γ ⊢[PRAAx] ZT.eq (ZT.ofNat E*numeratorA h u v) (ZT.ofNat d*ua) := by
    ipra_lc [numeratorA] -𝔞(h)*ZT.toZ_eq t₁-ZT.toZ_eq t₂-ZT.toZ Γ ua*natEq disc
  have clearB : Γ ⊢[PRAAx] ZT.eq (ZT.ofNat E*numeratorB u v) (ZT.ofNat d*ub) := by
    ipra_lc [numeratorB] -ZT.toZ_eq t₁+𝔞(two)*ZT.toZ_eq t₂-ZT.toZ Γ ub*natEq disc
  refine .andI ?_ ?_
  · apply positive_integer_cancel E _ _ hE
    ipra_lc [represents] 𝔞(denominatorOf a)*ZT.toZ_eq clearA+𝔞(d)*ZT.toZ_eq ra
  · apply positive_integer_cancel E _ _ hE
    ipra_lc [represents] 𝔞(denominatorOf b)*ZT.toZ_eq clearB+𝔞(d)*ZT.toZ_eq rb

/-- The actual twist-prime residue class gives the quadratic different
scale directly from the two integral trace rows. -/
theorem twist_scales (d a b : PTm n) (u v : ZT n) (class7 : Γ ⊢[PRAAx] rem d (num 8) ≐ num 7)
    (tu : Γ ⊢[PRAAx] represents (trace a b) u one)
    (tv : Γ ⊢[PRAAx] represents (betaTrace (half d) a b) v one) :
    Γ ⊢[PRAAx] represents a (numeratorA (half d) u v) d ⋏ represents b (numeratorB u v) d := by
  have odd := (TwistPrimeResidues.half_at_class d class7).andE₂
  exact coefficient_scales d (half d) a b u v ((half_par d).eqTrans (congrAdd (.eqRefl _) odd)) tu tv

#print axioms coefficient_scales
#print axioms twist_scales

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumQuadraticTraceScale
