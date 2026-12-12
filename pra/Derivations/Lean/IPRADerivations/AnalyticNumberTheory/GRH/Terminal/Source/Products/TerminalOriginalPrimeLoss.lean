import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.QuadraticCharacter
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.Valuation
import IPRADerivations.Core.OrderTactics
import IPRADerivations.Core.RewriteTactics

/-! Exact cleared coefficients of the two source local loss terms.
The finite logarithm numerator and denominator are explicit inputs. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalOriginalPrimeLoss

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (isP)
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Signum (sg sg_zero)
open LeanProofs.IPRA.Common (pos_of_one_le)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def smallNonsplit (d p N : PTm n) :=
  isP p*sg (monus N p)*monus one (inst2 quadP p d)

def liftMultiplier (m p : PTm n) :=
  let special := sg (eqb (rem (pred p) m) zero+eqb (rem (succ p) m) zero)
  special*m+monus one special

def denominator (N F : PTm n) := two*fact N*(F*F)

def ordinary (p N m f a L : PTm n) :=
  num 4*quo (fact N) p*f*a*(L*L)*liftMultiplier m p

def level (N m f b F : PTm n) := denominator N F*(two*m*f*b)

/-- The original loss selects the small nonsplit case first and the
exceptional level prime second. -/
def numerator (d p N P m f a b L F : PTm n) :=
  let small := smallNonsplit d p N
  small*ordinary p N m f a L+monus one small*eqb p P*level N m f b F

/-- On the ordinary support, after clearing the remaining prime
denominator, this is the original doubled local loss. -/
theorem ordinary_at (d p N P m f a b L F : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (hN : Γ ⊢[PRAAx] le p N)
    (chosen : Γ ⊢[PRAAx] smallNonsplit d p N ≐ one) :
    Γ ⊢[PRAAx] p*numerator d p N P m f a b L F ≐
      num 4*fact N*f*a*(L*L)*liftMultiplier m p := by
  have ppos := pos_of_one_le hp
  have dvdP := Primes.dvd_fact (le_congr ppos (.eqRefl _) hN)
  have exactQ : Γ ⊢[PRAAx] p*quo (fact N) p ≐ fact N :=
    (congrMul ppos (congrAp2 quoF (.eqRefl _) ppos)).eqTrans (eq_of_dvd dvdP).eqSymm
  dsimp only [numerator,ordinary]
  ipra_rw [chosen,monus_self]
  ipra_lc 𝔞 (num 4*f*a*(L*L)*liftMultiplier m p) * natEq exactQ

/-- Only the explicitly designated prime carries the level loss. -/
theorem level_at (d N P m f a b L F : PTm n)
    (other : Γ ⊢[PRAAx] smallNonsplit d P N ≐ zero) :
    Γ ⊢[PRAAx] numerator d P N P m f a b L F ≐ level N m f b F := by
  dsimp only [numerator]
  ipra_rw [other,monus_zero,eqb_of_eq (.eqRefl P)]
  ipra_ring

theorem zero_outside (d p N P m f a b L F : PTm n)
    (other : Γ ⊢[PRAAx] smallNonsplit d p N ≐ zero) (hne : Γ ⊢[PRAAx] neg (p ≐ P)) :
    Γ ⊢[PRAAx] numerator d p N P m f a b L F ≐ zero := by
  dsimp only [numerator]
  ipra_rw [other,eqb_of_ne hne]
  ipra_ring

/-- Past the far cutoff, the small-prime mask vanishes exactly. -/
theorem small_zero_at_cutoff (d p N : PTm n) (h : Γ ⊢[PRAAx] le N p) :
    Γ ⊢[PRAAx] smallNonsplit d p N ≐ zero := by
  have z : Γ ⊢[PRAAx] monus N p ≐ zero := h
  have outside := (congrMonus (.eqRefl one) (congrMonus (.eqRefl one) z)).eqTrans sg_zero
  unfold smallNonsplit
  ipra_rw [outside]
  ipra_ring

/-- A larger prime distinct from the selected level has zero local loss. -/
theorem beyond_cutoff (d p N P m f a b L F : PTm n)
    (large : Γ ⊢[PRAAx] le N p) (hne : Γ ⊢[PRAAx] neg (p ≐ P)) :
    Γ ⊢[PRAAx] numerator d p N P m f a b L F ≐ zero :=
  zero_outside d p N P m f a b L F (small_zero_at_cutoff d p N large) hne

#print axioms ordinary_at
#print axioms level_at
#print axioms zero_outside

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalOriginalPrimeLoss
