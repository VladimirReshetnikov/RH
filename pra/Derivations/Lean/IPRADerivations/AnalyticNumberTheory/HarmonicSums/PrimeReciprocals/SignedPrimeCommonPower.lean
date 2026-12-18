import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.ClearedSlotReadings
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeLevelProducts
import IPRADerivations.Foundations.PositiveCommonMultiple

/-! # A single clearing exponent for both families of norms

Take the product of the positive relative degrees of both families
below the cutoff. Only the degree at the prime under consideration
has to be positive. Every individual reading is then computed by a
signed division with zero remainder.
-/

set_option autoImplicit false
set_option maxHeartbeats 580000
set_option maxRecDepth 15000

namespace LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight.NormList

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.PositiveCommonMultiple (paired subst_paired paired_positive
  divides_left divides_right)
open RationalArithmetic (multiply)
open RationalDeterminantPrimeIntegral (integral)
open RationalPrimeValuation (nonzero)
open RationalProductValues (cleared_at_multiple slotReadings)
open RationalScalarDeterminantGaussianEmbedding renaming product → scalarProduct
open RationalScalarPowerGaussianEmbedding (power)

variable {Γ : List (Fm PTm 1)} {Δ : List (Fm PTm 2)} {N P n : PTm 1} {G h t : PTm 2}
  (f g : NormList)

def commonPower (N : PTm 1) := paired f.degree g.degree N (var 0)

theorem commonPower_positive (N : PTm 1) : Γ ⊢[PRAAx] le one (commonPower f g N) :=
  paired_positive _ _ _ _

theorem degree_left (hi : Δ ⊢[PRAAx] lt (var 0) (Syn.shift N))
    (hd : Δ ⊢[PRAAx] le one f.degree) :
    Δ ⊢[PRAAx] dvd f.degree (Syn.shift (commonPower f g N)) := by
  have r := divides_left (f := f.degree) (x := var 1) g.degree hi (by rw [inst2_vars]; exact hd)
  simpa only [commonPower,Syn.shift,subst_paired,Syn.subst_var,show (0 : Fin 1).succ = 1 from rfl,inst2_vars] using r

theorem degree_right (hi : Δ ⊢[PRAAx] lt (var 0) (Syn.shift N))
    (hd : Δ ⊢[PRAAx] le one g.degree) :
    Δ ⊢[PRAAx] dvd g.degree (Syn.shift (commonPower f g N)) := by
  have r := divides_right (g := g.degree) (x := var 1) f.degree hi (by rw [inst2_vars]; exact hd)
  simpa only [commonPower,Syn.shift,subst_paired,Syn.subst_var,show (0 : Fin 1).succ = 1 from rfl,inst2_vars] using r

def readings (P : PTm 1) := slotReadings f.factors f.degree (Syn.shift P) f.key

def productValue (n : PTm 1) (G h t : PTm 2) :=
  multiply (power G (f.degree*h)) (power (scalarProduct f.factors (Syn.shift n) f.key) t)

def productTest (n : PTm 1) (G h t : PTm 2) :=
  let R := f.productValue n G h t
  le one f.degree ⋏ le one t ⋏ nonzero R ⋏ integral (var 0) R

theorem compare_of_multiple (div : Δ ⊢[PRAAx] dvd f.degree (Syn.shift P))
    (test : Δ ⊢[PRAAx] f.productTest n G h t) :
    Δ ⊢[PRAAx] f.compare (f.readings P) P n G h t := by
  dsimp only [productTest] at test
  ipra_rcases test as ⟨hd,ht,hn,hi⟩
  exact .andI hd (.andI ht (.andI hn (.andI hi (cleared_at_multiple _ _ _ hd div))))

theorem compare_left (hi : Δ ⊢[PRAAx] lt (var 0) (Syn.shift N))
    (test : Δ ⊢[PRAAx] f.productTest n G h t) :
    let P := commonPower f g N
    Δ ⊢[PRAAx] f.compare (f.readings P) P n G h t :=
  f.compare_of_multiple (degree_left f g hi test.andE₁) test

theorem compare_right (hi : Δ ⊢[PRAAx] lt (var 0) (Syn.shift N))
    (test : Δ ⊢[PRAAx] g.productTest n G h t) :
    let P := commonPower f g N
    Δ ⊢[PRAAx] g.compare (g.readings P) P n G h t :=
  g.compare_of_multiple (degree_right f g hi test.andE₁) test

#print axioms commonPower_positive
#print axioms compare_left
#print axioms compare_right

end LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight.NormList
