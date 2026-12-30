import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicClearance
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.NaturalAgreement

/-! # The integer factor in the cyclic Gram bound

After removing the common clearing, each column costs only four
per cyclic difference. Keep any other factor in the original cap
available for the next map. -/

set_option autoImplicit false
set_option maxHeartbeats 870000
set_option maxRecDepth 18400

namespace LeanProofs.IPRA.Analysis.RationalCyclicAction

open_ipra


open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_congr)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bound_congr bounded_power)
open GaussianRationalSyntheticBounds (natCode natCode_multiply)
open RationalArgmin (rationalLE)
open RationalArithmetic (multiply)
open RationalDivision (divide positive)
open RationalIntegerNormalization (normalize_unit_denominator)
open RationalPrimeDivisibility (natural_size)
open RationalPrimeValuation (nonzero)
open RationalScalarPowerGaussianEmbedding (power_embedding)
open RationalScalarPowerGaussianEmbedding renaming power → scalarPower
open RationalSupMetric (numeratorOf denominatorOf)
open RationalGaussianEmbedding (embed)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem integer_cap (k f : PTm n) :
    let a := bound (natCode k) f
    Γ ⊢[PRAAx] (zabs (numeratorOf a) ≐ k * pw (two+two) f) ⋏ (denominatorOf a ≐ one) := by
  intro a
  have eq : Γ ⊢[PRAAx] a ≐ natCode (k * pw (two+two) f) := natCode_multiply _ _
  refine .andI (.eqTrans (zabs_congr ?_) (natural_size _))
    ((congrSucc (congrSnd eq)).eqTrans (normalize_unit_denominator (ZT.ofNat _)))
  simp only [numeratorOf,ZT.toZ]
  rw [natEq (congrFst (congrFst eq)),natEq (congrSnd (congrFst eq))]

theorem cleared_power_bound {c g f r : PTm n} (e : PTm n)
    (hc : Γ ⊢[PRAAx] nonzero c) (hg : Γ ⊢[PRAAx] positive g)
    (h : Γ ⊢[PRAAx] rationalLE g (scalarPower (multiply (multiply c c) (bound (natCode one) f)) r)) :
    let q := divide g (scalarPower (multiply c c) r)
    Γ ⊢[PRAAx] bounded (embed (scalarPower q e)) (pw (pw (two+two) f) (e*r)) one := by
  intro q
  have code := integer_cap (Γ := Γ) one f
  have cap := divide_cyclic_power_bound (le_refl one) hc hg h
  have num := code.andE₁.eqTrans (one_mul _)
  have base : Γ ⊢[PRAAx] bounded (embed q) (pw (pw (two+two) f) r) one :=
    bound_congr (.eqRefl _) (congrAp2 powF (.eqRefl r) num)
      ((congrAp2 powF (.eqRefl r) code.andE₂).eqTrans (pw_base_one r)) cap
  have asc := bounded_power _ _ _ e (le_refl one) base
  exact bound_congr (power_embedding q e).eqSymm
    ((pw_pow _ r e).eqTrans (congrAp2 powF (mul_comm r e) (.eqRefl _))) (pw_base_one e) asc

#print axioms integer_cap
#print axioms cleared_power_bound

end LeanProofs.IPRA.Analysis.RationalCyclicAction
