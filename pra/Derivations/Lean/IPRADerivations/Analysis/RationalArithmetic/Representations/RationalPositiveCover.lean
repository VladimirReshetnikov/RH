import IPRADerivations.Analysis.RationalArithmetic.Representations.RationalAbsoluteProduct
import IPRADerivations.Core.RewriteTactics
import IPRADerivations.Core.InductTactics

/-! # A positive fraction covering a rational value

Take the absolute value, replacing zero by one. Both natural parts
of the returned fraction are positive for every input code. -/

set_option autoImplicit false
set_option maxHeartbeats 560000

namespace LeanProofs.IPRA.Analysis.RationalPositiveCover

open_ipra
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open GaussianRationalL1 (scalarAbs)
open GaussianRationalMetric (comparison_of_cleared)
open RationalAbsoluteProduct (le_abs)
open RationalArgmin (denominator_positive rationalLE reflexive transitive)
open RationalArithmetic (select select_one select_zero)
open RationalIntegerNormalization (normalize normalize_preserves_value)
open RationalSupMetric (numeratorOf denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q : PTm n}

def top (q : PTm n) :=
  select (Signum.sg (zabs (numeratorOf q))) one (zabs (numeratorOf q))

def bottom (q : PTm n) :=
  select (Signum.sg (zabs (numeratorOf q))) one (denominatorOf q)

def fraction (q : PTm n) := normalize (ZT.ofNat (top q)) (bottom q)

ipra_subst top [numeratorOf]
ipra_subst bottom [numeratorOf]
ipra_subst fraction

theorem positive_parts (h : Γ ⊢[PRAAx] le one (zabs (numeratorOf q))) :
    Γ ⊢[PRAAx] top q ≐ zabs (numeratorOf q) ⋏ bottom q ≐ denominatorOf q :=
  .andI (select_one _ _ _ (Common.sg_of_one_le h)) (select_one _ _ _ (Common.sg_of_one_le h))

theorem zero_parts (h : Γ ⊢[PRAAx] zabs (numeratorOf q) ≐ zero) :
    Γ ⊢[PRAAx] top q ≐ one ⋏ bottom q ≐ one := by
  have e := (Common.congrSg h).eqTrans Signum.sg_zero
  exact .andI (select_zero _ _ _ e) (select_zero _ _ _ e)

theorem positive (q : PTm n) :
    Γ ⊢[PRAAx] le one (top q) ⋏ le one (bottom q) := by
  ipra_cases lt_or_le zero (zabs (numeratorOf q)) as [pos,absent]
  · have e := positive_parts pos
    exact .andI (le_congr (.eqRefl _) e.andE₁.eqSymm pos)
      (le_congr (.eqRefl _) e.andE₂.eqSymm (denominator_positive q))
  · have e := zero_parts (le_antisymm absent (zero_le _))
    exact .andI (le_congr (.eqRefl _) e.andE₁.eqSymm (le_refl _))
      (le_congr (.eqRefl _) e.andE₂.eqSymm (le_refl _))

theorem covers (q : PTm n) : Γ ⊢[PRAAx] rationalLE q (fraction q) := by
  refine transitive (le_abs q) ?_
  have h := denominator_positive (Γ := Γ) q
  have u := (positive (Γ := Γ) q).andE₂
  refine comparison_of_cleared _ _ (zabs (numeratorOf q)) (top q) _ _ h u
    (normalize_preserves_value _ _ h) (normalize_preserves_value _ _ u) ?_
  ipra_cases lt_or_le zero (zabs (numeratorOf q)) as [pos,absent]
  · have e := positive_parts pos
    ipra_rw [e.andE₁,e.andE₂]
    exact le_congr (.eqRefl _) (mul_comm _ _) (le_refl _)
  · have e := le_antisymm absent (zero_le _)
    ipra_rw [e,mul_zero _]
    exact zero_le _

#print axioms positive
#print axioms covers

end LeanProofs.IPRA.Analysis.RationalPositiveCover
