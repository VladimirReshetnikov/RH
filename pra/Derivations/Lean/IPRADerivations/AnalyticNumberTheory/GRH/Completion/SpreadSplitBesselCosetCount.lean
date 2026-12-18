import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.PowerPeriodRoom
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselCosetBasis
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSplitBesselIndex

/-! # Count available cosets and retain a whole number of periods

The order formula gives the exact count. Keeping only the first
power of the first modulus in that formula already gives enough
room under a bound on the source period. -/

set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 28000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel

open_ipra
open LeanProofs.IPRA.Analysis.RetainedBlocks (power_room)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open LeanProofs.IPRA.Foundations.BoundedClasses (prefixTest prefix_count)
open SpreadDualVolume (dimension)
open SpreadSingular (field)
open Rows (indexFactor size_pos length_factor)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q p r k f b e t C : PTm n}

theorem coset_size_pos (r k f : PTm n) (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] le one (cosetSize q p r k f) :=
  Common.one_le_mul _ _ (size_pos r k f hq) (size_pos r k f hp)

theorem coset_count_eq (f : PTm n)
    (hq : Γ ⊢[PRAAx] field q (dimension r k)) (hp : Γ ⊢[PRAAx] field p (dimension r k))
    (hk : Γ ⊢[PRAAx] le one k) :
    Γ ⊢[PRAAx] cosetCount q p r k f ≐ indexFactor q r k f * indexFactor p r k f :=
  Common.mul_cancel_eq (Common.pos_of_one_le (coset_size_pos r k f hq.andE₁ hp.andE₁))
    ((coset_count_mul hq.andE₁ hp.andE₁ r k f).eqTrans (length_factor f hq hp hk))

theorem coset_lower (f : PTm n)
    (hq : Γ ⊢[PRAAx] field q (dimension r k)) (hp : Γ ⊢[PRAAx] field p (dimension r k))
    (hk : Γ ⊢[PRAAx] le one k) :
    Γ ⊢[PRAAx] le (pw (pw q k) f) (cosetCount q p r k f) := by
  let u := ModularArithmetic.ColumnFrames.reducedTail q k (two*r+one)
  let v := indexFactor p r k f
  have fac : Γ ⊢[PRAAx] cosetCount q p r k f ≐ pw (pw q k) f * (pw u f * v) :=
    (coset_count_eq f hq hp hk).eqTrans
      ((congrMul (pw_mul_bases _ _ _) (.eqRefl _)).eqTrans (mul_assoc _ _ _))
  have pos := OrderTactics.one_le_of_mul_right (le_congr (.eqRefl _)
    (coset_count_mul hq.andE₁ hp.andE₁ r k f).eqSymm
    (Simultaneous.total_pos (dimension r k) f hq.andE₁ hp.andE₁))
  have rest := OrderTactics.one_le_of_mul_right (le_congr (.eqRefl _) fac pos)
  exact le_congr (Common.mul_one_right _) fac.eqSymm (mul_le_mul_left _ rest)

theorem coset_room (hq : Γ ⊢[PRAAx] field q (dimension r k))
    (hp : Γ ⊢[PRAAx] field p (dimension r k))
    (hb : Γ ⊢[PRAAx] le two b) (win : Γ ⊢[PRAAx] le b q)
    (hf : Γ ⊢[PRAAx] le one f) (hk : Γ ⊢[PRAAx] le (e+num 7) k)
    (ht : Γ ⊢[PRAAx] le t (pw b e)) :
    Γ ⊢[PRAAx] le (((pw b (num 4)+num 3)+one)*(pw t f*num 4)) (cosetCount q p r k f) :=
  le_trans (power_room hb win hf hk ht) (coset_lower f hq hp (by ipra_le! with [hk]))

theorem coset_enough (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (range : Γ ⊢[PRAAx] le (C*num 4) (cosetCount q p r k f))
    (fraction : let A := pw b (num 4)+num 3
      Γ ⊢[PRAAx] le (A*cosetCount q p r k f) (C*num 4*(A+one))) :
    Γ ⊢[PRAAx] enoughSelected (prefixTest (Simultaneous.Samples.relation Rows.keep))
      q p r k f (cosetData q p r k f C) b := by
  let h := cosetSize q p r k f
  let A := pw b (num 4)+num 3
  change Γ ⊢[PRAAx] le (A*cosetCount q p r k f) (C*num 4*(A+one)) at fraction
  have count := prefix_count (coset_uniform hq hp r k f) range
  have left := congrMul (.eqRefl A) (coset_count_mul hq hp r k f)
  exact le_congr left (congrMul count.eqSymm (.eqRefl _)) (by
    change Γ ⊢[PRAAx] le (A*(h*cosetCount q p r k f)) (h*(C*num 4)*(A+one))
    exact le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_left h fraction))

#print axioms coset_count_eq
#print axioms coset_lower
#print axioms coset_room
#print axioms coset_enough

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
