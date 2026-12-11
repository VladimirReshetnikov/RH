import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaExcludedMass
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistChoiceSelection
import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.SpecializeTactic

/-! Bound the reciprocal mass in a fixed excluded set by using the
actual marked-count estimate on each dyadic scale. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaExcludedMassDyadic

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianEuclideanDistanceName (fraction fraction_order fraction_represents subst_fraction)
open GaussianRationalSyntheticBounds (add_monotone)
open RationalAlgebra (add_associative add_congr)
open RationalArgmin (rationalLE rationalLE_congr reflexive transitive)
open RationalArithmetic (add subst_add)
open RationalFiniteSum (sum subst_sum)
open RationalNonnegativePowers (fraction_congr)
open RationalReciprocalPowerTail (add_zero_right)
open TwistChoiceSelection (markedBody markedCount)
open TwistThetaExcludedMass (annulus annulus_le reciprocalBody subst_annulus)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def cutoff (B e j : PTm n) : PTm n := B*pw two (e*j)

def start (B e j : PTm n) : PTm n := succ (cutoff B e j)

ipra_subst cutoff
ipra_subst start

private theorem cutoff_next (B e j : PTm n) :
    Γ ⊢[PRAAx] cutoff B e (succ j) ≐ cutoff B e j*pw two e := by
  unfold cutoff
  exact (congrMul (.eqRefl B) (congrAp2 powF (by ipra_ring : Γ ⊢[PRAAx] e*succ j ≐ e*j+e)
    (.eqRefl two))).eqTrans ((congrMul (.eqRefl B) (pw_add two (e*j) e)).eqTrans (by ipra_ring))

private theorem start_le_next (B e j : PTm n) :
    Γ ⊢[PRAAx] le (start B e j) (start B e (succ j)) := by
  apply Order.succ_le_succ
  let D := cutoff B e j
  exact le_congr (Common.mul_one_right D) (cutoff_next B e j).eqSymm
    (mul_le_mul_left D (pw_one_le Common.one_le_two e))

def shellMass (excluded : PTm 2) (B e j x : PTm n) : PTm n :=
  annulus excluded (start B e j) (monus (start B e (succ j)) (start B e j)) x

ipra_subst shellMass

/-- The literal detector count at the upper cutoff pays the corresponding
annulus of the fixed excluded set, with the detector data for that scale. -/
theorem shell_le_of_count (excluded detector : PTm 2) (B e j C x y : PTm n)
    (paid : Γ ⊢[PRAAx] le (pw two (succ j)*markedCount detector (cutoff B e (succ j)) y)
      (C*cutoff B e (succ j)))
    (dominated :
      let L := start B e j
      let M := monus (start B e (succ j)) L
      Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift M) ⟶
        le (inst2 excluded (Syn.shift L+var 0) (Syn.shift x))
          (inst2 (markedBody detector) (Syn.shift L+var 0) (Syn.shift y)))) :
    Γ ⊢[PRAAx] rationalLE (shellMass excluded B e j x) (fraction (C*pw two e) (pw two (succ j))) := by
  let D := cutoff B e j
  let L := start B e j
  let U := start B e (succ j)
  let M := monus U L
  let W := pw two (succ j)
  let P := markedCount detector (cutoff B e (succ j)) y
  have hL : Γ ⊢[PRAAx] le one L := Common.one_le_succ D
  have endAt : Γ ⊢[PRAAx] L+M ≐ U := (eq_add_of_le (start_le_next B e j)).eqSymm
  have observed := annulus_le excluded (markedBody detector) L M x y hL dominated
  have marked := rationalLE_congr (.eqRefl _) (fraction_congr
    (congrAp2 (sumF (markedBody detector)) endAt (.eqRefl y)) (.eqRefl L)) observed
  have factor : Γ ⊢[PRAAx] C*cutoff B e (succ j) ≐ (C*pw two e)*D :=
    (congrMul (.eqRefl C) (cutoff_next B e j)).eqTrans (by ipra_ring)
  have clear : Γ ⊢[PRAAx] le (W*P) ((C*pw two e)*L) :=
    le_trans (le_congr (.eqRefl _) factor paid) (mul_le_mul_left _ (le_succ_self D))
  exact transitive marked (fraction_order P L (C*pw two e) W hL (pw_one_le Common.one_le_two _) clear)

/-- The exact reciprocal prefix through the inclusive cutoff. -/
def mass (excluded : PTm 2) (B e j x : PTm n) : PTm n :=
  sum (reciprocalBody excluded) (start B e j) x

ipra_subst mass

private theorem mass_next (excluded : PTm 2) (B e j x : PTm n) :
    Γ ⊢[PRAAx] mass excluded B e (succ j) x ≐ add (mass excluded B e j x) (shellMass excluded B e j x) := by
  let L := start B e j
  let U := start B e (succ j)
  let M := monus U L
  have boundary : Γ ⊢[PRAAx] U ≐ L+M := eq_add_of_le (start_le_next B e j)
  exact (RationalSumSegments.sum_congr (reciprocalBody excluded) boundary (.eqRefl x)).eqTrans
    (RationalSumSegments.split (reciprocalBody excluded) L M x)

private theorem add_halves (C J : PTm n) (hJ : Γ ⊢[PRAAx] le one J) :
    Γ ⊢[PRAAx] add (fraction C (J*two)) (fraction C (J*two)) ≐ fraction C J := by
  let V := J*two
  have hV := RationalAlgebra.positive_product hJ Common.one_le_two
  have rep := RationalRepresentations.represents_add _ _ _ _ _ _
    (fraction_represents C V hV) (fraction_represents C V hV)
  apply RationalFiniteSum.canonical_equal _ _ _ _ _ _
    (RationalArithmetic.add_guard _ _) (RationalNormalForm.normalize_well_formed _ _ hJ)
    rep (fraction_represents C J hJ) (RationalAlgebra.positive_product hV hV) hJ
  apply ZT.derive
  ipra_lc [V, RationalArithmetic.addNumerator, RationalArithmetic.productDenominator]

private def reserveBound (excluded : PTm 2) (B e C j x : PTm n) : Fm PTm n :=
  rationalLE (add (mass excluded B e j x) (fraction C (pw two j)))
    (add (mass excluded B e zero x) (fraction C one))

ipra_subst reserveBound

private theorem reserve_step (excluded : PTm 2) (B e C j x : PTm n)
    (paid : Γ ⊢[PRAAx] rationalLE (shellMass excluded B e j x) (fraction C (pw two (succ j))))
    (ih : Γ ⊢[PRAAx] reserveBound excluded B e C j x) :
    Γ ⊢[PRAAx] reserveBound excluded B e C (succ j) x := by
  let J := pw two j
  let V := pw two (succ j)
  let f := fraction C V
  let M := mass excluded B e j x
  have combine := (add_congr (Γ := Γ) (fraction_congr (.eqRefl C) (pw_succ two j))
    (fraction_congr (.eqRefl C) (pw_succ two j))).eqTrans
    (add_halves C J (pw_one_le Common.one_le_two j))
  have update := add_monotone (mass excluded B e (succ j) x) (add M f) f f
    (rationalLE_congr (mass_next excluded B e j x).eqSymm (.eqRefl _)
      (add_monotone M M _ f (reflexive M) paid)) (reflexive f)
  exact transitive update (rationalLE_congr
    ((add_associative M f f).eqTrans (add_congr (.eqRefl M) combine)).eqSymm (.eqRefl _) ih)

/-- The annulus bounds used to pay the fixed excluded prefix. -/
def paidShells (excluded : PTm 2) (B e C H x : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift H) ⟶ rationalLE
    (shellMass excluded (Syn.shift B) (Syn.shift e) (var 0) (Syn.shift x))
    (fraction (Syn.shift C) (pw two (succ (var 0)))))

ipra_subst paidShells [Syn.subst_shift, Syn.shift_subst]

/-- The excluded reciprocal mass above the fixed first cutoff costs
at most C over any finite number of paid annuli. -/
theorem prefix_le (excluded : PTm 2) (B e C H x : PTm n)
    (paid : Γ ⊢[PRAAx] paidShells excluded B e C H x) :
    Γ ⊢[PRAAx] rationalLE (mass excluded B e H x) (add (mass excluded B e zero x) (fraction C one)) := by
  have withReserve : Γ ⊢[PRAAx] reserveBound excluded B e C H x := by
    ipra_induct_upto H (by simp [reserveBound, RationalArgmin.rationalLE, le_QF]) using [subst_reserveBound]
    · unfold reserveBound
      exact rationalLE_congr (add_congr (.eqRefl _) (fraction_congr (.eqRefl C) (pw_zero two))).eqSymm
        (.eqRefl _) (reflexive _)
    · ipra_step [ih, hj] with [paid] using [subst_paidShells]
      ipra_specialize paid at (var 0) as shell with [hj] using [paidShells, subst_shellMass]
      exact reserve_step excluded (Syn.shift B) (Syn.shift e) (Syn.shift C) (var 0) (Syn.shift x) shell ih
  let m := mass excluded B e H x
  let J := pw two H
  have positive := fraction_order (Γ := Γ) zero one C J (le_refl one) (pw_one_le Common.one_le_two H)
    (le_congr (mul_zero J).eqSymm (.eqRefl _) (zero_le _))
  have lower := add_monotone m m (fraction zero one) (fraction C J) (reflexive m) positive
  have zeroAdd := add_zero_right (Γ := Γ) m (RationalFiniteSum.sum_well_formed _ _ _)
  exact transitive (rationalLE_congr zeroAdd (.eqRefl _) lower) withReserve

#print axioms shell_le_of_count
#print axioms prefix_le

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaExcludedMassDyadic
