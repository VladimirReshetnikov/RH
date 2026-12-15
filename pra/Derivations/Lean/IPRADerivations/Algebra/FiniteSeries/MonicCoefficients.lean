import IPRADerivations.Algebra.FiniteSeries.CoefficientPowers
import IPRADerivations.Algebra.FiniteSeries.CoordinateCoefficients
import IPRADerivations.Algebra.FiniteAlgebra.Monic.PowerBasis
import IPRADerivations.Algebra.PolynomialWords.MonicRemainder

/-! # Monic power bases for finite coefficient algebras

The unit and the product of two basis vectors determine every power
of the generator up to the defining degree. The computation does not
use the matrix or the algorithm that selected the unit. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.AnalyticNumberTheory.WeightedMangoldt (pw_lt_exp)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (basis subst_basis constant_word)
open HeckeColengthMonicTensor (monicPowerWord)
open HeckeColengthSelectedDeterminant (residueWordVector)
open TerminalRowMultiplicity (subst_digitRows)
open BinomialReduction (relation_lt binomial_remainder)
open MonicProjection (monic_remainder)
open Coefficients

class MonicCoefficients [Coefficients] where
  unit_basis {n : ℕ} {Γ : List (Fm PTm n)} (q D R S : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw q D)) :
    Γ ⊢[PRAAx] coeffUnit q D R S ≐ basis q D zero
  basis_product {n : ℕ} {Γ : List (Fm PTm n)} (q D R S i j : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D)
    (hR : Γ ⊢[PRAAx] lt R (pw q D)) (hi : Γ ⊢[PRAAx] lt i D) (hj : Γ ⊢[PRAAx] lt j D) :
    Γ ⊢[PRAAx] coeffMul q D R S (basis q D i) (basis q D j) ≐
      residueWordVector q D (monicPowerWord q D R i j)

namespace MonicCoefficients

variable [Coefficients] [MonicCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

private theorem step (q D R S i : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le two D)
    (hR : Γ ⊢[PRAAx] lt R (pw q D)) (hi : Γ ⊢[PRAAx] lt i D) :
    Γ ⊢[PRAAx] coeffMul q D R S (basis q D i) (basis q D one) ≐
      residueWordVector q D (remAt q D D R (pw q (succ i)) D) := by
  refine (basis_product q D R S i one hq (le_trans Common.one_le_two hD) hR hi hD).eqTrans ?_
  have add : Γ ⊢[PRAAx] i+one ≐ succ i := by ipra_ring
  have changeExp := congrAp2 powF add (.eqRefl q)
  have e := remAt_congr (.eqRefl q) (.eqRefl D) (.eqRefl D) (.eqRefl R) changeExp (.eqRefl D)
  unfold monicPowerWord
  ipra_rw [e] using [residueWordVector,subst_digitRows]

/-- Below the defining degree, successive powers are the actual basis vectors. -/
theorem generator_power (q D R S i : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le two D)
    (hR : Γ ⊢[PRAAx] lt R (pw q D)) (hi : Γ ⊢[PRAAx] lt i D) :
    Γ ⊢[PRAAx] coeffPower q D R S (basis q D one) i ≐ basis q D i := by
  ipra_induct_upto i using [subst_coeffPower,subst_basis]
  · exact (coeff_power_zero _ _ _ _ _).eqTrans
      (unit_basis q D R S hq (le_trans Common.one_le_two hD) hR)
  · ipra_step [ih,hlt] with [hq,hD,hR,hi] using [subst_coeffPower,subst_basis]
    ipra_scope j sh Δ shifting [q,D,R,S]
    have live := lt_of_le_of_lt hlt hi
    ipra_rw [coeff_power_succ,ih] using [subst_coeffMul]
    refine (step q' D' R' S' j hq hD hR (lt_of_lt_of_le hlt (le_of_lt hi))).eqTrans ?_
    have low := rem_of_low q' D' D' R' _ hq hR (pw_lt_exp hq live)
    ipra_rw [low] using [residueWordVector,subst_digitRows]

/-- At the defining degree, the last multiplication reads the reduced
word for X^D. This works before specializing the monic relation. -/
theorem generator_reduction (q D R S : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le two D)
    (hR : Γ ⊢[PRAAx] lt R (pw q D)) :
    Γ ⊢[PRAAx] coeffPower q D R S (basis q D one) D ≐
      residueWordVector q D (remAt q D D R (pw q D) D) := by
  have e := Common.pos_of_one_le (le_trans Common.one_le_two hD)
  have live : Γ ⊢[PRAAx] lt (pred D) D := le_congr e (.eqRefl _) (le_refl D)
  have atD := generator_power q D R S (pred D) hq hD hR live
  have base := step q D R S (pred D) hq hD hR live
  refine (coeff_power_congr _ _ _ _ (.eqRefl _) e).eqTrans
    ((coeff_power_succ _ _ _ _ _ _).eqTrans ?_)
  ipra_rw [atD,base] using [subst_coeffMul]
  have red := remAt_congr (.eqRefl q) (.eqRefl D) (.eqRefl D) (.eqRefl R)
    (congrAp2 powF e.eqSymm (.eqRefl q)) (.eqRefl D)
  ipra_rw [red] using [residueWordVector,subst_digitRows]

theorem generator_relation (q D R S : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le two D)
    (hR : Γ ⊢[PRAAx] lt R (pw q D)) :
    Γ ⊢[PRAAx] coeffPower q D R S (basis q D one) D ≐ residueWordVector q D (pneg q (D+D) R) := by
  refine (generator_reduction q D R S hq hD hR).eqTrans ?_
  ipra_rw [monic_remainder q D D R hq (le_trans Common.one_le_two hD) hR]
    using [residueWordVector,subst_digitRows]

variable [CoordinateCoefficients]

/-- The last multiplication reduces X^D to the constant c. -/
theorem binomial_root (q D S c : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le two D) (hc : Γ ⊢[PRAAx] lt c q) :
    let R := rootOf q c
    Γ ⊢[PRAAx] coeffPower q D R S (basis q D one) D ≐
      coeffScale q D c (coeffUnit q D R S) := by
  intro R
  have d := le_trans Common.one_le_two hD
  have rel := relation_lt q D c (le_trans Common.one_le_two hq) d
  refine (generator_reduction q D R S hq hD rel).eqTrans ?_
  ipra_rw [binomial_remainder q D D c hq d d hc,unit_basis q D R S hq d rel]
    using [residueWordVector,subst_digitRows,subst_coeffScale]
  rw [CoordinateCoefficients.coordinate_scale]
  exact constant_word q D c hq hc

theorem parameter (p d D S : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hd : Γ ⊢[PRAAx] le one d) (hD : Γ ⊢[PRAAx] le two D) :
    let q := pw p (d+d)
    let R := rootOf q p
    let U := coeffUnit q D R S
    Γ ⊢[PRAAx] le one D ⋏ lt R (pw q D) ⋏
      coeffPower q D R S (basis q D one) D ≐ coeffScale q D p U ⋏ coeffMul q D R S U U ≐ U := by
  intro q R U
  have h : Γ ⊢[PRAAx] lt one (d+d) := le_congr (by ipra_ring) (.eqRefl _) (Common.add_le_add hd hd)
  have live : Γ ⊢[PRAAx] lt p q := lt_congr (pw_one p) (.eqRefl _) (pw_lt_exp hp h)
  have hq := le_trans hp (le_of_lt live)
  have pos := le_trans Common.one_le_two hD
  have rel := relation_lt q D p (le_trans Common.one_le_two hq) pos
  exact .andI pos (.andI rel (.andI (binomial_root q D S p hq hD live)
    (unit_square q D R S hq pos rel)))

#print axioms parameter
#print axioms generator_relation
#print axioms generator_reduction
#print axioms generator_power
#print axioms binomial_root

end MonicCoefficients
end LeanProofs.IPRA.Algebra.FiniteSeries
