import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderNegativeEntry
import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.RationalNonnegativePowers

/-! The harmonic slope is a common factor of the numerical log power
in either entry fold. Read the actual negative integer column after
factoring out precisely that power. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderEntrySlope

open_ipra
open LeanProofs.IPRA.Analysis
open SignedGammaWindowSelection (Grid)
open SignedGammaWindowSelection.Grid (scalarAt)
open PrimeRemainderGeometricHinge (primeHinge negativeBody positiveBody geometric_column_summand)
open PrimeRemainderNegativeEntry (negativeWeight negative_entry_column)
open PrimeRemainderEntryCoefficient (normalizedWeight)
open StandardGaussianFiniteFolds (naturalPoint)
open GaussianEuclideanDistanceName (fraction fraction_represents subst_fraction)
open GaussianRationalHorner (qmul canonical_unique ofGaussian_canonical ofGaussian_represents represents_congr
  positive_product)
open RationalGaussianEmbedding (embed embed_congr native embed_canonical embed_from_representation
  embed_multiply embed_one)
open GaussianRationalReciprocal (power power_zero power_succ)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianReciprocalHorner (qmul_associative)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem natural_point_fraction (a : PTm n) :
    Γ ⊢[PRAAx] naturalPoint a ≐ embed (fraction a one) :=
  canonical_unique _ _ (native (ZT.ofNat a)) one (ofGaussian_canonical _ _ (le_refl one))
    (embed_canonical _) (le_refl one) (ofGaussian_represents _ _ (le_refl one))
    (embed_from_representation _ _ _ (fraction_represents _ _ (le_refl one)))

private def fractionPowerLaw (a F k : PTm n) : Fm PTm n :=
  power (embed (fraction a F)) k ≐ embed (RationalNonnegativePowers.power a F k)

ipra_subst fractionPowerLaw [RationalNonnegativePowers.subst_power,subst_fraction,
  RationalGaussianEmbedding.subst_embed,GaussianRationalReciprocal.subst_power]

private theorem fraction_power (a F k : PTm n) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] fractionPowerLaw a F k := by
  have all : Γ ⊢[PRAAx] .all (fractionPowerLaw (Syn.shift a) (Syn.shift F) (var 0)) := by
    ipra_qfind [subst_fractionPowerLaw]
    · refine (power_zero _).eqTrans ?_
      exact (embed_one (Γ := Γ)).eqSymm.eqTrans
        (embed_congr (RationalNonnegativePowers.power_zero a F).eqSymm)
    · let a' := Syn.shift a
      let F' := Syn.shift F
      let j : PTm (n+1) := var 0
      exact (power_succ _ j).eqTrans ((qmul_congr Prf.hyp0 (.eqRefl _)).eqTrans
        ((embed_multiply _ _).eqSymm.eqTrans
          (embed_congr (RationalNonnegativePowers.power_succ a' F' j (Order.shift_one_le hF).wk).eqSymm)))
  simpa only [subst_fractionPowerLaw,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] using all.allE k

/-- All dependence on the integer entry index is captured by its natural
power. The harmonic slope power is common across the entire fold. -/
theorem entry_log_power_factor (j c F k : PTm n) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] power (embed (fraction (j*c) F)) k ≐
      qmul (naturalPoint (pw j k)) (power (embed (fraction c F)) k) := by
  let D := pw F k
  let p := pw j k
  let q := pw c k
  have hD : Γ ⊢[PRAAx] le one D := pw_one_le hF _
  have eq : Γ ⊢[PRAAx] embed (fraction (pw (j*c) k) D) ≐ embed (fraction (p*q) (one*D)) :=
    embed_congr (RationalNonnegativePowers.fraction_congr (pw_mul_bases j c k) (one_mul D).eqSymm)
  have product : Γ ⊢[PRAAx] embed (fraction (p*q) (one*D)) ≐
      qmul (embed (fraction p one)) (embed (fraction q D)) :=
    (embed_congr (RationalNonnegativePowers.fraction_multiply p one q D (le_refl one) hD).eqSymm).eqTrans
      (embed_multiply _ _)
  exact (fraction_power (j*c) F k hF).eqTrans (eq.eqTrans (product.eqTrans
    (qmul_congr (natural_point_fraction p).eqSymm (fraction_power c F k hF).eqSymm)))

/-- A normalized negative geometric row equals the original negative
integer column times the common harmonic log-slope power. -/
theorem negative_entry_with_slope (grid : Grid) (horizon p : PTm 1) (j x c F : PTm n)
    (hS : Γ ⊢[PRAAx] le one (scalarAt grid.denominator x))
    (hj : Γ ⊢[PRAAx] le j (scalarAt horizon x)) (hF : Γ ⊢[PRAAx] le one F) :
    let h := primeHinge grid horizon p
    let S := scalarAt grid.denominator x
    let e := pw (scalarAt grid.scale x) (num 3)
    let A := succ S*pw (succ S) e
    let H := scalarAt horizon x
    let k := scalarAt grid.order x
    Γ ⊢[PRAAx] qmul (negativeWeight j S e (scalarAt p x)) (power (embed (fraction (j*c) F)) k) ≐
      qmul (power (embed (fraction c F)) k) (embed (fraction (inst2 (negativeBody h) j x) (num 9*pw A H))) := by
  intro h S e A H k
  let w := negativeWeight j S e (scalarAt p x)
  let pJ := naturalPoint (pw j k)
  let s := power (embed (fraction c F)) k
  have seq := entry_log_power_factor j c F k hF
  have col := negative_entry_column grid horizon p j x hS hj
  exact (qmul_congr (.eqRefl w) seq).eqTrans
    ((qmul_associative w pJ s).eqSymm.eqTrans
      ((qmul_congr ((qmul_commutative w pJ).eqTrans col) (.eqRefl s)).eqTrans (qmul_commutative _ _)))

/-- The matching normalization for the positive integer column uses the
same denominator as the negative one. -/
theorem positive_entry_column (grid : Grid) (horizon p : PTm 1) (j x : PTm n)
    (hS : Γ ⊢[PRAAx] le one (scalarAt grid.denominator x))
    (hj : Γ ⊢[PRAAx] le j (scalarAt horizon x)) :
    let h := primeHinge grid horizon p
    let S := scalarAt grid.denominator x
    let e := pw (scalarAt grid.scale x) (num 3)
    let U := pw (succ S) e
    let A := succ S*U
    let H := scalarAt horizon x
    let k := scalarAt grid.order x
    Γ ⊢[PRAAx]
      qmul (naturalPoint (pw j k)) (normalizedWeight j S) ≐
      embed (fraction (inst2 (positiveBody h) j x) (num 9*pw A H)) := by
  intro h S e U A H k
  let t := pw j k
  let u := pw S j
  let B := pw (succ S) j
  let Z := num 9*pw A H
  let C := num 9*pw U j*pw A (monus H j)
  let Y := inst2 (positiveBody h) j x
  have hs := le_trans hS (le_succ_self S)
  have hB := pw_one_le hs j
  have hA := positive_product _ _ hs (pw_one_le hs e)
  have hZ := positive_product (num 9) (pw A H) (Common.one_le_succ (num 8)) (pw_one_le hA H)
  have split := (eq_add_of_le hj).eqSymm
  have den : Γ ⊢[PRAAx] B*C ≐ Z :=
    (by dsimp only [B,C]; ipra_ring : Γ ⊢[PRAAx] B*C ≐ num 9*((pw (succ S) j*pw U j)*pw A (monus H j))).eqTrans
      (congrMul (.eqRefl _) ((congrMul (pw_mul_bases (succ S) U j).eqSymm (.eqRefl _)).eqTrans
        ((pw_add A j (monus H j)).eqSymm.eqTrans (congrAp2 powF split (.eqRefl _)))))
  have hu : scalarAt h.largeBase x = U := by
    simp only [h,U,S,e,primeHinge,scalarAt,subst_ap2,PTm.subst_num,ConciseIPRA.PTm.subst_succ]
  have read := (geometric_column_summand (Γ := Γ) grid horizon p j x).andE₁
  rw [hu] at read
  have data : Γ ⊢[PRAAx] Y ≐ (t*u)*C :=
    (read.eqTrans (congrMul (.eqRefl _)
      (congrMul (congrMul (.eqRefl _) (pw_mul_bases S U j)) (.eqRefl _)))).eqTrans
        (by dsimp only [t,u,C,A,S,k,H]; ipra_ring)
  have cross : Γ ⊢[PRAAx] (t*u)*Z ≐ Y*B :=
    (congrMul (.eqRefl _) den.eqSymm).eqTrans
      ((by ipra_ring : Γ ⊢[PRAAx] (t*u)*(B*C) ≐ ((t*u)*C)*B).eqTrans
        (congrMul data.eqSymm (.eqRefl _)))
  have product : Γ ⊢[PRAAx] qmul (naturalPoint t) (normalizedWeight j S) ≐ embed (fraction (t*u) B) :=
    (qmul_congr (natural_point_fraction t) (.eqRefl _)).eqTrans
      ((embed_multiply _ _).eqSymm.eqTrans (embed_congr
        ((RationalNonnegativePowers.fraction_multiply t one u B (le_refl one) hB).eqTrans
          (RationalNonnegativePowers.fraction_congr (.eqRefl _) (one_mul B)))))
  exact product.eqTrans ((GaussianStirlingOddCoefficients.fraction_embed (t*u) B hB).eqTrans
    ((GaussianStirlingOddCoefficients.fraction_equal (t*u) B Y Z hB hZ cross).eqTrans
      (GaussianStirlingOddCoefficients.fraction_embed Y Z hZ).eqSymm))

/-- The positive geometric row has the same harmonic slope factor and
the same normalized integer column denominator as the negative row. -/
theorem positive_entry_with_slope (grid : Grid) (horizon p : PTm 1) (j x c F : PTm n)
    (hS : Γ ⊢[PRAAx] le one (scalarAt grid.denominator x))
    (hj : Γ ⊢[PRAAx] le j (scalarAt horizon x)) (hF : Γ ⊢[PRAAx] le one F) :
    let h := primeHinge grid horizon p
    let S := scalarAt grid.denominator x
    let e := pw (scalarAt grid.scale x) (num 3)
    let A := succ S*pw (succ S) e
    let H := scalarAt horizon x
    let k := scalarAt grid.order x
    Γ ⊢[PRAAx] qmul (normalizedWeight j S) (power (embed (fraction (j*c) F)) k) ≐
      qmul (power (embed (fraction c F)) k) (embed (fraction (inst2 (positiveBody h) j x) (num 9*pw A H))) := by
  intro h S e A H k
  let w := normalizedWeight j S
  let pJ := naturalPoint (pw j k)
  let s := power (embed (fraction c F)) k
  have seq := entry_log_power_factor j c F k hF
  have col := positive_entry_column grid horizon p j x hS hj
  exact (qmul_congr (.eqRefl w) seq).eqTrans
    ((qmul_associative w pJ s).eqSymm.eqTrans
      ((qmul_congr ((qmul_commutative w pJ).eqTrans col) (.eqRefl s)).eqTrans (qmul_commutative _ _)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderEntrySlope
