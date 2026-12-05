import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderRationalFold

/-! On an occupied integer the terminal clipping pays its negative
prime-power multiplier, leaving one copy of the original coefficient
in each signed terminal charge. -/

set_option autoImplicit false
set_option maxHeartbeats 820000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderRationalTerminalCharges

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (bounded_radius_mono unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded radius_congr radius_multiply radius_power)
open GaussianFastValueCut (distance_difference_same)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalHorner (positive_product qmul qmul_canonical qzero)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalPowerAlgebra (power_product qmul_commutative)
open GaussianRationalPowerDifference (distance_refl_zero)
open GaussianRationalReciprocal (bound_congr bounded_product_one_left power powerF)
open GaussianRationalReconstruction (qsub_zero_right)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReciprocalHorner (qmul_associative)
open GaussianReconstructionRoots (distance_zero_iff)
open PrimeRemainderGeometricHinge
  (arithmeticCoefficient crossing hingeBody packedPrimeHinge packed_horizon_at packedGrid prime_entry_at_boundary)
open PrimeRemainderHarmonicBound (SmoothingData)
open PrimeRemainderRationalColumnSuffix
  (columnBoundary columnCoefficient columnDenominatorBase columnNumeratorBase large_base_positive
    original_prime_clipped_on_common_mass small_base_le)
open PrimeRemainderRationalFold (entryValue)
open PrimeRemainderRationalHinge (originalHinge reweight)
open PrimeRemainderRationalSuffixFactors (negative_suffix_factor_bounded)
open PrimeRemainderRationalTerminal (columnEntry terminal_power_of_gap)
open SignedGammaWindowSelection (Grid)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem terminal_factorization (u v P A c t N : PTm n)
    (hV : Γ ⊢[PRAAx] le one v) (hA : Γ ⊢[PRAAx] le one A) :
    Γ ⊢[PRAAx] qmul (radiusPoint (c*t) one) (power (radiusPoint (u*P) (v*A)) N) ≐
      qmul (radiusPoint c one) (qmul (radiusPoint (t*pw P N) (pw A N)) (power (radiusPoint u v) N)) := by
  let a := radiusPoint c one
  let b := radiusPoint t one
  let T := power (radiusPoint u v) N
  let W := power (radiusPoint P A) N
  have coef : Γ ⊢[PRAAx] qmul a b ≐ radiusPoint (c*t) one :=
    (radius_multiply c one t one (le_refl one) (le_refl one)).eqTrans
      (radius_congr (.eqRefl _) (one_mul one))
  have rate : Γ ⊢[PRAAx] power (radiusPoint (u*P) (v*A)) N ≐ qmul T W :=
    (congrAp2 powerF (.eqRefl N) (radius_multiply u v P A hV hA).eqSymm).eqTrans
      (power_product (radiusPoint u v) (radiusPoint P A) N)
  have rest : Γ ⊢[PRAAx] qmul b W ≐ radiusPoint (t*pw P N) (pw A N) :=
    (qmul_congr (.eqRefl b) (radius_power P A N hA)).eqTrans
      ((radius_multiply t one (pw P N) (pw A N) (le_refl one) (pw_one_le hA N)).eqTrans
        (radius_congr (.eqRefl _) (one_mul _)))
  exact (qmul_congr coef.eqSymm rate).eqTrans
    ((qmul_associative a b (qmul T W)).eqTrans (qmul_congr (.eqRefl a)
      ((qmul_congr (.eqRefl b) (qmul_commutative T W)).eqTrans
        ((qmul_associative b W T).eqSymm.eqTrans (qmul_congr rest (.eqRefl T))))))

private theorem terminal_bound (u v P A c t B N r : PTm n)
    (hV : Γ ⊢[PRAAx] le one v) (hA : Γ ⊢[PRAAx] le one A) (hB : Γ ⊢[PRAAx] le one B)
    (huv : Γ ⊢[PRAAx] le u v) (gap : Γ ⊢[PRAAx] le v (succ B*monus v u))
    (hN : Γ ⊢[PRAAx] le (B*r) N) (inside : Γ ⊢[PRAAx] le (t*pw P N) (pw A N)) :
    Γ ⊢[PRAAx] bounded (qmul (radiusPoint (c*t) one) (power (radiusPoint (u*P) (v*A)) N)) c (unit r) := by
  let Z := power (radiusPoint u v) N
  let M := t*pw P N
  let D := pw A N
  let hU := unit_positive (Γ := Γ) r
  have hD := pw_one_le hA N
  have factor : Γ ⊢[PRAAx] bounded (radiusPoint M D) one one :=
    bounded_radius_mono _ _ _ _ _ hD (le_refl one)
      (le_congr (Common.mul_one_right M).eqSymm (one_mul D).eqSymm inside) (radius_bounded M D hD)
  have powerBound := terminal_power_of_gap u v B N r hV hB huv gap hN
  have weighted := bounded_product_one_left hU (radius_bounded c one (le_refl one))
    (bounded_product_one_left hU factor powerBound)
  exact bound_congr (terminal_factorization u v P A c t N hV hA).eqSymm
    ((congrMul (.eqRefl c) (one_mul one)).eqTrans (Common.mul_one_right c)) (.eqRefl _) weighted

private theorem remove_terminal (e z C D : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (he : Γ ⊢[PRAAx] GaussianRationalHorner.canonical e)
    (hz : Γ ⊢[PRAAx] bounded z C D) :
    Γ ⊢[PRAAx] distanceBounded (qsub e z) e C D :=
  distance_congr (.eqRefl _) (qsub_zero_right e he) (zero_add C) (.eqRefl _)
    (distance_difference_same e z e qzero zero C D hD (distance_refl_zero e D hD)
      ((distance_zero_iff z C D hD).iffMpr hz))

/-- Once the original integer has entered, the rational terminal error
is charged against twice its original arithmetic coefficient. -/
theorem occupied_terminal_error (grid : Grid) (horizon U V : PTm 1)
    (data : SmoothingData) (y B r : PTm n) (hB : Γ ⊢[PRAAx] le one B)
    (hV : Γ ⊢[PRAAx] le one (scalarAt V (sndT y)))
    (huv : Γ ⊢[PRAAx] lt (scalarAt U (sndT y)) (scalarAt V (sndT y)))
    (gap : Γ ⊢[PRAAx] le (scalarAt V (sndT y)) (succ B*monus (scalarAt V (sndT y)) (scalarAt U (sndT y))))
    (hN : Γ ⊢[PRAAx] le (B*r) (scalarAt horizon (sndT y)))
    (active : Γ ⊢[PRAAx] lt (crossing (originalHinge grid horizon data) y)
      (scalarAt (originalHinge grid horizon data).horizon y)) :
    let h := originalHinge grid horizon data
    let g := reweight h horizon U V
    let u := scalarAt U (sndT y)
    let v := scalarAt V (sndT y)
    let A := scalarAt h.largeBase y
    let N := scalarAt horizon (sndT y)
    let C := inst2 (arithmeticCoefficient data) (fstT y) (sndT y)
    let mass := qmul (radiusPoint (monus v u) v) (radiusPoint (ap2 (sumF (hingeBody g)) N y) (pw (v*A) N))
    Γ ⊢[PRAAx] distanceBounded mass (entryValue grid horizon U V data y) (two*C) (unit r) := by
  intro h g u v A N C mass
  let P := scalarAt h.smallBase y
  let U' := unit r
  let T := fstT y
  let a := radiusPoint (monus v u*A) (monus (v*A) (u*P))
  have hD := unit_positive (Γ := Γ) r
  have hA := large_base_positive (Γ := Γ) grid horizon data y
  have hPA := small_base_le (Γ := Γ) grid horizon data y
  let grid' := packedGrid grid
  let horizon' := (packedPrimeHinge grid horizon).horizon
  let t : PTm 1 := fstT (var 0)
  have scalar : scalarAt t y = T := by simp only [t,T,scalarAt,subst_fstT,Syn.subst_var]
  have horizonRead : scalarAt horizon' y = N := packed_horizon_at grid horizon y
  have terminal : Γ ⊢[PRAAx] le (T*pw P N) (pw A N) := by
    have yes := prime_entry_at_boundary grid' horizon' t y active
    change Γ ⊢[PRAAx] le (scalarAt t y*pw P (scalarAt horizon' y)) (pw A (scalarAt horizon' y)) at yes
    rwa [scalar,horizonRead] at yes
  have epos : Γ ⊢[PRAAx] distanceBounded (columnBoundary true grid horizon U V data y)
      (columnEntry true grid horizon U V data y) C U' := by
    have fit : Γ ⊢[PRAAx] le (one*pw A N) (pw A N) :=
      le_congr (one_mul _).eqSymm (.eqRefl _) (le_refl _)
    have bound := terminal_bound u v A A C one B N r hV hA hB (le_of_lt huv) gap hN fit
    have term : Γ ⊢[PRAAx] bounded (qmul (radiusPoint C one) (power (radiusPoint (u*A) (v*A)) N)) C U' :=
      bound_congr (qmul_congr (radius_congr (Common.mul_one_right C) (.eqRefl one)) (.eqRefl _))
        (.eqRefl _) (.eqRefl _) bound
    exact remove_terminal (columnEntry true grid horizon U V data y) _ C U' hD (qmul_canonical _ _) term
  have eneg : Γ ⊢[PRAAx] distanceBounded (columnBoundary false grid horizon U V data y)
      (columnEntry false grid horizon U V data y) C U' := by
    have term := terminal_bound u v P A C T B N r hV hA hB (le_of_lt huv) gap hN terminal
    have read : scalarAt (originalHinge grid horizon data).primePower y = T := scalar
    have eq : Γ ⊢[PRAAx] columnCoefficient false grid horizon data y ≐ C*T := by
      change Γ ⊢[PRAAx] C*scalarAt (originalHinge grid horizon data).primePower y ≐ C*T
      rw [read]
      exact .eqRefl _
    have correct := bound_congr (qmul_congr (radius_congr eq.eqSymm (.eqRefl one)) (.eqRefl _))
      (.eqRefl _) (.eqRefl _) term
    exact remove_terminal (columnEntry false grid horizon U V data y) _ C U' hD (qmul_canonical _ _) correct
  have neg := distance_mul_left_one hD (negative_suffix_factor_bounded u v P A hA huv hPA) eneg
  exact distance_congr (original_prime_clipped_on_common_mass grid horizon U V data y hV huv).eqSymm
    (.eqRefl _) (by ipra_ring : Γ ⊢[PRAAx] C+one*C ≐ two*C) (.eqRefl _)
    (distance_difference_same _ _ _ _ _ _ _ hD epos neg)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderRationalTerminalCharges
