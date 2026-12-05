import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderRationalEntryFactors
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderRationalEntryProjection

/-! The actual occupied literal entry, before the terminal correction,
compares with the matching variable switched Euler summand. -/

set_option autoImplicit false
set_option maxHeartbeats 1060000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderRationalActiveEntry

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.HarmonicChebyshev (wt)
open LeanProofs.IPRA.AnalyticNumberTheory.WeightedMangoldt (Lam lamB)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open GammaEulerMesh (factorial_positive)
open GaussianCoefficientNameBounds (bounded_radius_mono unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded radius_congr radius_multiply)
open GaussianRationalDistanceOrder
  (distance_congr distance_radius_mono distance_radius_mono_den distance_symmetric distance_triangle_same norm_from_distance_same)
open GaussianRationalHorner (ofGaussian_canonical positive_product qmul qmul_canonical)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalPowerAlgebra (commute_nested)
open GaussianRationalPowerDifference (bounded_power_integer)
open GaussianRationalReciprocal (bound_congr power power_canonical qone)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReciprocalHorner (qmul_associative)
open PrimeRemainderDirectTwistedColumn (signedColumn twistCost)
open PrimeRemainderGeometricHinge (arithmeticCoefficient crossing packedGrid primeHinge primeRemainderHinge)
open PrimeRemainderHarmonicBound (SmoothingData twistedResidue)
open PrimeRemainderLegendreSampleReadback (twistPhaseClock)
open PrimeRemainderNegativeEntry (negativeFactor negative_factor_error)
open PrimeRemainderRationalEntryFactors (literal_entry_factorization)
open PrimeRemainderRationalEntryProjection (residue_row_against_observed)
open PrimeRemainderRationalEntryResidue (cleared_entry signed_entry_against_observation)
open PrimeRemainderRationalEntryRoot (sampledEntry)
open PrimeRemainderRationalFold (entryValue)
open PrimeRemainderRationalHinge (originalHinge)
open PrimeRemainderRationalSuffixFactors (negative_suffix_factor_bounded)
open PrimeRemainderSignedLocalMean (meanFactor)
open PrimeRemainderVariableFiniteEuler (entryWeight)
open RetainedCharacterColumnCancellation (relativeColumnPrecision)
open SignedGammaWindowSelection (Grid)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n m : ℕ} {Γ : List (Fm PTm n)}

private theorem subst_scalarAt (σ : Fin n → PTm m) (p : PTm 1) (x : PTm n) :
    Syn.subst σ (scalarAt p x) = scalarAt p (Syn.subst σ x) := by
  simp only [scalarAt,Syn.subst_subst]

private theorem coefficient_at (data : SmoothingData) (x t : PTm n) :
    let d := scalarAt data.twist x
    let q := scalarAt data.modulus x
    let M := scalarAt data.mesh x
    let F := fact (scalarAt data.horizon x)
    let H := fact (scalarAt data.cutoff x)
    inst2 (arithmeticCoefficient data) t x = twistedResidue d q t*Lam wt t (pairT M F)*quo H t := by
  change Syn.subst ![t,x] (arithmeticCoefficient data) = _
  simp only [arithmeticCoefficient,twistedResidue,subst_inst2,scalarAt,
    PTm.subst_mul,PTm.subst_monus,PTm.subst_add,subst_ap2,subst_eqb,subst_pairT,
    Syn.subst_var,Syn.subst_subst,PTm.subst_succ,PTm.subst_zero,
    Matrix.cons_val_zero,Matrix.cons_val_one]

private theorem unit_radius (U V : PTm n) (hV : Γ ⊢[PRAAx] le one V) (huv : Γ ⊢[PRAAx] le U V) :
    Γ ⊢[PRAAx] bounded (radiusPoint U V) one one := bounded_radius_mono _ _ _ _ _ hV (le_refl one)
    (le_congr (Common.mul_one_right U).eqSymm (one_mul V).eqSymm huv) (radius_bounded U V hV)

/-- At a genuinely occupied row, join the literal positive power, the
negative suffix factor, the harmonic factorials, and the switched character row. -/
theorem active_entry_against_observed (grid : Grid) (horizon U V : PTm 1) (data : SmoothingData)
    (y b m c l K r C E : PTm n)
    (ha : Γ ⊢[PRAAx] le one (scalarAt (packedGrid grid).scale y))
    (hS : Γ ⊢[PRAAx] le one (scalarAt (packedGrid grid).denominator y))
    (ht : Γ ⊢[PRAAx] le one (fstT y))
    (active : Γ ⊢[PRAAx] lt (crossing (originalHinge grid horizon data) y)
      (scalarAt (originalHinge grid horizon data).horizon y))
    (hv : Γ ⊢[PRAAx] le one (scalarAt V (sndT y)))
    (huv : Γ ⊢[PRAAx] lt (scalarAt U (sndT y)) (scalarAt V (sndT y)))
    (hb : Γ ⊢[PRAAx] le one b) :
    let S := scalarAt (packedGrid grid).denominator y
    let A := pw (scalarAt (packedGrid grid).scale y) (num 3)
    let q := scalarAt data.modulus (sndT y)
    let d := scalarAt data.twist (sndT y)
    let L := scalarAt data.horizon (sndT y)
    let N := scalarAt data.cutoff (sndT y)
    let t := fstT y
    let T := fact N*fact L
    let u := scalarAt U (sndT y)
    let v := scalarAt V (sndT y)
    let Z := power (radiusPoint u v) (crossing (originalHinge grid horizon data) y)
    let F := radiusPoint (monus v u*pw (succ S) A) (monus (v*pw (succ S) A) (u*pw S A))
    let W := entryWeight l K (b+m) b t
    let D := unit r
    (Γ ⊢[PRAAx] le t N) →
    (Γ ⊢[PRAAx] scalarAt data.mesh (sndT y) ≐ GammaEulerConstantName.mesh l) →
    (Γ ⊢[PRAAx] le (GammaEulerConstantName.mesh l*t) L) →
    (Γ ⊢[PRAAx] le (A*D) (succ S)) →
    (Γ ⊢[PRAAx] bounded (radiusPoint (inst2 (arithmeticCoefficient data) t (sndT y)) T) C one) →
    (Γ ⊢[PRAAx] distanceBounded Z (sampledEntry K b m t) one D) →
    (Γ ⊢[PRAAx] distanceBounded F (radiusPoint m (b+m)) one D) →
    (Γ ⊢[PRAAx] le one q) → (Γ ⊢[PRAAx] Primes.prime d) → (Γ ⊢[PRAAx] par d ≐ one) → (Γ ⊢[PRAAx] gcd q d ≐ one) →
    (Γ ⊢[PRAAx] le (twistPhaseClock d r) c) → (Γ ⊢[PRAAx] le (phasePrecisionFloor (relativeColumnPrecision q r)) c) →
    (Γ ⊢[PRAAx] bounded W E one) →
    (Γ ⊢[PRAAx] distanceBounded (qmul (radiusPoint one T) (entryValue grid horizon U V data y))
      (qmul (radiusPoint b (b+m)) (qmul W (qmul (meanFactor q) (signedColumn q d c t))))
      (num 5*C+E*(twistCost+two)) D) := by
  intro S A q d L N t T u v Z F W D htN mesh hL pay hC entry rate hq hd ho hc hp hr hE
  let G := packedGrid grid
  let h := originalHinge grid horizon data
  let j := crossing h y
  let B := b+m
  let beta := radiusPoint b B
  let Y := sampledEntry K b m t
  let J := negativeFactor j S A t
  let A0 := inst2 (arithmeticCoefficient data) t (sndT y)
  let radius := radiusPoint A0 T
  have hD : Γ ⊢[PRAAx] le one D := unit_positive r
  have hB : Γ ⊢[PRAAx] le one B := le_trans hb (le_add_right _ _)
  have hT : Γ ⊢[PRAAx] le one T := positive_product _ _ (factorial_positive N) (factorial_positive L)
  have hZ : Γ ⊢[PRAAx] bounded Z one one :=
    bound_congr (.eqRefl _) (LeanProofs.IPRA.AnalyticNumberTheory.Order.pw_one_base j) (.eqRefl _)
      (bounded_power_integer (radiusPoint u v) one j (unit_radius u v hv (le_of_lt huv)))
  have hY : Γ ⊢[PRAAx] bounded Y two one :=
    bound_congr (.eqRefl _) (succ_eq_add_one one).eqSymm (.eqRefl _)
      (norm_from_distance_same (le_refl one)
        (distance_radius_mono_den (le_refl one) hD (distance_symmetric Z Y one D hD entry)) hZ)
  have hF : Γ ⊢[PRAAx] bounded F one one :=
    negative_suffix_factor_bounded u v (pw S A) (pw (succ S) A)
      (pw_one_le (Common.one_le_succ S) A) huv (pw_le_pw A (le_succ_self S))
  let p : PTm 1 := fstT (var 0)
  have readT : scalarAt p y = t := by simp only [p,t,scalarAt,subst_fstT,Syn.subst_var]
  have readArg : scalarAt h.primePower y = t := readT
  have hJ0 := negative_factor_error G h.horizon p y hS ha (readT ▸ ht) active
  have hJ : Γ ⊢[PRAAx] distanceBounded J qone one D := by
    have near : Γ ⊢[PRAAx] distanceBounded qone J A (succ S) := by
      dsimp only at hJ0
      rw [readT] at hJ0
      exact hJ0
    exact distance_symmetric _ _ _ _ hD (distance_radius_mono _ _ _ _ _ _ (Common.one_le_succ S) hD
      (le_congr (.eqRefl _) (one_mul _).eqSymm pay) near)
  have signed := signed_entry_against_observation Z Y J F b m one one one two D hD hB (power_canonical _ _)
    (qmul_canonical _ _) hZ hY hF entry hJ rate
  have scaled := distance_mul_left_one hD hC signed
  have decomp := literal_entry_factorization grid horizon U V data y hv
  dsimp only at decomp
  rw [readArg] at decomp
  have left : Γ ⊢[PRAAx] qmul (radiusPoint one T) (entryValue grid horizon U V data y) ≐
      qmul radius (GaussianRationalMetric.qsub Z (qmul F (qmul Z J))) := by
    let X := GaussianRationalMetric.qsub Z (qmul F (qmul Z J))
    have coeff : Γ ⊢[PRAAx] qmul (radiusPoint one T) (radiusPoint A0 one) ≐ radius :=
      (radius_multiply one T A0 one hT (le_refl one)).eqTrans (radius_congr (one_mul A0) (Common.mul_one_right T))
    exact (qmul_congr (.eqRefl _) decomp).eqTrans
      ((qmul_associative (radiusPoint one T) (radiusPoint A0 one) X).eqSymm.eqTrans (qmul_congr coeff (.eqRefl X)))
  let B0 := twistedResidue d q t
  let W0 := Lam wt t (pairT (GammaEulerConstantName.mesh l) (fact L))
  have coeff : Γ ⊢[PRAAx] A0 ≐ B0*W0*quo (fact N) t := by
    dsimp only [A0,B0,W0]
    rw [coefficient_at]
    exact congrMul (congrMul (.eqRefl _) (congrAp2 (sumF (lamB wt)) (.eqRefl _)
      (congrPairT (.eqRefl t) (congrPairT mesh (.eqRefl (fact L)))))) (.eqRefl _)
  have cleared : Γ ⊢[PRAAx] qmul radius Y ≐ qmul (radiusPoint B0 one) W :=
    (qmul_congr (radius_congr coeff (.eqRefl T)) (.eqRefl Y)).eqTrans (cleared_entry d q N L l K b m t ht htN hL)
  have right : Γ ⊢[PRAAx] qmul radius (qmul beta Y) ≐ qmul beta (qmul (radiusPoint B0 one) W) :=
    (commute_nested radius beta Y).eqTrans (qmul_congr (.eqRefl beta) cleared)
  have first := distance_congr left.eqSymm right (by ipra_ring : Γ ⊢[PRAAx] C*(one+(one+one+two*one)) ≐ num 5*C)
    (.eqRefl D) scaled
  have phase := residue_row_against_observed q d c l K b m t r E ht hq hd ho hc hp hr hE
  have second := distance_congr (.eqRefl _) (.eqRefl _) (one_mul _) (.eqRefl D)
    (distance_mul_left_one hD (unit_radius b B hB (le_add_right b m)) phase)
  exact distance_triangle_same _ _ _ _ _ _ hD first second

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderRationalActiveEntry
