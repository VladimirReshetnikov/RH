import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.CenteredGeometricPrimeMoment
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderEntryLogarithm
import IPRADerivations.Analysis.Stirling.Expansions.OddSeries.GaussianStirlingOddCoefficients
import IPRADerivations.Analysis.Optimization.CubeInfimum.RationalCubeInfimumIntervals

/-! Read both endpoints of the geometric log bracket at the exact
harmonic slope and factorial denominator of the centered prime moment. -/

set_option autoImplicit false
set_option maxHeartbeats 450000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderHarmonicEntryReadback

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Harmonic (S)
open LeanProofs.IPRA.AnalyticNumberTheory.HarmonicChebyshev (S_mono)
open LeanProofs.IPRA.Analysis.Products (fact)
open SignedGammaWindowSelection (Grid)
open SignedGammaWindowSelection.Grid (scalarAt)
open PrimeRemainderGeometricHinge (crossing primeHinge)
open PrimeRemainderEntryLogarithm (prime_entry_log_bracket)
open CenteredGeometricPrimeMoment (harmonicSlope)
open GammaEulerMesh (factorial_positive)
open GaussianCoefficientNameBounds (unit)
open GaussianHarmonicLogarithmName (clock sample)
open GaussianRationalNaturalScale (natScale natScale_as_product naturalPoint)
open GaussianRationalSyntheticDivision (qmul_congr)
open RationalGaussianEmbedding (embed embed_congr)
open GaussianEuclideanDistanceName (fraction fraction_represents)
open RationalHarmonicInterval (interval horizon common common_value common_canonical at_common numerator)
open RationalValueBounds (upper upper_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def mesh (l : PTm n) : PTm n := GammaEulerConstantName.mesh (clock l)

/-- The finite harmonic interval at ordered positive endpoints is
the cleared nonnegative harmonic increment on a shared factorial. -/
theorem nonnegative_interval_fraction (a b M L : PTm n)
    (hab : Γ ⊢[PRAAx] le b a) (hL : Γ ⊢[PRAAx] le (horizon a b M) L) :
    let F := fact L
    let d := monus (S (M*a) F) (S (M*b) F)
    Γ ⊢[PRAAx] interval a b M ≐ fraction d F := by
  intro F d
  have inc := S_mono F (mul_le_mul_left M hab)
  have eq := natEq (eq_add_of_le inc)
  have num : Γ ⊢[PRAAx] ZT.eq (numerator a b M L) (ZT.ofNat d) := by
    apply ZT.derive
    rw [ZT.toZ_ofNat]
    simp only [numerator, ZT.toZ]
    dsimp [d]
    ipra_simps
    linear_combination eq
  apply (at_common _ _ _ _ hL).eqSymm.eqTrans
  have hf : Γ ⊢[PRAAx] le one F := factorial_positive L
  refine RationalFiniteSum.canonical_equal _ _ _ _ F F (common_canonical _ _ _ _)
    (RationalNormalForm.normalize_well_formed _ _ hf)
    (common_value _ _ _ _) (fraction_represents d F hf) hf hf ?_
  apply ZT.derive
  simp only [ZT.toZ_mul, ZT.toZ_ofNat]
  rw [ZT.toZ_eq num, ZT.toZ_ofNat]

private theorem step_fraction (s M L : PTm n)
    (hL : Γ ⊢[PRAAx] le (horizon (succ s) s M) L) :
    let F := fact L
    let d := monus (S (M*succ s) F) (S (M*s) F)
    Γ ⊢[PRAAx] interval (succ s) s M ≐ fraction d F :=
  nonnegative_interval_fraction (succ s) s M L (le_succ_self s) hL

theorem row_at_harmonic_slope (l a s L i : PTm n)
    (hL : Γ ⊢[PRAAx] le (horizon (succ s) s (mesh l)) L) :
    Γ ⊢[PRAAx] natScale (pw a (num 3)*i) (sample l (succ s) s) ≐
      embed (fraction (i*harmonicSlope a s (mesh l) L) (fact L)) := by
  let F := fact L
  let d := monus (S (mesh l*succ s) F) (S (mesh l*s) F)
  let m := pw a (num 3)*i
  have hF : Γ ⊢[PRAAx] le one F := factorial_positive L
  have vl : Γ ⊢[PRAAx] sample l (succ s) s ≐ GaussianPositiveRationalLogarithm.fraction d F :=
    (GaussianHarmonicLogarithmName.sample_at l (succ s) s).eqTrans
      ((embed_congr (step_fraction s (mesh l) L hL)).eqTrans
        (GaussianStirlingOddCoefficients.fraction_embed d F hF))
  have scaleValue : Γ ⊢[PRAAx] m*d ≐ i*harmonicSlope a s (mesh l) L := by
    dsimp only [m,d,F,harmonicSlope]
    ipra_ring
  have value : Γ ⊢[PRAAx] GaussianPositiveRationalLogarithm.fraction (m*d) (one*F) ≐
      GaussianPositiveRationalLogarithm.fraction (i*harmonicSlope a s (mesh l) L) F := by
    apply GaussianStirlingOddCoefficients.fraction_equal _ _ _ _
      (le_congr (.eqRefl _) (one_mul F).eqSymm hF) hF
    exact (congrMul scaleValue (.eqRefl _)).eqTrans (congrMul (.eqRefl _) (one_mul F).eqSymm)
  exact (natScale_as_product m _).eqTrans
    ((qmul_congr (.eqRefl (naturalPoint m)) vl).eqTrans
      ((GaussianStirlingOddCoefficients.fraction_product m one d F (le_refl _) hF).eqTrans
        (value.eqTrans (GaussianStirlingOddCoefficients.fraction_embed _ _ hF).eqSymm)))

theorem prime_entry_harmonic_slope_bracket (grid : Grid) (horizonTerm p : PTm 1) (x l L : PTm n)
    (hS : Γ ⊢[PRAAx] le one (scalarAt grid.denominator x))
    (hp : Γ ⊢[PRAAx] le one (scalarAt p x))
    (hj : Γ ⊢[PRAAx] lt (crossing (primeHinge grid horizonTerm p) x) (scalarAt horizonTerm x))
    (hL : Γ ⊢[PRAAx] le (horizon (succ (scalarAt grid.denominator x)) (scalarAt grid.denominator x) (mesh l)) L) :
    let j := crossing (primeHinge grid horizonTerm p) x
    let s := scalarAt grid.denominator x
    let a := scalarAt grid.scale x
    let C := harmonicSlope a s (mesh l) L
    let E := pw a (num 3)
    let log := fstT (ComplexPhase.logSample (clock l) (scalarAt p x))
    let val := fun i => fstT (embed (fraction (i*C) (fact L)))
    Γ ⊢[PRAAx] upper (val (pred j)) log (two+two*(E*pred j)) (unit l) ⋏
      upper log (val j) (two+two*(E*j)) (unit l) := by
  intro j s a C E log val
  have bracket := prime_entry_log_bracket grid horizonTerm p x l hS hp hj
  exact .andI
    (upper_congr (congrFst (row_at_harmonic_slope l a s L (pred j) hL)) (.eqRefl _) (.eqRefl _) (.eqRefl _) bracket.andE₁)
    (upper_congr (.eqRefl _) (congrFst (row_at_harmonic_slope l a s L j hL)) (.eqRefl _) (.eqRefl _) bracket.andE₂)

private theorem fraction_real (v F : PTm n) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] fstT (embed (fraction v F)) ≐ fraction v F :=
  (fst_pair _ _).eqTrans (RationalNormalForm.normalize_fixed_point _
    (RationalNormalForm.normalize_well_formed _ _ hF))

private theorem predecessor_bounds (j : PTm n) :
    Γ ⊢[PRAAx] le (pred j) j ⋏ le j (succ (pred j)) := by
  refine .orE (zero_or_succ j) ?_ ?_
  · have h : ((j ≐ zero) :: Γ) ⊢[PRAAx] j ≐ zero := Prf.hyp0
    have before := (congrPred h).eqTrans pred_zero
    exact .andI (le_congr before.eqSymm h.eqSymm (le_refl zero))
      (le_congr h.eqSymm (.eqRefl _) (zero_le _))
  · have h : ((j ≐ succ (pred j)) :: Γ) ⊢[PRAAx] j ≐ succ (pred j) := Prf.hyp0
    exact .andI (le_of_lt (Common.pred_lt h)) (le_congr h.eqSymm (.eqRefl _) (le_refl _))

/-- The sampled log of a prime power differs from the actual integer
slope at its entry row by at most one geometric step plus the explicit
same-clock evaluation error. Both contributions are on a common denominator. -/
theorem prime_entry_harmonic_slope_error (grid : Grid) (horizonTerm p : PTm 1) (x l L : PTm n)
    (hS : Γ ⊢[PRAAx] le one (scalarAt grid.denominator x))
    (hp : Γ ⊢[PRAAx] le one (scalarAt p x))
    (hj : Γ ⊢[PRAAx] lt (crossing (primeHinge grid horizonTerm p) x) (scalarAt horizonTerm x))
    (hL : Γ ⊢[PRAAx] le (horizon (succ (scalarAt grid.denominator x)) (scalarAt grid.denominator x) (mesh l)) L) :
    let j := crossing (primeHinge grid horizonTerm p) x
    let s := scalarAt grid.denominator x
    let a := scalarAt grid.scale x
    let C := harmonicSlope a s (mesh l) L
    let E := pw a (num 3)
    let log := fstT (ComplexPhase.logSample (clock l) (scalarAt p x))
    let err := two+two*(E*j)
    Γ ⊢[PRAAx] RationalValueBounds.radius log (fraction (j*C) (fact L))
      (E*unit l+err*s) (s*unit l) := by
  intro j s a C E log err
  let F := fact L
  let U := unit l
  let f := fun i => fraction (i*C) F
  let lowErr := two+two*(E*pred j)
  let payment := E*U+err*s
  have hF : Γ ⊢[PRAAx] le one F := factorial_positive L
  have hU : Γ ⊢[PRAAx] le one U := GaussianCoefficientNameBounds.unit_positive l
  have bracket := prime_entry_harmonic_slope_bracket grid horizonTerm p x l L hS hp hj hL
  have edge := predecessor_bounds (Γ := Γ) j
  have hM : Γ ⊢[PRAAx] le one (mesh l) := GammaEulerConstantName.mesh_positive (clock l)
  have hSufficient : Γ ⊢[PRAAx] le (mesh l*succ s) L :=
    le_trans (RationalHarmonicInterval.left_horizon (succ s) s (mesh l)) hL
  have gridSlope : Γ ⊢[PRAAx] le (s*C) (E*F) :=
    (CenteredGeometricPrimeMoment.harmonic_slope_bounds a s (mesh l) L hM hSufficient).andE₂
  have step : Γ ⊢[PRAAx] le (s*(j*C)) (s*(pred j*C)+E*F) := by
    have budget := Common.add_le_add (le_refl (s*(pred j*C))) gridSlope
    have succValue : Γ ⊢[PRAAx] s*(succ (pred j)*C) ≐ s*(pred j*C)+s*C := by ipra_ring
    exact le_trans
      (le_congr (.eqRefl _) succValue (mul_le_mul_left s (mul_le_mul_right C edge.andE₂)))
      budget
  have stepOrder : Γ ⊢[PRAAx] upper (f j) (f (pred j)) E s := by
    have e := natEq (eq_add_of_le step)
    apply RationalCubeInfimumIntervals.upper_of_representations _ _ (ZT.ofNat (j*C))
      (ZT.ofNat (pred j*C)) F F E s hF hF
      (fraction_represents _ _ hF) (fraction_represents _ _ hF)
    apply zle_of_toZ (F*monus (s*(pred j*C)+E*F) (s*(j*C)))
    simp only [ZT.toZ_mul,ZT.toZ_ofNat]
    ipra_simps
    linear_combination -(Groth.ι (IPRA.Q.mk Γ F))*e
  have before : Γ ⊢[PRAAx] upper (f (pred j)) log lowErr U :=
    upper_congr (fraction_real (pred j*C) F hF) (.eqRefl _) (.eqRefl _) (.eqRefl _) bracket.andE₁
  have after : Γ ⊢[PRAAx] upper log (f j) err U :=
    upper_congr (.eqRefl _) (fraction_real (j*C) F hF) (.eqRefl _) (.eqRefl _) bracket.andE₂
  have earlierError : Γ ⊢[PRAAx] le lowErr err :=
    add_le_add_left two (mul_le_mul_left two (mul_le_mul_left E edge.andE₁))
  have before' : Γ ⊢[PRAAx] upper (f (pred j)) log err U :=
    RationalValueBounds.upper_mono _ _ _ _ _ _ hU before (mul_le_mul_right U earlierError)
  have forward : Γ ⊢[PRAAx] upper (f j) log payment (s*U) :=
    RationalValueBounds.upper_triangle _ _ _ _ _ _ _ stepOrder before'
  have pay : Γ ⊢[PRAAx] le (err*(s*U)) (payment*U) := by
    unfold payment
    exact le_congr (.eqRefl _) (by ipra_ring) (le_add_left (err*(s*U)) (E*U*U))
  exact RationalValueBounds.radius_of_upper _ _ _ _
    (RationalValueBounds.upper_mono _ _ _ _ _ _ hU after pay) forward


end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderHarmonicEntryReadback
