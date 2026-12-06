import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderMellinDecayBenchmark

/-! Decay of the two original Mellin endpoint terms with an explicit
strict-right margin and the literal integer cutoff E^W. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderMellinCutoffDecay

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded)
open GaussianEulerIntegrandName (coefficient powerExponentF powerExponentData powerRadius powerF powerData
  power_exponent_at power_regular power_input)
open GaussianEulerPowerIncrement (point)
open GaussianEulerVerticalExponentReference (source)
open GaussianEulerVerticalNativeProjection (argument imaginary_zero)
open GaussianGammaCanonicalExponent (constantF constant_at)
open GaussianGammaEulerHeadShift (shifted)
open GaussianNamedDifferenceQuotient (separated)
open GaussianNameEquivalence (cross_refl cross_trans)
open GaussianRationalHorner (canonical positive_product qzero qmul)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bound_congr)
open GaussianSignedNameExponentialOrder (realSamples)
open PrimeRemainderMellinDecayBenchmark (reference reference_power)
open PrimeRemainderMellinUpperEndpointNorm (endpoint_norm_from_real_powers)
open RationalArgmin (rationalLE)
open RationalGaussianEmbedding (axis scalarZero embed)
open RationalValueBounds (upper upper_congr upper_triangle upper_mono upper_of_radius radius_of_upper)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem power_exponent_axis_at (j z B a b : PTm n) (h : Γ ⊢[PRAAx] axis (coefficient z B)) :
    Γ ⊢[PRAAx] canonical (ap2 powerExponentF j (powerExponentData z B a b)) ⋏
      axis (ap2 powerExponentF j (powerExponentData z B a b)) := by
  have e := power_exponent_at (Γ := Γ) j z B a b
  exact .andI (GaussianRationalHorner.canonical_congr e (GaussianRationalHorner.qmul_canonical _ _))
    (RationalGaussianEmbedding.axis_congr e.eqSymm
      (RationalGaussianEmbedding.axis_multiply _ _ h (GaussianPositiveRationalLogarithm.sample_axis _ a b)))

private theorem power_exponent_axis (z B a b : PTm n) (h : Γ ⊢[PRAAx] axis (coefficient z B)) :
    Γ ⊢[PRAAx] realSamples powerExponentF (powerExponentData z B a b) := by
  refine .allI ?_
  have hs : Γ.map Fm.shift ⊢[PRAAx] axis (coefficient (Syn.shift z) (Syn.shift B)) := by
    simpa only [Fm.shift,Syn.shift,RationalGaussianEmbedding.subst_axis,GaussianEulerIntegrandName.subst_coefficient] using h.shift
  simpa only [realSamples,Syn.shift,GaussianEulerIntegrandName.subst_powerExponentData] using
    power_exponent_axis_at (var 0) (Syn.shift z) (Syn.shift B) (Syn.shift a) (Syn.shift b) hs

private theorem power_fixed (p z B a b : PTm n) (h : Γ ⊢[PRAAx] axis (coefficient z B)) :
    Γ ⊢[PRAAx] GaussianRationalConjugation.point (point p z B a b) ≐ point p z B a b := by
  let x := powerExponentData z B a b
  let R := powerRadius z B a b
  let u := GaussianRadiusExponentialName.inputPrecision R p
  let c := ap2 powerExponentF u x
  let K := GaussianRadiusExponentialName.index R p
  have hc := power_exponent_axis_at u z B a b h
  have rep := RationalGaussianEmbedding.canonical_axis_roundtrip c hc.andE₁ hc.andE₂
  have fixed : Γ ⊢[PRAAx] GaussianRationalConjugation.point c ≐ c :=
    (GaussianRationalConjugation.point_congr rep.eqSymm).eqTrans
      ((GaussianRationalConjugation.point_embed (fstT c)).eqTrans rep)
  have obs : Γ ⊢[PRAAx] point p z B a b ≐ GaussianRationalPolynomialExponential.scalarSum c K :=
    GaussianRadiusExponentialName.sample_at powerExponentF R p x
  exact (GaussianRationalConjugation.point_congr obs).eqTrans
    ((GaussianRationalConjugation.point_scalar_sum c K).eqTrans
      ((GaussianNameConjugation.scalar_sum_congr K fixed).eqTrans obs.eqSymm))

private theorem reference_source (R W a b : PTm n) (hR : Γ ⊢[PRAAx] le one R)
    (hW : Γ ⊢[PRAAx] le one W) (hab : Γ ⊢[PRAAx] GaussianPositiveRationalLogarithm.source a b) :
    Γ ⊢[PRAAx] source (reference W) R W a b := by
  have pre : Γ ⊢[PRAAx] le (pred W) W :=
    le_of_eq_add (d := one) ((Common.pos_of_one_le hW).eqTrans (by ipra_ring))
  have size : Γ ⊢[PRAAx] le (pred W) (R*W) :=
    le_trans pre (le_congr (one_mul W) (.eqRefl _) (mul_le_mul_right W hR))
  exact .andI (.andI hW (ComplexLogarithmRemainder.bounded_mono
    (ComplexLogarithmRemainder.integer_disk (pred W)) size)) hab

private theorem reference_axis (W : PTm n) (hW : Γ ⊢[PRAAx] le one W) :
    Γ ⊢[PRAAx] axis (coefficient (reference W) W) := by
  apply GaussianEulerRealPowerLowerOrder.coefficient_axis _ W hW
  apply ZT.derive
  simp only [reference,GaussianRootAlgebra.im_scale,GaussianRootAlgebra.im_one,ZT.toZ_ofNat,Q.mk_zero,map_zero]
  ring

private theorem zero_coordinate : Γ ⊢[PRAAx] fstT (qzero : PTm n) ≐ scalarZero :=
  (congrFst RationalGaussianEmbedding.embed_zero).eqSymm.eqTrans
    ((fst_pair _ _).eqTrans
      (RationalNormalForm.normalize_fixed_point _ (RationalNormalForm.normalize_well_formed _ _ (le_refl one))))

private theorem reference_upper (E : PTm n) (hE : Γ ⊢[PRAAx] le one E) :
    Γ ⊢[PRAAx] upper (fstT (radiusPoint one E)) scalarZero one E := by
  let c := radiusPoint one E
  have hc : Γ ⊢[PRAAx] canonical c := GaussianRationalHorner.ofGaussian_canonical _ _ hE
  have near : Γ ⊢[PRAAx] GaussianRationalMetric.distanceBounded c qzero one E :=
    bound_congr (GaussianRationalReconstruction.qsub_zero_right c hc).eqSymm (.eqRefl _) (.eqRefl _) (radius_bounded one E hE)
  exact upper_congr (.eqRefl _) zero_coordinate (.eqRefl _) (.eqRefl _)
    (upper_of_radius _ _ _ _ (GaussianNamedPositiveExponentialOrder.scalar_coordinate_distance c qzero one E hE near))

/-- For a real exponent at most −1/W the original finite power at E^W
has norm at most 1/E + 1/2^p. The denominator b is kept arbitrary. -/
theorem real_cutoff_power (p z R B E W b : PTm n)
    (hE : Γ ⊢[PRAAx] le one E) (hW : Γ ⊢[PRAAx] le one W)
    (hR : Γ ⊢[PRAAx] le one R)
    (hz : Γ ⊢[PRAAx] source z R B (b*pw E W) b)
    (axisZ : Γ ⊢[PRAAx] axis (coefficient z B))
    (gap : Γ ⊢[PRAAx] rationalLE (fstT (coefficient z B)) (fstT (coefficient (reference W) W))) :
    Γ ⊢[PRAAx] bounded (point p z B (b*pw E W) b) (unit p+E) (unit p*E) := by
  let T := pw E W
  let a := b*T
  let U := unit p
  let c := radiusPoint one E
  let Q := point p z B a b
  have hT := pw_one_le hE W
  have hU := unit_positive (Γ := Γ) p
  have ht : Γ ⊢[PRAAx] le b a :=
    le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_left b hT)
  have stage := GaussianEulerPowerInputProperness.original_power_proper (reference W) W a b T one
    hW hz.andE₂ (.andI hT (le_refl one)) (by dsimp only [a]; ipra_ring)
  have right := cross_trans _ _ _ _ _ _ stage (reference_power E W hE hW)
  have hw := reference_source R W a b hR hW hz.andE₂
  have ordered := PrimeRemainderMellinSignedPowerOrder.real_power_order z B (reference W) W R a b
    hz hw axisZ (reference_axis W hW) gap ht
  have lhs := cross_refl powerF (powerData z B a b) (power_regular z B a b (.andI hz.andE₁.andE₁ hz.andE₂))
  have up : Γ ⊢[PRAAx] upper (fstT Q) (fstT c) one U := by
    apply GaussianNamedRealOrderTransport.remove_upper_slack _ _ _ _ one
    let j := GaussianNamedRealOrderTransport.precision (fstT Q) (fstT c) U one
    have paid := GaussianNamedRealOrderTransport.transport_at powerF powerF powerF constantF
      (powerData z B a b) (powerData z B a b) (powerData (reference W) W a b) c p j lhs right ordered
    change Γ ⊢[PRAAx] upper (fstT Q) (fstT c) (one*unit j+one*U) (U*unit j)
    exact upper_congr (.eqRefl _) (congrFst (constant_at j c)) (by dsimp only [U]; ipra_ring) (.eqRefl _) paid
  have top : Γ ⊢[PRAAx] upper (fstT Q) scalarZero (U+E) (U*E) :=
    upper_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
      (upper_triangle (fstT Q) (fstT c) scalarZero one U one E up (reference_upper E hE))
  have low := GaussianRealNameExponentialNonnegative.original_observation_nonnegative powerExponentF
    (powerRadius z B a b) (powerExponentData z B a b) p (power_input z B a b (.andI hz.andE₁.andE₁ hz.andE₂))
    (power_exponent_axis z B a b axisZ)
  have payLow : Γ ⊢[PRAAx] le (one*(U*E)) ((U+E)*U) :=
    le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_right U (le_add_left E U))
  have bot : Γ ⊢[PRAAx] upper scalarZero (fstT Q) (U+E) (U*E) :=
    upper_mono _ _ one U (U+E) (U*E) hU low payLow
  have equiv := GaussianEulerDecayRealSamples.fixed_axis_embedding Q (power_fixed p z B a b axisZ)
  have hUE := positive_product (Γ := Γ) _ _ hU hE
  have dist := RationalGaussianNameEmbedding.distance_from_radius (fstT Q) scalarZero _ _ hUE
    (radius_of_upper _ _ _ _ top bot)
  have can := GaussianRationalHorner.canonical_congr equiv.eqSymm (RationalGaussianEmbedding.embed_canonical (fstT Q))
  exact bound_congr (GaussianRationalReconstruction.qsub_zero_right Q can) (.eqRefl _) (.eqRefl _)
    (GaussianRationalDistanceOrder.distance_congr equiv RationalGaussianEmbedding.embed_zero (.eqRefl _) (.eqRefl _) dist)

/-- The two actual upper endpoint terms have a common 8B/E bound
once the original clock pays E and the fixed real exponent margin. -/
theorem endpoint_at_integer_cutoff (p z R B m E W b : PTm n)
    (hE : Γ ⊢[PRAAx] le one E) (hW : Γ ⊢[PRAAx] le one W)
    (hR : Γ ⊢[PRAAx] le one R) (hm : Γ ⊢[PRAAx] le one m)
    (paid : Γ ⊢[PRAAx] le E (unit p))
    (s : Γ ⊢[PRAAx] separated z B) (s' : Γ ⊢[PRAAx] separated (shifted z B) B)
    (hw : Γ ⊢[PRAAx] source (shifted (shifted z B) B) R B (b*pw E W) b)
    (hv : Γ ⊢[PRAAx] source (shifted z B) R B (b*pw E W) b)
    (gapW : Γ ⊢[PRAAx] rationalLE (fstT (coefficient (argument (shifted (shifted z B) B)) B))
      (fstT (coefficient (reference W) W)))
    (gapV : Γ ⊢[PRAAx] rationalLE (fstT (coefficient (argument (shifted z B)) B))
      (fstT (coefficient (reference W) W))) :
    Γ ⊢[PRAAx] bounded (PrimeRemainderMellinDirichletAtom.endpoint p z B m (b*pw E W) b) ((num 8)*B) E := by
  let A := unit p+E
  let D := unit p*E
  let x := shifted (shifted z B) B
  let y := shifted z B
  have hD := positive_product (Γ := Γ) _ _ (unit_positive p) hE
  have hDU := positive_product (Γ := Γ) _ _ hD (unit_positive p)
  have top := real_cutoff_power p (argument x) R B E W b hE hW hR
    (.andI (GaussianEulerVerticalNativeProjection.upper_source x R B hw.andE₁) hw.andE₂)
    (GaussianEulerRealPowerLowerOrder.coefficient_axis _ _ s.andE₁ (imaginary_zero x)) gapW
  have bot := real_cutoff_power p (argument y) R B E W b hE hW hR
    (.andI (GaussianEulerVerticalNativeProjection.upper_source y R B hv.andE₁) hv.andE₂)
    (GaussianEulerRealPowerLowerOrder.coefficient_axis _ _ s.andE₁ (imaginary_zero y)) gapV
  have both := endpoint_norm_from_real_powers p z R B m (b*pw E W) b A A D hm hD s s' hw hv top bot
  let N := PrimeRemainderMellinUpperEndpointNorm.numerator p B A A D
  let P := PrimeRemainderMellinUpperEndpointNorm.denominator p D
  apply bounded_radius_mono _ N P ((num 8)*B) E hDU hE _ both
  have prod := mul_le_mul_right ((num 6)*B*E*unit p) paid
  have shiftedBound := add_le_add_right (two*B*E*unit p*unit p) prod
  exact le_congr (by dsimp only [N,PrimeRemainderMellinUpperEndpointNorm.numerator,A,D]; ipra_ring)
    (by dsimp only [P,PrimeRemainderMellinUpperEndpointNorm.denominator,D]; ipra_ring) shiftedBound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderMellinCutoffDecay
