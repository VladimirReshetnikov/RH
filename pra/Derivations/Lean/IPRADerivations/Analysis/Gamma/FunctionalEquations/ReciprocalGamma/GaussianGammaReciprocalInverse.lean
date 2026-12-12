import IPRADerivations.Analysis.Names.Arithmetic.GaussianBoundedInverseApartness
import IPRADerivations.Analysis.Gamma.EulerProducts.FiniteHeads.Denominators.GaussianGammaEulerHeadLower
import IPRADerivations.Analysis.Gamma.EulerProducts.Approximants.FiniteAlgebra.GaussianGammaC9Bound
import IPRADerivations.Analysis.Exponential.Names.Identities.GaussianExponentialInverse

/-!
# The original Gamma reciprocal on a disk with the C12 pole guard

The rational reciprocal of the literal Euler head and the actual
exponential of the negative C7 exponent give a regular inverse. The
exact C9 radius and the C12 head separation bound its observations by
the reciprocal of the displayed C13 constant. This bounded inverse
supplies the finite anchor of the original named reciprocal program.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianGammaReciprocalInverse

open_ipra
open GaussianNameArithmetic (multiplyF multiplyData multiply_fast multiply_equivalent)
open GaussianNameRingLaws (oneF one_at one_fast multiply_associative multiply_commutative negativeF negativeData)
open GaussianNameEquivalence (crossEquivalent cross_refl cross_to_diagonal cross_symm cross_trans
  diagonal_refl)
open GaussianEuclideanDistanceName (pointCN)
open GaussianGammaCanonicalExponent (constantF constant_at constant_regular exponentF exponentData exponentRadius)
open GaussianGammaCanonicalExponentBound (numericalRadius exact_exponential_input)
open GaussianGammaC9Bound (exponentialMajorant)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (qone reciprocal bounded_product bound_congr)
open GaussianRationalHorner (qmul positive_product)
open GaussianExponentialSmallPerturbation (smallSamples)
open GaussianBoundedInverseApartness (ones_equivalent)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem named_product_exchange (a b c d : PR 2) (w x y z : PTm n)
    (ha : Γ ⊢[PRAAx] pointCN a w) (hb : Γ ⊢[PRAAx] pointCN b x)
    (hc : Γ ⊢[PRAAx] pointCN c y) (hd : Γ ⊢[PRAAx] pointCN d z) :
    Γ ⊢[PRAAx] crossEquivalent
      (multiplyF (multiplyF a b) (multiplyF c d))
      (multiplyF (multiplyF a c) (multiplyF b d))
      (multiplyData (multiplyF a b) (multiplyF c d) (multiplyData a b w x) (multiplyData c d y z))
      (multiplyData (multiplyF a c) (multiplyF b d) (multiplyData a c w y) (multiplyData b d x z)) :=
  let CD := multiplyF c d; let BD := multiplyF b d
  let cd := multiplyData c d y z; let bd := multiplyData b d x z
  let cdN := multiply_fast c d y z hc hd; let bdN := multiply_fast b d x z hb hd
  cross_trans _ _ _ _ _ _ (multiply_associative a b CD w x cd ha hb cdN)
    (cross_trans _ _ _ _ _ _
      (multiply_equivalent a a (multiplyF b CD) (multiplyF c BD) w w
        (multiplyData b CD x cd) (multiplyData c BD y bd) ha ha
        (multiply_fast b CD x cd hb cdN) (multiply_fast c BD y bd hc bdN) (diagonal_refl a w)
        (cross_to_diagonal _ _ _ _ (cross_trans _ _ _ _ _ _
          (cross_symm _ _ _ _ (multiply_associative b c d x y z hb hc hd))
          (cross_trans _ _ _ _ _ _
            (multiply_equivalent (multiplyF b c) (multiplyF c b) d d (multiplyData b c x y) (multiplyData c b y x) z z
              (multiply_fast b c x y hb hc) (multiply_fast c b y x hc hb) hd hd
              (cross_to_diagonal _ _ _ _ (multiply_commutative b c x y hb hc)) (diagonal_refl d z))
            (multiply_associative c b d y x z hc hb hd)))))
      (cross_symm _ _ _ _ (multiply_associative a c BD w y bd ha hc bdN)))

theorem inverse_pairs (a b c d : PR 2) (w x y z ref : PTm n)
    (ha : Γ ⊢[PRAAx] pointCN a w) (hb : Γ ⊢[PRAAx] pointCN b x)
    (hc : Γ ⊢[PRAAx] pointCN c y) (hd : Γ ⊢[PRAAx] pointCN d z)
    (hac : Γ ⊢[PRAAx] crossEquivalent (multiplyF a c) oneF (multiplyData a c w y) ref)
    (hbd : Γ ⊢[PRAAx] crossEquivalent (multiplyF b d) oneF (multiplyData b d x z) ref) :
    Γ ⊢[PRAAx] crossEquivalent (multiplyF (multiplyF a b) (multiplyF c d)) oneF
      (multiplyData (multiplyF a b) (multiplyF c d) (multiplyData a b w x) (multiplyData c d y z)) ref :=
  let hf := one_fast (Γ := Γ) ref
  cross_trans _ _ _ _ _ _ (named_product_exchange a b c d w x y z ha hb hc hd)
    (cross_trans _ _ _ _ _ _
      (multiply_equivalent (multiplyF a c) oneF (multiplyF b d) oneF
        (multiplyData a c w y) ref (multiplyData b d x z) ref (multiply_fast a c w y ha hc) hf
        (multiply_fast b d x z hb hd) hf (cross_to_diagonal _ _ _ _ hac) (cross_to_diagonal _ _ _ _ hbd))
      (GaussianNameRingLaws.multiply_one oneF ref hf))

theorem constant_product_sample (p x y : PTm n) :
    Γ ⊢[PRAAx] ap2 (multiplyF constantF constantF) p (multiplyData constantF constantF x y)
      ≐ GaussianFastValueCut.recode (qmul x y) :=
  (GaussianNameArithmetic.multiply_at constantF constantF x y p).eqTrans
    (GaussianNameArithmetic.recode_congr
      (GaussianRationalSyntheticDivision.qmul_congr (constant_at _ _) (constant_at _ _)))

theorem constant_inverse (x y ref : PTm n) (h : Γ ⊢[PRAAx] qmul x y ≐ qone) :
    Γ ⊢[PRAAx] crossEquivalent (multiplyF constantF constantF) oneF
      (multiplyData constantF constantF x y) ref := by
  let C := (Γ.map Fm.shift).map Fm.shift
  let x' := Syn.shift (Syn.shift x); let y' := Syn.shift (Syn.shift y); let r := Syn.shift (Syn.shift ref)
  apply GaussianNameEquivalence.transport_by_sample_eq (cross_refl oneF ref (one_fast ref))
  · simpa [C, x', y', r, Syn.shift] using ((constant_product_sample (Γ := C) (var 1) x' y').eqTrans
      ((GaussianNameArithmetic.recode_congr (show C ⊢[PRAAx] qmul x' y' ≐ qone by
          simpa [C,x',y',Fm.shift,Syn.shift] using h.shift.shift)).eqTrans
        (GaussianExponentialReference.recode_fixed _ GaussianRationalSyntheticDivision.qone_canonical))).eqTrans
      (one_at (var 1) r).eqSymm
  · exact .eqRefl _

def source (z R B a d : PTm n) : Fm PTm n :=
  GaussianGammaCanonicalExponent.source z R B ⋏ (le one a ⋏
    (le one d ⋏ GaussianGammaEulerHeadLower.poleGuard z B a d (two*R)))

def lambdaNumerator (R a : PTm n) : PTm n := pw a (succ (two*R))
def lambdaDenominator (R d : PTm n) : PTm n :=
  (pw d (succ (two*R))*Products.fact (two*R))*exponentialMajorant R
def headInverse (z R B : PTm n) : PTm n := reciprocal (GaussianGammaC7Name.head z R B)
def negExpF : PR 2 := GaussianRadiusExponentialName.nameF (negativeF exponentF)
def negExpData (z R B : PTm n) : PTm n :=
  GaussianRadiusExponentialName.data (numericalRadius R) (negativeData (exponentData z R B))
def inverseF : PR 2 := multiplyF constantF negExpF
def inverseData (z R B : PTm n) : PTm n := multiplyData constantF negExpF (headInverse z R B) (negExpData z R B)

ipra_subst source
ipra_subst lambdaNumerator
ipra_subst lambdaDenominator [Products.fact]
ipra_subst inverseData [headInverse, negExpData]

theorem lambda_positive (R a d : PTm n) (ha : Γ ⊢[PRAAx] le one a) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] le one (lambdaNumerator R a) ⋏ le one (lambdaDenominator R d) :=
  .andI (GaussianFactorBudget.power_positive _ _ ha)
    (positive_product _ _ (GaussianGammaEulerHeadLower.prefix_denominator_positive d (two*R) hd)
      (GaussianFactorBudget.power_positive _ _ (le_of_eq_add (d := two) (by ipra_ring))))

theorem negative_exponential_regular (z R B : PTm n) (h : Γ ⊢[PRAAx] GaussianGammaCanonicalExponent.source z R B) :
    Γ ⊢[PRAAx] pointCN negExpF (negExpData z R B) :=
  GaussianRadiusExponentialName.name_regular _ _ _
    (GaussianExponentialInverse.negative_input _ _ _ (exact_exponential_input z R B h))

theorem negative_exponential_bound (p z R B : PTm n) (h : Γ ⊢[PRAAx] GaussianGammaCanonicalExponent.source z R B) :
    Γ ⊢[PRAAx] bounded (ap2 negExpF p (negExpData z R B)) (exponentialMajorant R) one :=
  bound_congr (GaussianRadiusExponentialName.sample_at (negativeF exponentF) (numericalRadius R) p
      (negativeData (exponentData z R B))).eqSymm (.eqRefl _) (.eqRefl _)
    (GaussianPositiveExponentialMajorant.disk_bound _ (numericalRadius R) _
      (GaussianRadiusExponentialName.query_bound (negativeF exponentF) (numericalRadius R)
        (negativeData (exponentData z R B)) p
        (GaussianExponentialInverse.negative_input _ _ _ (exact_exponential_input z R B h))))

theorem inverse_regular (z R B : PTm n) (h : Γ ⊢[PRAAx] GaussianGammaCanonicalExponent.source z R B) :
    Γ ⊢[PRAAx] pointCN inverseF (inverseData z R B) :=
  multiply_fast _ _ _ _ (constant_regular _) (negative_exponential_regular z R B h)

theorem inverse_sample_bound (p z R B a d : PTm n) (h : Γ ⊢[PRAAx] source z R B a d) :
    Γ ⊢[PRAAx] bounded (ap2 inverseF p (inverseData z R B)) (lambdaDenominator R d) (lambdaNumerator R a) :=
  let U := headInverse z R B; let V := negExpData z R B
  let t := GaussianFastValueCut.exponent (GaussianNameArithmetic.multiplyModulus constantF negExpF U V) p
  let den := (lambda_positive R a d h.andE₂.andE₁ h.andE₂.andE₂.andE₁).andE₁
  bound_congr ((GaussianNameArithmetic.multiply_at constantF negExpF U V p).eqTrans
    (GaussianNameArithmetic.recode_congr (GaussianRationalSyntheticDivision.qmul_congr (constant_at t U) (.eqRefl _)))).eqSymm
    (.eqRefl _) (.eqRefl _)
    ((GaussianFastValueCut.recode_bound_iff _ _ _ den).iffMpr
      (bound_congr (.eqRefl _) (.eqRefl _) (by ipra_ring)
        (bounded_product _ _ _ _ _ _ den (le_refl _)
          (GaussianGammaEulerHeadLower.returned_inverse_bound z B a d (two*R)
            h.andE₁.andE₂.andE₁ h.andE₂.andE₁ h.andE₂.andE₂.andE₁ h.andE₂.andE₂.andE₂)
          (negative_exponential_bound t z R B h.andE₁))))

theorem inverse_disk (z R B a d : PTm n) (h : Γ ⊢[PRAAx] source z R B a d) :
    Γ ⊢[PRAAx] smallSamples inverseF (inverseData z R B) (lambdaDenominator R d) (lambdaNumerator R a) := by
  ipra_enter with [hs := h] using [subst_source]
  simpa only [smallSamples,Syn.shift,subst_inverseData,subst_lambdaNumerator,subst_lambdaDenominator] using
    inverse_sample_bound (var 0) (Syn.shift z) (Syn.shift R) (Syn.shift B) (Syn.shift a) (Syn.shift d) hs

theorem exponential_pair (z R B ref : PTm n) (h : Γ ⊢[PRAAx] GaussianGammaCanonicalExponent.source z R B) :
    Γ ⊢[PRAAx] crossEquivalent (multiplyF GaussianGammaCanonicalExponent.exponentialF negExpF) oneF
      (multiplyData GaussianGammaCanonicalExponent.exponentialF negExpF (GaussianGammaCanonicalExponent.exponentialData z R B)
        (negExpData z R B)) ref :=
  let T := numericalRadius R; let X := exponentData z R B
  let exact := exact_exponential_input z R B h; let neg := negative_exponential_regular z R B h
  cross_trans _ _ _ _ _ _
    (multiply_equivalent GaussianGammaCanonicalExponent.exponentialF GaussianGammaCanonicalExponent.exponentialF
      negExpF negExpF (GaussianGammaCanonicalExponent.exponentialData z R B)
      (GaussianRadiusExponentialName.data T X) (negExpData z R B) (negExpData z R B)
      (GaussianGammaCanonicalExponent.exponential_regular z R B h)
      (GaussianRadiusExponentialName.name_regular _ _ _ exact) neg neg
      (cross_to_diagonal _ _ _ _ (GaussianExponentialRadiusIndependence.same_input_cross exponentF (exponentRadius z R B) T X
        (GaussianGammaCanonicalExponent.exponential_input z R B h) exact))
      (diagonal_refl _ _))
    (cross_trans _ _ _ _ _ _ (GaussianExponentialInverse.exponential_inverse exponentF T X exact) (ones_equivalent X ref))

theorem inverse_product (z R B a d : PTm n) (h : Γ ⊢[PRAAx] source z R B a d) :
    Γ ⊢[PRAAx] crossEquivalent (multiplyF GaussianGammaC7Name.nameF inverseF) oneF
      (multiplyData GaussianGammaC7Name.nameF inverseF (GaussianGammaC7Name.data z R B) (inverseData z R B))
      (GaussianGammaC7Name.data z R B) :=
  inverse_pairs constantF GaussianGammaCanonicalExponent.exponentialF constantF negExpF
    (GaussianGammaC7Name.head z R B) (GaussianGammaCanonicalExponent.exponentialData z R B)
    (headInverse z R B) (negExpData z R B) (GaussianGammaC7Name.data z R B)
    (constant_regular _) (GaussianGammaCanonicalExponent.exponential_regular z R B h.andE₁)
    (constant_regular _) (negative_exponential_regular z R B h.andE₁)
    (constant_inverse _ _ _ (GaussianGammaEulerHeadLower.returned_inverse_identity z B a d (two*R)
      h.andE₁.andE₂.andE₁ h.andE₂.andE₁ h.andE₂.andE₂.andE₁ h.andE₂.andE₂.andE₂))
    (exponential_pair z R B _ h.andE₁)

def gammaHeight (z R B d : PTm n) : PTm n :=
  GaussianBoundedInverseApartness.height GaussianGammaC7Name.nameF inverseF
    (GaussianGammaC7Name.data z R B) (inverseData z R B) (lambdaDenominator R d)
def gammaF : PR 2 := GaussianNameReciprocal.nameF GaussianGammaC7Name.nameF
def gammaData (z R B d : PTm n) : PTm n := GaussianNameReciprocal.nameData (gammaHeight z R B d) (GaussianGammaC7Name.data z R B)

theorem original_gamma_inverse (z R B a d : PTm n) (h : Γ ⊢[PRAAx] source z R B a d) :
    Γ ⊢[PRAAx] GaussianNameReciprocal.input GaussianGammaC7Name.nameF (gammaHeight z R B d) (GaussianGammaC7Name.data z R B) ⋏
      crossEquivalent gammaF inverseF (gammaData z R B d) (inverseData z R B) :=
  let l := lambda_positive R a d h.andE₂.andE₁ h.andE₂.andE₂.andE₁
  GaussianBoundedInverseApartness.bounded_inverse_correct _ _ _ _ _ _
    l.andE₂ l.andE₁ (GaussianGammaC7Name.name_regular z R B h.andE₁)
    (inverse_regular z R B h.andE₁) (inverse_disk z R B a d h) (inverse_product z R B a d h)

theorem gamma_regular (z R B a d : PTm n) (h : Γ ⊢[PRAAx] source z R B a d) :
    Γ ⊢[PRAAx] pointCN gammaF (gammaData z R B d) :=
  let hi := (original_gamma_inverse z R B a d h).andE₁
  GaussianNameReciprocal.name_fast _ _ _ hi.andE₁ hi.andE₂

theorem gamma_product (z R B a d : PTm n) (h : Γ ⊢[PRAAx] source z R B a d) :
    Γ ⊢[PRAAx] crossEquivalent (multiplyF GaussianGammaC7Name.nameF gammaF) oneF
      (multiplyData GaussianGammaC7Name.nameF gammaF (GaussianGammaC7Name.data z R B) (gammaData z R B d))
      (GaussianGammaC7Name.data z R B) :=
  let hi := (original_gamma_inverse z R B a d h).andE₁
  GaussianNameReciprocal.product_one _ _ _ hi.andE₁ hi.andE₂

theorem actual_gamma_observation_bound (p z R B a d : PTm n) (h : Γ ⊢[PRAAx] source z R B a d) :
    Γ ⊢[PRAAx] bounded (ap2 gammaF p (gammaData z R B d))
      (lambdaDenominator R d*GaussianCoefficientNameBounds.unit p+two*lambdaNumerator R a)
      (lambdaNumerator R a*GaussianCoefficientNameBounds.unit p) :=
  bound_congr (GaussianRationalLinearProduct.add_sub_right (ap2 inverseF p (inverseData z R B))
      (ap2 gammaF p (gammaData z R B d)) (GaussianNameReciprocal.name_canonical _ _ _ _)) (.eqRefl _) (.eqRefl _)
    (GaussianRationalReciprocal.bounded_sum _ _ _ _ _ _
      (lambda_positive R a d h.andE₂.andE₁ h.andE₂.andE₂.andE₁).andE₁ (GaussianCoefficientNameBounds.unit_positive p)
      (inverse_sample_bound p z R B a d h)
      (GaussianNameEquivalence.diagonal_at _ _ _ _ p (cross_to_diagonal _ _ _ _ (original_gamma_inverse z R B a d h).andE₂)))

theorem actual_C13_lambda_positive_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 3
    (le one (var 1) ⟶ le one (var 2) ⟶
      le one (lambdaNumerator (var 0) (var 1)) ⋏ le one (lambdaDenominator (var 0) (var 2))) :=
  closeUniv 3 (.impI (.impI (lambda_positive _ _ _ Prf.hyp1 Prf.hyp0)))

theorem original_pole_free_gamma_inverse_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 5
    (source (var 0) (var 1) (var 2) (var 3) (var 4) ⟶
      GaussianNameReciprocal.input GaussianGammaC7Name.nameF (gammaHeight (var 0) (var 1) (var 2) (var 4))
        (GaussianGammaC7Name.data (var 0) (var 1) (var 2)) ⋏
      crossEquivalent gammaF inverseF (gammaData (var 0) (var 1) (var 2) (var 4)) (inverseData (var 0) (var 1) (var 2))) :=
  closeUniv 5 (.impI (original_gamma_inverse _ _ _ _ _ Prf.hyp0))

theorem original_pole_free_gamma_regular_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 5
    (source (var 0) (var 1) (var 2) (var 3) (var 4) ⟶ pointCN gammaF (gammaData (var 0) (var 1) (var 2) (var 4))) :=
  closeUniv 5 (.impI (gamma_regular _ _ _ _ _ Prf.hyp0))

theorem original_gamma_C14_bounded_inverse_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 5
    (source (var 0) (var 1) (var 2) (var 3) (var 4) ⟶
      pointCN inverseF (inverseData (var 0) (var 1) (var 2)) ⋏
        (smallSamples inverseF (inverseData (var 0) (var 1) (var 2))
          (lambdaDenominator (var 1) (var 4)) (lambdaNumerator (var 1) (var 3)) ⋏
        crossEquivalent (multiplyF GaussianGammaC7Name.nameF inverseF) oneF
          (multiplyData GaussianGammaC7Name.nameF inverseF (GaussianGammaC7Name.data (var 0) (var 1) (var 2))
            (inverseData (var 0) (var 1) (var 2))) (GaussianGammaC7Name.data (var 0) (var 1) (var 2)))) :=
  closeUniv 5 (.impI (.andI (inverse_regular _ _ _ Prf.hyp0.andE₁)
    (.andI (inverse_disk _ _ _ _ _ Prf.hyp0) (inverse_product _ _ _ _ _ Prf.hyp0))))

theorem original_pole_free_gamma_product_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 5
    (source (var 0) (var 1) (var 2) (var 3) (var 4) ⟶
      crossEquivalent (multiplyF GaussianGammaC7Name.nameF gammaF) oneF
        (multiplyData GaussianGammaC7Name.nameF gammaF (GaussianGammaC7Name.data (var 0) (var 1) (var 2))
          (gammaData (var 0) (var 1) (var 2) (var 4))) (GaussianGammaC7Name.data (var 0) (var 1) (var 2))) :=
  closeUniv 5 (.impI (gamma_product _ _ _ _ _ Prf.hyp0))

theorem original_pole_free_gamma_observation_bound_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 6
    (source (var 1) (var 2) (var 3) (var 4) (var 5) ⟶
      bounded (ap2 gammaF (var 0) (gammaData (var 1) (var 2) (var 3) (var 5)))
        (lambdaDenominator (var 2) (var 5)*GaussianCoefficientNameBounds.unit (var 0)+two*lambdaNumerator (var 2) (var 4))
        (lambdaNumerator (var 2) (var 4)*GaussianCoefficientNameBounds.unit (var 0))) :=
  closeUniv 6 (.impI (actual_gamma_observation_bound _ _ _ _ _ _ Prf.hyp0))

end LeanProofs.IPRA.Analysis.GaussianGammaReciprocalInverse
