import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistChoiceCount
import IPRADerivations.Analysis.Gamma.Names.Input.GaussianGammaObservationLower
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianRationalLowerOrder
import IPRADerivations.Core.InductTactics

/-! A primitive-recursive precision and height allowance for the native
Gamma floor in the detector. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaGammaFloor

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianBoundedInverseApartness (productError)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianGammaC9Bound (majorant)
open GaussianGammaObservationLower (observationLower original_gamma_lower majorant_positive)
open GaussianGammaReciprocalInverse (source gammaF gammaData)
open GaussianRationalHorner (qmul)
open GaussianRationalLowerBounds (lower lower_congr product_lower)
open GaussianRationalLowerOrder (lower_mono)
open GaussianRootSchedule (binaryLength binary_length_correct)
open TwistChoiceCount (gammaExponent)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def gammaSample (z R B d p : PTm n) : PTm n := ap2 gammaF p (gammaData z R B d)

def gammaClock (z R B d : PTm n) : PTm n :=
  binaryLength (two*productError gammaF GaussianGammaC7Name.nameF
    (gammaData z R B d) (GaussianGammaC7Name.data z R B))

/-- One clock chosen from the actual product error leaves at least half
the native Gamma lower bound at every later observation. -/
theorem gamma_sample_floor (z R B a d p : PTm n)
    (domain : Γ ⊢[PRAAx] source z R B a d)
    (clock : Γ ⊢[PRAAx] le (gammaClock z R B d) p) :
    Γ ⊢[PRAAx] lower (gammaSample z R B d p) one (two*majorant R) := by
  let K := productError gammaF GaussianGammaC7Name.nameF
    (gammaData z R B d) (GaussianGammaC7Name.data z R B)
  let U := unit p
  let M := majorant R
  have hU : Γ ⊢[PRAAx] le one U := unit_positive p
  have hM : Γ ⊢[PRAAx] le one M := majorant_positive R domain.andE₁.andE₁
  have time : Γ ⊢[PRAAx] le (two*K) U :=
    le_trans (binary_length_correct (two*K)).andE₁ (pw_le_pw_exp Common.one_le_two clock)
  have hKU : Γ ⊢[PRAAx] le K U := by ipra_le! with [time]
  have split := natEq (eq_add_of_le hKU)
  have room : Γ ⊢[PRAAx] le U (two*monus U K) := by
    ipra_le sl time with -2*split
  have original : Γ ⊢[PRAAx] lower (gammaSample z R B d p) (monus U K) (U*M) := by
    exact lower_congr (.eqRefl _) (Common.mul_one_right _) (.eqRefl _) (original_gamma_lower p z R B a d domain)
  exact lower_mono _ _ _ _ _ (by ipra_pos with [hU, hM]) (by ipra_pos with [hM])
    (le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_right M room)) original

/-- Enlarge the height parameter to pay Gamma and a lower bound for the
remaining Mellin scale. The reported rectangle height is still covered. -/
def floorHeight (height R D : PTm n) : PTm n := height+binaryLength (two*majorant R*D)

theorem gamma_exponent_pays (height R D : PTm n) :
    Γ ⊢[PRAAx] le (two*majorant R*D) (pw two (gammaExponent (floorHeight height R D))) := by
  let budget := two*majorant R*D
  let L := binaryLength budget
  let H := floorHeight height R D
  apply le_trans (binary_length_correct budget).andE₁
  apply pw_le_pw_exp Common.one_le_two
  apply le_trans (show Γ ⊢[PRAAx] le L H from le_add_left L height)
  ipra_cases (zero_or_succ (Γ := Γ) H) as [isZero, positive]
  · exact le_congr isZero.eqSymm (.eqRefl _) (zero_le _)
  · have hH := Common.one_le_of_pos positive
    have sq : _ ⊢[PRAAx] le H (H*H) :=
      le_congr (one_mul H) (.eqRefl _) (mul_le_mul_right H hH)
    exact le_trans sq (by ipra_le! using [gammaExponent])

theorem scaled_gamma_floor (z R B a d p scale height D : PTm n)
    (domain : Γ ⊢[PRAAx] source z R B a d)
    (clock : Γ ⊢[PRAAx] le (gammaClock z R B d) p)
    (hD : Γ ⊢[PRAAx] le one D) (scaleFloor : Γ ⊢[PRAAx] lower scale one D) :
    Γ ⊢[PRAAx] lower (qmul (gammaSample z R B d p) scale) one
      (pw two (gammaExponent (floorHeight height R D))) := by
  let A := two*majorant R
  let G := pw two (gammaExponent (floorHeight height R D))
  have hM := majorant_positive R domain.andE₁.andE₁
  have hA : Γ ⊢[PRAAx] le one A := by ipra_pos with [hM] using [A]
  have low := lower_congr (.eqRefl _) (one_mul one) (.eqRefl _)
    (product_lower (gammaSample z R B d p) scale one A one D hA hD
      (gamma_sample_floor z R B a d p domain clock) scaleFloor)
  exact lower_mono _ _ _ _ _ (by ipra_pos with [hA,hD]) (by ipra_pos using [G])
    (le_congr (one_mul (A*D)).eqSymm (one_mul G).eqSymm (gamma_exponent_pays height R D)) low

#print axioms gamma_sample_floor
#print axioms gamma_exponent_pays
#print axioms scaled_gamma_floor

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaGammaFloor
