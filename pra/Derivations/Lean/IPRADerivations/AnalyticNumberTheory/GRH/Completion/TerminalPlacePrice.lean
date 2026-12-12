import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalPlaceReading
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalSignedHeight
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalUpperAddition

/-! Split the completion reading into one archimedean sample and a
cleared comparison of the signed arithmetic weights. The mesh pays
all logarithm additions, prime powers and finite-sampling errors. -/

set_option autoImplicit false
set_option maxHeartbeats 750000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalPlacePrice

open_ipra
open LeanProofs.IPRA.Analysis
open Products (fact)
open GammaEulerMesh (factorial_positive)
open GaussianCoefficientNameBounds (unit)
open GaussianNamedPositiveExponentialOrder (scalar_coordinate_distance)
open GaussianPositiveRationalLogarithm (sample source)
open GaussianRationalDistanceOrder (distance_congr distance_triangle_same distance_symmetric)
open GaussianRationalHorner (qadd)
open GaussianRationalMetric (distanceBounded)
open PolynomialBisection (zle_congr zle_scale)
open RationalArithmetic (add)
open RationalGaussianEmbedding (embed)
open RationalHarmonicIntervalProduct (finite_product_error)
open RationalIntegerNormalization (normalize normalize_preserves_value)
open RationalPrimeProductHeight (numeratorProduct denominatorProduct powerCaps)
open RationalValueBounds (crossLeft upper upper_congr upper_order_right upper_triangle_same
  upper_of_radius upper_mono_one order_of_upper_zero)
open TerminalPlaceLog (weight total support)
open TerminalPlaceReading (at_interval at_mesh)
open TerminalSignedHeight (clock reading)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def budget (D F : PTm n) (a w b : ZT n) :=
  zle (a*ZT.ofNat F+w*ZT.ofNat D) (b*ZT.ofNat F)

private theorem ordered (D F : PTm n) (a w b : ZT n)
    (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] le one F)
    (h : Γ ⊢[PRAAx] budget D F a w b) :
    let x := add (normalize a D) (normalize w F)
    let y := normalize b D
    Γ ⊢[PRAAx] le (crossLeft x y) (crossLeft y x) := by
  intro x y
  have sum := RationalRepresentations.represents_add _ _ _ _ _ _
    (normalize_preserves_value a D hD) (normalize_preserves_value w F hF)
  refine order_of_upper_zero (le_refl one)
    (RationalRepresentedUpper.from_signed x y _ _ _ _ _ _ (Common.one_le_mul _ _ hD hF) hD
      sum (normalize_preserves_value _ _ hD) ?_)
  refine zle_congr ?_ ?_ (zle_scale D h)
  all_goals
    simp only [RationalRepresentedUpper.left,RationalRepresentedUpper.right,ZT.toZ_add,ZT.toZ_mul,
      ZT.toZ_ofNat]
    ipra_simps
    ring

theorem weighted (q D F M : PTm n) (a w b : ZT n)
    (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] le one F)
    (h : Γ ⊢[PRAAx] budget D F a w b)
    (arch : Γ ⊢[PRAAx] upper (fstT q) (normalize a D) two M) :
    Γ ⊢[PRAAx] upper (fstT (qadd q (embed (normalize w F)))) (normalize b D) two M := by
  let x := normalize w F
  have read : Γ ⊢[PRAAx] fstT (embed x) ≐ x :=
    (fst_pair _ _).eqTrans (RationalNormalForm.normalize_fixed_point x
      (RationalNormalForm.normalize_well_formed _ _ hF))
  have extra : Γ ⊢[PRAAx] upper (add (fstT q) x) (add (normalize a D) x) two M :=
    RationalUpperAddition.add_upper_order_right arch (le_refl _)
  have paid := upper_order_right _ _ _ _ _ extra (ordered D F a w b hD hF h)
  exact upper_congr ((fst_pair _ _).eqTrans
    (RationalAlgebra.add_congr (.eqRefl (fstT q)) read)).eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _) paid

def mesh (T C m D : PTm n) := (num 24+num 4*(m*total T C))*D

theorem split (T C m M L p U V : PTm n)
    (hM : Γ ⊢[PRAAx] le one M) (hp : Γ ⊢[PRAAx] le M (unit p))
    (h : Γ ⊢[PRAAx] support T C M L) (src : Γ ⊢[PRAAx] source U V) :
    let X := numeratorProduct (powerCaps T C m) C
    let Y := denominatorProduct (powerCaps T C m) C
    Γ ⊢[PRAAx] distanceBounded (sample p (U*X) (V*Y))
      (qadd (sample p U V) (embed (normalize (ZT.ofNat m*weight T C M L) (fact L))))
      (num 22+num 4*(m*total T C)) M := by
  intro X Y
  ipra_rcases at_interval T C m M L hM h as ⟨pair,terms⟩
  have full : Γ ⊢[PRAAx] source (U*X) (V*Y) := .andI
    (Common.one_le_mul _ _ src.andE₁ pair.andE₁) (Common.one_le_mul _ _ src.andE₂ pair.andE₂)
  have first := distance_triangle_same _ _ _ _ _ _ hM (at_mesh p _ _ M full hM hp)
    (finite_product_error U V X Y M src.andE₁ src.andE₂ pair.andE₁ pair.andE₂ hM)
  have last := GaussianNameArithmetic.sum_distance _ _ _ _ _ _ _ hM
    (distance_symmetric _ _ _ _ hM (at_mesh p U V M src hM hp)) terms
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (distance_triangle_same _ _ _ _ _ _ hM first last)

theorem read (T C S m U V D M L p : PTm n) (a b : ZT n)
    (hD : Γ ⊢[PRAAx] le one D) (hM : Γ ⊢[PRAAx] le (mesh T C m D) M)
    (hp : Γ ⊢[PRAAx] le M (unit (clock D p)))
    (h : Γ ⊢[PRAAx] support T C M L) (src : Γ ⊢[PRAAx] source U V)
    (arch : Γ ⊢[PRAAx] upper (fstT (sample (clock D p) (pw U S) (pw V S))) (normalize a D) two M)
    (finite : Γ ⊢[PRAAx] budget D (fact L) a (ZT.ofNat m*weight T C M L) (ZT.ofNat (m*S)*b)) :
    Γ ⊢[PRAAx] reading T C S m U V D p b := by
  have pos : Γ ⊢[PRAAx] le one M := le_trans (by ipra_pos using [mesh]) hM
  have powered : Γ ⊢[PRAAx] source (pw U S) (pw V S) :=
    .andI (pw_one_le src.andE₁ _) (pw_one_le src.andE₂ _)
  have first := upper_of_radius _ _ _ _ (scalar_coordinate_distance _ _ _ _ pos
    (split T C m M L _ _ _ pos hp h powered))
  have last := weighted _ _ _ _ _ _ _ hD (factorial_positive L) finite arch
  exact upper_mono_one pos (le_congr (by unfold mesh; ipra_ring) (.eqRefl _) hM)
    (upper_triangle_same pos first last)

#print axioms read

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalPlacePrice
