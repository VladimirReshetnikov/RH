import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPairingSchwarz

/-! Cauchy–Schwarz with natural caps on the two energies. If the
energy of X is at most a and the energy of Y is at most b, with b
positive, then the product of the two orientations of the pairing is
at most a b. The scalar in the squared difference is the cap b
itself, so the remaining factor is a positive natural number, removed
by its reciprocal. No case distinction on the energy of Y is made. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPairingCaps

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qmul qadd ofGaussian ofGaussian_represents ofGaussian_canonical
  canonical_unique represents_congr)
open GaussianRationalMetric (qsub)
open GaussianRationalNaturalScale (naturalPoint natural_point_mul natural_point_represents)
open GaussianRationalConjugation (point point_canonical point_represents)
open GaussianRationalReciprocal (re_conjugate im_conjugate)
open GaussianRootAlgebra (equal_of_values re_scale im_scale im_one)
open ComplexLogarithmRemainder (oneCode)
open GaussianPositiveRealArithmetic (positive positive_congr positive_add positive_multiply
  positive_natural positive_from_representation)
open GaussianRationalSyntheticDivision (qmul_congr qsub_congr)
open GaussianRationalPowerAlgebra (qmul_commutative)
open SpreadProjectionPairing (pairing gap)
open SpreadMatrixCompression (energy)
open SpreadPairingPositive (pairing_conj norm_positive)
open SpreadPairingSchwarz (gap_congr weighted_difference)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem natural_real (b : PTm n) : Γ ⊢[PRAAx] point (naturalPoint b) ≐ naturalPoint b := by
  have e := natural_point_represents (Γ := Γ) b
  refine canonical_unique _ _ _ one (point_canonical _) (ofGaussian_canonical _ _ (le_refl _))
    (le_refl _) (represents_congr (.eqRefl _) ?_ (.eqRefl _) (point_represents _ _ _ (le_refl _) e)) e
  apply equal_of_values <;> simp only [re_conjugate,im_conjugate,im_scale,im_one]
  ring

theorem fraction_positive (b : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] positive (ofGaussian oneCode b) :=
  positive_from_representation _ one b (ofGaussian_canonical _ _ hb) hb
    (ofGaussian_represents _ _ hb)

private theorem restore (b x y : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] qmul (ofGaussian oneCode b) (qmul (naturalPoint b) (qsub x y)) ≐ qsub x y := by
  unfold naturalPoint
  ipra_gauss_eq with [hb]

theorem cancel_natural (b x y : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (h : Γ ⊢[PRAAx] positive (qmul (naturalPoint b) (qsub x y))) :
    Γ ⊢[PRAAx] positive (qsub x y) :=
  positive_congr (restore b x y hb) (positive_multiply _ _ (fraction_positive b hb) h)

theorem modulus_positive (X Y M N : PTm n) :
    Γ ⊢[PRAAx] positive (qmul (pairing X Y M N) (pairing Y X M N)) :=
  positive_congr ((qmul_congr (.eqRefl _) (pairing_conj Y X M N)).eqTrans (qmul_commutative _ _))
    (norm_positive (pairing Y X M N))

private theorem collect (u v e f p q : PTm n) :
    Γ ⊢[PRAAx] qadd (qadd (gap (qmul (qmul u u) e) (qmul (qmul u q) p) (qmul (qmul p u) q)
        (qmul (qmul p q) f)) (qmul (qmul u u) (qsub v e))) (qmul (qmul p q) (qsub u f)) ≐
      qmul u (qsub (qmul v u) (qmul p q)) := by
  unfold gap
  ipra_gauss_eq

theorem schwarz_caps (X Y M N a b : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (hx : Γ ⊢[PRAAx] positive (qsub (naturalPoint a) (energy X M N)))
    (hy : Γ ⊢[PRAAx] positive (qsub (naturalPoint b) (energy Y M N))) :
    Γ ⊢[PRAAx] positive (qsub (naturalPoint (a*b))
      (qmul (pairing X Y M N) (pairing Y X M N))) := by
  have nr := natural_real (Γ := Γ) b
  have pc := pairing_conj (Γ := Γ) Y X M N
  have h := weighted_difference (Γ := Γ) (naturalPoint b) (pairing Y X M N) X Y M N
  have h1 := positive_congr (gap_congr
    (qmul_congr (qmul_congr nr (.eqRefl _)) (.eqRefl _))
    (qmul_congr (qmul_congr nr (.eqRefl _)) (.eqRefl _))
    (qmul_congr (qmul_congr pc (.eqRefl _)) (.eqRefl _))
    (qmul_congr (qmul_congr pc (.eqRefl _)) (.eqRefl _))) h
  have nn := positive_multiply _ _ (positive_natural (Γ := Γ) b) (positive_natural b)
  have i := positive_multiply _ _ nn hx
  have ii := positive_multiply _ _ (modulus_positive X Y M N) hy
  have s := positive_congr (collect _ _ _ _ _ _) (positive_add _ _ (positive_add _ _ h1 i) ii)
  exact positive_congr (qsub_congr (natural_point_mul a b) (.eqRefl _)) (cancel_natural b _ _ hb s)

#print axioms cancel_natural
#print axioms schwarz_caps

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPairingCaps
