import IPRADerivations.Analysis.LinearAlgebra.Gram.Frobenius.GaussianPairingCaps

/-! # Cauchy–Schwarz with separate denominators for the two energies

At zero energy, test the squared difference with the pairing and the
other energy plus one. This avoids cancelling a zero scalar. Neither
numerator in the resulting scaled bound needs to be positive. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 19000

namespace LeanProofs.IPRA.Analysis.GaussianPairingRadius

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open GaussianPositiveCancellation (positive_cancel_left)
open GaussianPositiveRealArithmetic
  (positive positive_congr positive_add positive_multiply positive_natural positive_one)
open GaussianRationalConjugation (point point_add point_one)
open GaussianRationalFiniteSum (sum_canonical)
open GaussianRationalHorner (qmul qadd qzero)
open GaussianRationalMetric (qsub qsub_canonical)
open GaussianRationalNaturalScale (naturalPoint natural_point_mul)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalSyntheticDivision (qone qmul_congr qadd_congr qsub_congr)
open SpreadMatrixCompression (energy)
open SpreadPairingCaps (modulus_positive)
open SpreadPairingPositive (pairing_conj energy_real energy_positive)
open SpreadPairingSchwarz (schwarz gap_congr weighted_difference)
open SpreadProjectionPairing (pairing gap)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem at_zero (e p q : PTm n) :
    let r := qadd e qone
    Γ ⊢[PRAAx] qadd (gap (qmul (qmul q p) e) (qmul (qmul q r) p)
      (qmul (qmul r p) q) (qmul (qmul r r) qzero))
      (qmul r (qmul p q)) ≐ qsub (qmul e qzero) (qmul p q) := by
  dsimp only [gap]
  ipra_gauss_eq

private theorem zero_energy (X Y M N : PTm n) (h : Γ ⊢[PRAAx] energy Y M N ≐ qzero) :
    Γ ⊢[PRAAx] positive (qsub (qmul (energy X M N) (energy Y M N))
      (qmul (pairing X Y M N) (pairing Y X M N))) := by
  let e := energy X M N
  let p := pairing X Y M N
  let q := pairing Y X M N
  let r := qadd e qone
  have real : Γ ⊢[PRAAx] point r ≐ r :=
    (point_add e qone).eqTrans (qadd_congr (energy_real X M N) point_one)
  have pc := pairing_conj (Γ := Γ) X Y M N
  have diff := weighted_difference (Γ := Γ) p r X Y M N
  have d := positive_congr (gap_congr
    (qmul_congr (qmul_congr pc (.eqRefl _)) (.eqRefl _))
    (qmul_congr (qmul_congr pc (.eqRefl _)) (.eqRefl _))
    (qmul_congr (qmul_congr real (.eqRefl _)) (.eqRefl _))
    (qmul_congr (qmul_congr real (.eqRefl _)) h)) diff
  have extra := positive_multiply _ _ (positive_add _ _ (energy_positive (Γ := Γ) X M N) positive_one)
    (modulus_positive X Y M N)
  exact positive_congr ((at_zero e p q).eqTrans (qsub_congr (qmul_congr (.eqRefl _) h.eqSymm) (.eqRefl _)))
    (positive_add _ _ d extra)

theorem pairing_square (X Y M N : PTm n) :
    Γ ⊢[PRAAx] positive (qsub (qmul (energy X M N) (energy Y M N))
      (qmul (point (pairing X Y M N)) (pairing X Y M N))) := by
  have pc := (pairing_conj (Γ := Γ) X Y M N).eqSymm
  refine positive_congr (qsub_congr (.eqRefl _) ((qmul_commutative _ _).eqTrans
    (qmul_congr pc (.eqRefl _)))) ?_
  refine .orE (eq_or_ne (energy Y M N) qzero) ?_ ?_
  · ipra_branch hz
    exact zero_energy X Y M N hz
  · ipra_branch hn
    exact positive_cancel_left (sum_canonical _ _ _) (qsub_canonical _ _)
      (energy_positive Y M N) hn (schwarz X Y M N)

private theorem collect (a b u v e g w : PTm n) :
    Γ ⊢[PRAAx] qadd (qadd (qmul (qmul u v) (qsub (qmul e g) w))
      (qmul (qmul u e) (qsub b (qmul v g)))) (qmul b (qsub a (qmul u e))) ≐
      qsub (qmul a b) (qmul (qmul u v) w) := by
  ipra_gauss_eq

theorem scaled_caps (X Y M N a b u v : PTm n)
    (hx : Γ ⊢[PRAAx] positive (qsub (naturalPoint a) (qmul (naturalPoint u) (energy X M N))))
    (hy : Γ ⊢[PRAAx] positive (qsub (naturalPoint b) (qmul (naturalPoint v) (energy Y M N)))) :
    Γ ⊢[PRAAx] positive (qsub (naturalPoint (a*b)) (qmul (naturalPoint (u*v))
      (qmul (point (pairing X Y M N)) (pairing X Y M N)))) := by
  have pu := positive_natural (Γ := Γ) u
  have d := positive_multiply _ _ (positive_multiply _ _ pu (positive_natural v)) (pairing_square X Y M N)
  have i := positive_multiply _ _ (positive_multiply _ _ pu (energy_positive X M N)) hy
  have j := positive_multiply _ _ (positive_natural b) hx
  have total := positive_congr (collect _ _ _ _ _ _ _) (positive_add _ _ (positive_add _ _ d i) j)
  exact positive_congr (qsub_congr (natural_point_mul a b)
    (qmul_congr (natural_point_mul u v) (.eqRefl _))) total

#print axioms pairing_square
#print axioms scaled_caps

end LeanProofs.IPRA.Analysis.GaussianPairingRadius
