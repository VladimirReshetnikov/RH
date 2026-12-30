import IPRADerivations.Analysis.LinearAlgebra.Gram.Frobenius.GaussianScaledPairingCaps
import IPRADerivations.Analysis.LinearAlgebra.Gram.Frobenius.GaussianSquareReading
import IPRADerivations.Analysis.Inequalities.Weighted.WeightedCauchySchwarz
import IPRADerivations.Core.OrderCertificates

/-! # A rational radius for the pairing after a contraction

If Y has at most s/t times the Frobenius norm of U and the energies
of P and U are at most a/D and f/D, then the pairing of P and Y has
modulus at most s(a+f)/(2tD). The same proof works at s = 0 and for
zero energies. -/

set_option autoImplicit false
set_option maxHeartbeats 740000
set_option maxRecDepth 19000

namespace LeanProofs.IPRA.Analysis.GaussianPairingRadius

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open GaussianPositiveRealArithmetic (positive positive_congr positive_add positive_multiply positive_natural)
open GaussianRationalConjugation (point)
open GaussianRationalHorner (qmul qadd)
open GaussianRationalL1 (rawDen raw_den_positive raw_represents)
open GaussianRationalMetric (bounded bounded_of_cleared qsub)
open GaussianRationalNaturalScale (naturalPoint natural_point_mul)
open GaussianRationalSyntheticDivision (qsub_congr qmul_congr)
open GaussianSquareReading (box_of_positive_sub_represents)
open SpreadProjectionPairing (pairing)
open SpreadMatrixCompression (energy)
open WeightedCauchySchwarz (four_le_sq)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem distribute (D S T f e g : PTm n) :
    Γ ⊢[PRAAx] qadd (qmul S (qsub f (qmul D e)))
      (qmul D (qsub (qmul S e) (qmul T g))) ≐
        qsub (qmul S f) (qmul (qmul D T) g) := by
  ipra_gauss_eq

theorem transfer_cap (e g f D S T : PTm n)
    (h : Γ ⊢[PRAAx] positive (qsub (naturalPoint f) (qmul (naturalPoint D) e)))
    (cut : Γ ⊢[PRAAx] positive (qsub (qmul (naturalPoint S) e) (qmul (naturalPoint T) g))) :
    Γ ⊢[PRAAx] positive (qsub (naturalPoint (S*f)) (qmul (naturalPoint (D*T)) g)) := by
  have total := positive_add _ _ (positive_multiply _ _ (positive_natural S) h)
    (positive_multiply _ _ (positive_natural D) cut)
  exact positive_congr ((distribute _ _ _ _ _ _).eqTrans (qsub_congr (natural_point_mul S f)
    (qmul_congr (natural_point_mul D T) (.eqRefl _)))) total

theorem radius_of_product (p a f D s t : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (ht : Γ ⊢[PRAAx] le one t)
    (h : Γ ⊢[PRAAx] positive (qsub (naturalPoint (a*(s*s*f)))
      (qmul (naturalPoint (D*(D*(t*t)))) (qmul (point p) p)))) :
    Γ ⊢[PRAAx] bounded p (s*(a+f)) (two*t*D) := by
  have hd := raw_den_positive (Γ := Γ) p
  have cleared := box_of_positive_sub_represents hd (raw_represents p) h
  have am := four_le_sq (Γ := Γ) a f
  apply bounded_of_cleared _ _ _ _ _ hd
    (Common.one_le_mul _ _ (Common.one_le_two_mul t ht) hD) (raw_represents p)
  ipra_le 4 * sl cleared + 𝔞 (s*s*(rawDen p*rawDen p)) * sl am

theorem contracted_radius (P U Y C A B a f D s t : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (ht : Γ ⊢[PRAAx] le one t)
    (hp : Γ ⊢[PRAAx] positive (qsub (naturalPoint a) (qmul (naturalPoint D) (energy P C B))))
    (hu : Γ ⊢[PRAAx] positive (qsub (naturalPoint f) (qmul (naturalPoint D) (energy U C A))))
    (cut : Γ ⊢[PRAAx] positive (qsub (qmul (naturalPoint (s*s)) (energy U C A))
      (qmul (naturalPoint (t*t)) (energy Y C B)))) :
    Γ ⊢[PRAAx] bounded (pairing P Y C B) (s*(a+f)) (two*t*D) :=
  radius_of_product _ a f D s t hD ht
    (scaled_caps P Y C B a (s*s*f) D (D*(t*t)) hp (transfer_cap _ _ _ _ _ _ hu cut))

#print axioms transfer_cap
#print axioms radius_of_product
#print axioms contracted_radius

end LeanProofs.IPRA.Analysis.GaussianPairingRadius
