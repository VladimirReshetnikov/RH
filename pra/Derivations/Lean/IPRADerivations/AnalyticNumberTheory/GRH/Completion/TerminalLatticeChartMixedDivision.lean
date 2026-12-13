import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeChartMixedGap
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeChartRound
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGeneratorMixed

/-! Mixed traces need only be integral at the current prime.
An integer observed after multiplication by a prime-to-p cofactor
therefore suffices. Division by that cofactor contracts the error. -/

set_option autoImplicit false
set_option maxHeartbeats 270000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeMixed

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open Primes (prime)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalDistanceOrder (distance_congr distance_triangle_same distance_symmetric)
open RationalGaussianEmbedding (embed embed_congr)
open RationalSupMetric (numeratorOf denominatorOf)
open RationalDeterminantPrimeIntegral (integral)
open RationalMatrixProductDeterminant (product product_cell product_cell_embedding)
open TerminalGeneratorCoefficients (small column)
open TerminalTraceRecovery (trace hankel)
open TerminalInverseColumn (read)
open TerminalLatticeChart (tracks)
variable {n : ℕ} {Γ : List (Fm PTm n)}

open GaussianRationalHorner (canonical qmul)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalReciprocal (bound_congr bounded_product_one_left)
open GaussianRationalRoundedPower (multiplication_difference)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReciprocalHorner (qmul_associative qmul_one_right)
open RationalGaussianEmbedding (embed_one)
open RationalIntegerNormalization (normalize normalize_integer)
open RationalNormalForm (normalize_well_formed)
open TerminalGeneratorMixed (factor unit divide)
open TerminalLatticeChart (nearInteger)
open private reduced from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeChartSpacing
open RationalDeterminantPrimeIntegral (integral_normalize)

def scaled (J z : PTm n) := qmul (embed (normalize (ZT.ofNat J) one)) z

ipra_subst scaled

theorem cancel (J z : PTm n) (hJ : Γ ⊢[PRAAx] le one J) (hz : Γ ⊢[PRAAx] canonical z) :
    Γ ⊢[PRAAx] qmul (factor J) (scaled J z) ≐ z := by
  have a := normalize_integer (ZT.ofNat J) (ZT.ofNat one) J hJ
    (ZT.derive (by simp only [ZT.toZ_mul,ZT.toZ_ofNat]; ipra_simps; ring))
  have b := normalize_integer (Γ := Γ) (ZT.ofNat one) (ZT.ofNat one) one (le_refl one)
    (ZT.derive (by simp only [ZT.toZ_mul,ZT.toZ_ofNat]; ipra_simps; ring))
  have e := (divide J (ZT.ofNat J) hJ).eqTrans ((embed_congr (a.eqTrans b.eqSymm)).eqTrans embed_one)
  exact (qmul_associative _ _ _).eqSymm.eqTrans ((qmul_congr e (.eqRefl _)).eqTrans
    ((qmul_commutative _ _).eqTrans (qmul_one_right _ hz)))

theorem from_signed (p z J R D : PTm n) (a : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (hJ : Γ ⊢[PRAAx] le one J)
    (hu : Γ ⊢[PRAAx] neg (dvd p J)) (hr : Γ ⊢[PRAAx] le J R)
    (hD : Γ ⊢[PRAAx] le one D) (hz : Γ ⊢[PRAAx] canonical z)
    (w : Γ ⊢[PRAAx] distanceBounded (scaled J z) (embed (normalize a one)) one D) :
    Γ ⊢[PRAAx] nearby p z R D := by
  have t := bounded_product_one_left hD (unit _ hJ) w
  have u := distance_congr (cancel _ _ hJ hz) (divide J a hJ) (one_mul one) (.eqRefl _)
    (bound_congr (multiplication_difference _ _ _).eqSymm (.eqRefl _) (.eqRefl _) t)
  refine .exI (normalize a J) ?_
  simpa [RationalDeterminantPrimeIntegral.subst_integral,one] using
    Prf.andI (normalize_well_formed a J hJ) (Prf.andI (integral_normalize p J a hp hJ hu)
      (Prf.andI (le_trans (reduced a J hJ) hr) u))

theorem from_integer (p z J R D : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hJ : Γ ⊢[PRAAx] le one J)
    (hu : Γ ⊢[PRAAx] neg (dvd p J)) (hr : Γ ⊢[PRAAx] le J R)
    (hD : Γ ⊢[PRAAx] le one D) (hz : Γ ⊢[PRAAx] canonical z)
    (w : Γ ⊢[PRAAx] nearInteger (scaled J z) D) :
    Γ ⊢[PRAAx] nearby p z R D := by
  unfold nearInteger at w
  ipra_obtain a := w with [hp,hJ,hu,hr,hD,hz] using [Fermat.subst_prime]
  exact from_signed _ _ _ _ _ ⟨fstT (var 0),sndT (var 0)⟩ hp hJ hu hr hD hz a

#print axioms from_integer

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeMixed
