import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateAccountLibrary
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleCoefficient
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleLibrary

/-! A positive rational scalar stored in a constant row gives the required nonzero coefficient, even for an arbitrarily large denominator. -/

set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateAccount

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length entry_congr)
open GaussianDominantPairAlgebra (radiusPoint radius_represents radius_numerator_norm radius_bounded)
open GaussianEuclideanDistanceName (fraction)
open GaussianRationalMetric (bounded bounded_to_cleared)
open GaussianRationalHorner (qzero)
open GaussianRationalMonicReduction (singleton singleton_length singleton_lookup)
open GaussianRationalReciprocal (bound_congr)
open RationalGaussianEmbedding (embed embed_congr)
open RationalPolynomialBuffersGaussianEmbedding (pad_lookup pad_coefficient_after)
open TerminalLatticeSample (constantRow witness)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem read_fraction (a b : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] embed (fraction a b) ≐ radiusPoint a b :=
  (GaussianEulerDecayOrder.fraction_embedding a b hb).eqTrans
    (GaussianEulerDecayFactorBounds.fraction_is_radius_point a b hb)

theorem fraction_live (a b : PTm n) (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] neg (embed (fraction a b) ≐ qzero) := by
  ipra_enter [zeroEq] with [ha,hb]
  have e := (read_fraction a b hb).eqSymm.eqTrans zeroEq
  have z := bound_congr e.eqSymm (.eqRefl _) (.eqRefl _)
    (GaussianMonicResidualRadius.zero_bounded zero one (le_refl one))
  have cap := bounded_to_cleared _ _ _ _ _ hb (le_refl one) (radius_represents a b hb) z
  ipra_rw [radius_numerator_norm a] at cap
  exact lt_irrefl zero _ (by ipra_le! with [cap,Common.one_le_mul _ _ ha ha] using [lt])

theorem fraction_witness (a b m : PTm n)
    (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] witness (constantRow (fraction a b) m) m (pred m) := by
  let c := fraction a b
  have inside : Γ ⊢[PRAAx] lt (pred m) (pred m+length (singleton c)) := by
    ipra_rw [singleton_length c]
    ipra_le! using [lt]
  have last := (pad_lookup (singleton c) (pred m) _ inside).eqTrans
    ((pad_coefficient_after (singleton c) _ _ (le_refl (pred m))).eqTrans
      ((entry_congr (.eqRefl _) (monus_self _)).eqTrans (singleton_lookup c)))
  refine .andI (lt_congr (.eqRefl _) (RationalIntegerNormalization.positive_form hm).eqSymm
    (le_refl (succ (pred m)))) (.impI ?_)
  exact (fraction_live a b ha.wk hb.wk).impE ((embed_congr last.wk).eqSymm.eqTrans Prf.hyp0)

#print axioms read_fraction
#print axioms fraction_live
#print axioms fraction_witness

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateAccount
