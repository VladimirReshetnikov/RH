import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSamplePairTest

/-! The projection error is linear in the scalar error once that
error is at most one. Increase the scalar denominator beforehand
by a factor depending only on the support sizes and magnitude
bound. This preserves the requested discrepancy exactly. -/

set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalConjugation (point point_congr)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalFiberVandermonde (table_lookup)
open SpreadColumnBasis (ambient ambient_at)
open SpreadGreedySequence (history subst_history)
open SpreadTranslateTuple (labels subst_labels)
open SpreadTranslateStack (stack width subst_stack subst_width)
open SpreadTranslatedTable (translate subst_translate)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open TerminalCrossStack (subst_adjust)
open TerminalGeneratorCoordinate (rate)
open TerminalGeneratorProjection (error)
open GaussianRationalDistanceOrder (distance_radius_mono)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def pairedPrecision (B G X R : PTm n) := succ (rate one B G X)*R

ipra_subst pairedPrecision [TerminalGeneratorCoordinate.subst_rate]

theorem paired_positive (B G X R : PTm n) (hR : Γ ⊢[PRAAx] le one R) :
    Γ ⊢[PRAAx] le one (pairedPrecision B G X R) :=
  le_congr (one_mul one) (.eqRefl _) (Common.mul_le_mul (Common.one_le_succ _) hR)

theorem unit_transfer (x y B G X R : PTm n)
    (hR : Γ ⊢[PRAAx] le one R)
    (p : Γ ⊢[PRAAx] distanceBounded x y (rate one B G X) (pairedPrecision B G X R)) :
    Γ ⊢[PRAAx] distanceBounded x y one R :=
  distance_radius_mono _ _ _ _ _ _ (paired_positive B G X R hR) hR
    (le_congr (.eqRefl _) (one_mul _).eqSymm (mul_le_mul_right R (le_succ_self _))) p

theorem unit_translates (P : PTm 3) (θ δ : PTm 1) (W D m i N G X y a c d B R : PTm n)
    (reader : Γ ⊢[PRAAx] inst1 θ y ≐ sampleKey W m i N G X) (table : Γ ⊢[PRAAx] inst1 δ y ≐ D)
    (p : Γ ⊢[PRAAx] pairedPool W D m i one B (pairedPrecision B G X R)) (hR : Γ ⊢[PRAAx] le one R) :
    Γ ⊢[PRAAx] translateFits (packetProgram P θ) (packetProgram (mirrorProgram P θ δ) θ)
      a (N*c) d y one R := by
  have den := paired_positive B G X R hR
  have all := translates_of_pool P θ δ W D m i N G X y a c d one B _ reader table p den
  unfold translateFits fits fitRow
  ipra_enter [hg] with [hR] using [subst_fits,subst_translate,subst_fitRow]
  have f := all.allOpen.wk.impE hg
  ipra_enter [ht,hj] with [hR,f] using [subst_fits,subst_translate,subst_adjust,
    TerminalGeneratorCoordinate.subst_rate,subst_pairedPrecision,subst_cell]
  exact unit_transfer _ _ _ _ _ _ hR (fit_at true f ht hj)

#print axioms paired_positive
#print axioms unit_transfer
#print axioms unit_translates

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
