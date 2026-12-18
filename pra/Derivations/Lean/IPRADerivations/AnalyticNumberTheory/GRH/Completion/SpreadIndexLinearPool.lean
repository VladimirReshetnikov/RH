import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexLinearPair

/-! # Degree-one sample tables are independent of the precision

The coordinates store the scaled constant coefficient. The scale
itself is chosen from the polynomial before observing any roots.
Consequently the entire pool has identical codes at every mesh. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 15000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (sequence_congr_bounded subst_length)
open GaussianRationalHorner (qmul evaluate)
open GaussianRationalSyntheticDivision (qmul_congr)
open RationalGaussianEmbedding (embed)
open RationalPolynomialGaussianEmbedding (read_one)
open TerminalCrossScalar (rows subst_rows)
open TerminalLatticeMixed (conjugateValue coordinates coordinate_at valueBody)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem linear_coordinate_value (c H z : PTm n) :
    Γ ⊢[PRAAx] conjugateValue c (rows H one) one z ≐ qmul (embed c) (embed (entry H zero)) := by
  refine qmul_congr (.eqRefl _) ?_
  change Γ ⊢[PRAAx] evaluate (TerminalLatticeMixed.polynomial (rows H one) one) z ≐ _
  ipra_rw [embedded_rows H one]
  exact read_one H z

theorem linear_coordinates (c H B A : PTm n) :
    Γ ⊢[PRAAx] coordinates c (rows H one) one B ≐ coordinates c (rows H one) one A := by
  apply sequence_congr_bounded
  ipra_enter [hi] using [subst_rows]
  ipra_scope i sh Δ shifting [c,H,B,A]
  have key (Y : PTm (n+1)) := (sequence_decode valueBody (x := pairT (pairT c' (rows H' one))
    (pairT one Y)) hi).eqSymm.eqTrans ((coordinate_at c' (rows H' one) one Y i hi).eqTrans
      (linear_coordinate_value c' H' _))
  exact (key B').eqTrans (key A').eqSymm

theorem linear_samples (F H u v : PTm n) :
    Γ ⊢[PRAAx] samples F H one u ≐ samples F H one v :=
  Common.congrPairT (.eqRefl _) (linear_coordinates _ _ _ _)

theorem linear_pool (F L u v : PTm n) :
    Γ ⊢[PRAAx] pool F one L u ≐ pool F one L v := by
  refine Common.congrPairT (.eqRefl _) (sequence_congr_bounded _ _ _ _ _ ?_)
  ipra_enter [hi] using [subst_length]
  ipra_scope i sh Δ shifting [F,L,u,v]
  have key (y : PTm (n+1)) : Δ ⊢[PRAAx]
      inst2 poolBody i (pairT (pairT F' one) (pairT y L')) ≐ samples F' (entry L' i) one y := by
    ipra_eval [poolBody]
  exact (key u').eqTrans ((linear_samples _ _ _ _).eqTrans (key v').eqSymm)

#print axioms linear_coordinate_value
#print axioms linear_coordinates
#print axioms linear_samples
#print axioms linear_pool

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
