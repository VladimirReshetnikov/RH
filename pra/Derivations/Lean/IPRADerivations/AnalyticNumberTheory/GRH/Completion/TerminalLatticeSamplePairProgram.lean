import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSamplePairProjection
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSamplePairTranslate

/-! Generate the second packet program by applying the same
redirection list to every raw address. Both programs share the
same sample key. -/

set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalConjugation (point point_congr subst_point point_mul)
open GaussianRationalConjugationFiniteOperations (pointBody point_sum point_body_at)
open GaussianScalarColumnSelection (cell_congr)
open TerminalGeneratorProjection (approx subst_approx subst_target error transport multiply accumulate)
open TerminalThetaPolynomial (response support group)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open TerminalGeneratorTranslate (at_body)
open TerminalGeneratorCoordinate (projected rate term_at)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalMetric (distanceBounded)
open TerminalGeneratorCoordinate (subst_projected)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def mirrorAt (key D U : PTm n) :=
  mirror (fstT (fstT key)) D U (fstT (sndT key))
    (fstT (sndT (sndT key))) (sndT (sndT (sndT key)))

ipra_subst mirrorAt [subst_mirror]

def mirrorProgram (P : PTm 3) (θ δ : PTm 1) : PTm 3 :=
  let y := sndT (var 2)
  mirrorAt (inst1 θ y) (inst1 δ y) P

variable (P : PTm 3) (θ δ : PTm 1) (W D m i N G X y : PTm n)

theorem mirror_at (u j g : PTm n) (a : Γ ⊢[PRAAx] inst1 θ y ≐ sampleKey W m i N G X)
    (d : Γ ⊢[PRAAx] inst1 δ y ≐ D) :
    Γ ⊢[PRAAx] inst3 (mirrorProgram P θ δ) u j (pairT g y) ≐
      mirror W D (inst3 P u j (pairT g y)) N G X := by
  ipra_eval [inst3,mirrorProgram,subst_mirrorAt,subst_inst1]
  ipra_rw [a,d] using [subst_mirrorAt,subst_inst1,subst_mirror]
  ipra_eval [mirrorAt,sampleKey]

theorem program_distance (t j g c E B R : PTm n)
    (a : Γ ⊢[PRAAx] inst1 θ y ≐ sampleKey W m i N G X) (d : Γ ⊢[PRAAx] inst1 δ y ≐ D)
    (p : Γ ⊢[PRAAx] pairedPool W D m i E B R) (hR : Γ ⊢[PRAAx] le one R)
    (ht : Γ ⊢[PRAAx] lt t (N*c)) :
    Γ ⊢[PRAAx] distanceBounded
      (point (inst3 (packetProgram (mirrorProgram P θ δ) θ) t j (pairT g y)))
      (inst3 (packetProgram P θ) t j (pairT g y)) (rate E B G X) R := by
  have h := program_at (mirrorProgram P θ δ) θ W m i N G X y t j g a
  ipra_rw [mirror_at P θ δ W D m i N G X y (quo t N) j g a d] at h using [subst_projected,subst_selected]
  have pair := mirror_projection W D (inst3 P (quo t N) j (pairT g y))
    N G X m i E B R _ p hR (slot_lt ht)
  exact distance_congr (point_congr h.eqSymm) (program_at P θ W m i N G X y t j g a).eqSymm
    (.eqRefl _) (.eqRefl _) pair.andE₁

#print axioms mirror_at
#print axioms program_distance

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
