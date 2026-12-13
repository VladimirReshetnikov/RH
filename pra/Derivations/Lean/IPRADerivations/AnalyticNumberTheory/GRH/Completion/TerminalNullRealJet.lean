import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullRealScale
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalJetExponentialJet

/-! A rational jet using the stored real numerators is exactly the
Gaussian sum using the full filling polynomial coefficients. The
terms may have arbitrary rational series values and natural weights. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6800

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalNaturalScale (natScale subst_natScale)
open GaussianRationalFiniteSum (sum sum_congr_bounded termsEqual)
open RationalGaussianEmbedding (embed subst_embed)
open RationalGaussianRealPart (embed_sum embedBody)
open TerminalJetDivisibility (coefficient subst_coefficient coordinates coordinates_at)
open TerminalJetExponential (rationalBody rationalJet rational_body_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def gaussianJetBody (F d T : PTm 1) (c G : PTm 2) : PTm 2 :=
  qmul (natScale c (coefficient (inst1 F (var 1)) (inst1 d (var 1)) (inst1 T (var 1)) (var 0))) (embed G)

theorem gaussian_jet_at (F d T : PTm 1) (c G : PTm 2) (i y : PTm n) :
    inst2 (gaussianJetBody F d T c G) i y =
      qmul (natScale (inst2 c i y) (coefficient (inst1 F y) (inst1 d y) (inst1 T y) i))
        (embed (inst2 G i y)) := by
  simp only [gaussianJetBody,inst2,subst_qmul,subst_natScale,subst_embed,subst_coefficient,
    subst_inst1,Syn.subst_var,Matrix.cons_val_one,Matrix.cons_val_zero]

private theorem embed_body_at (b : PTm 2) (i y : PTm n) :
    inst2 (embedBody b) i y = embed (inst2 b i y) := by
  simp only [inst2,embedBody,subst_embed]

theorem embed_filling_jet (F d T : PTm 1) (c G : PTm 2) (m y : PTm n) :
    Γ ⊢[PRAAx] embed (rationalJet c G (coordinates false F d T) m y) ≐
      sum (gaussianJetBody F d T c G) m y := by
  refine (embed_sum _ m y).eqTrans (GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_)
  unfold termsEqual
  ipra_enter [hi]
  rw [embed_body_at,rational_body_at,coordinates_at,gaussian_jet_at]
  exact realInteger_term _ _ _ (realInteger_coefficient _ _ _ _) (filling_coefficient_canonical _ _ _ _)

#print axioms gaussian_jet_at
#print axioms embed_filling_jet

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
