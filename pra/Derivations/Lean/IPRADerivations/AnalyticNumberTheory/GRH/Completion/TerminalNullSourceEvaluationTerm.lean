import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullVectorJetNatural
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullVectorGridEvaluation

/-! At a natural argument each real filling coefficient can be reduced before multiplication. -/

set_option autoImplicit false
set_option maxHeartbeats 1190000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SourceEvaluation

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open Fermat (subst_prime)
open GaussianRationalSyntheticBounds (natCode natCode_congr subst_natCode natCode_multiply)
open RationalGaussianEmbedding (embed subst_embed embed_congr embed_multiply canonical_axis_roundtrip)
open GaussianRationalReciprocal (power subst_power)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open TerminalJetDivisibility (coefficient subst_coefficient)
open VectorJet (residue subst_residue)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem natural_power (z j : PTm n) :
    Γ ⊢[PRAAx] power (embed (natCode z)) j ≐ embed (natCode (pw z j)) := by
  ipra_induct j using [subst_embed,subst_natCode,subst_power,subst_ap2]
  · exact (GaussianRationalReciprocal.power_zero _).eqTrans
      (RationalGaussianEmbedding.embed_one.eqSymm.eqTrans (embed_congr (natCode_congr (pw_zero z).eqSymm)))
  · ipra_step [ih] using [subst_embed,subst_natCode,subst_power,subst_ap2]
    exact (GaussianRationalReciprocal.power_succ _ _).eqTrans
      ((qmul_congr ih (.eqRefl _)).eqTrans ((embed_multiply _ _).eqSymm.eqTrans
        (embed_congr ((natCode_multiply _ _).eqTrans (natCode_congr (pw_succ _ _).eqSymm)))))

theorem term (p k F r d z j c : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hc : Γ ⊢[PRAAx] c ≐ residue (pw p k) (fstT (coefficient F r d j))) :
    Γ ⊢[PRAAx] qAgrees p k (qmul (coefficient F r d j) (power (embed (natCode z)) j))
      (embed (natCode (c * pw z j))) := by
  have code := canonical_axis_roundtrip _ (filling_coefficient_canonical (Γ := Γ) F (succ d) r j)
    (realInteger_coefficient F (succ d) r j).andE₂
  refine q_agree_congr ((embed_multiply _ _).eqTrans (qmul_congr code (natural_power z j).eqSymm))
    (embed_congr (natCode_congr (congrMul hc.eqSymm (.eqRefl _)))) ?_
  exact q_agree_embed hp (VectorJet.multiply_natural _ hp (VectorJet.filling_residue p k F r d j hp))

#print axioms natural_power
#print axioms term

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SourceEvaluation
