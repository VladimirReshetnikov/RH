import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullDegreeMarkXiBuffer

/-! For the actual xiTable, transform each coupling first and evaluate
the same sum of p-powers in Gaussian arithmetic. -/

set_option autoImplicit false
set_option maxHeartbeats 188000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.DegreeMark

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence sequence_decode)
open RationalGaussianEmbedding (embed subst_embed)
open RationalGaussianRealPart (embed_congr embedBody embed_sum)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalFiniteSum (sum subst_sum sum_multiply multiply_body_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem weighted_xi_at (p N A T J B m d U w k : PTm n)
    (ha : Γ ⊢[PRAAx] supportedFamily A N m d U) (ht : Γ ⊢[PRAAx] weightedFamily A T N m d U w)
    (hk : Γ ⊢[PRAAx] lt k (succ N)) (small : Γ ⊢[PRAAx] lt k (cutoff d U)) :
    Γ ⊢[PRAAx] weightedEntry (xiTable p N A J B m) d U w k ≐ entry (gaussianXi p N T J B m) k := by
  let x := pairT (xiData p N A J B) k
  have src := (embed_congr (xi_at p N A J B m k hk)).eqTrans (embed_sum xiBody m x)
  refine (qmul_congr (.eqRefl (weight d U w k)) src).eqTrans ?_
  refine (sum_multiply (embedBody xiBody) (weight d U w k) m (pairT (xiData p N A J B) k)).eqSymm.eqTrans
    (Prf.eqTrans ?_ (gaussian_xi_at p N T J B m k hk).eqSymm)
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hi] with [ha,ht,small] using [subst_pairT,subst_xiData,subst_weight,
    subst_supportedFamily,subst_weightedFamily,subst_cutoff]
  ipra_scope i sh Δ shifting [p,N,A,T,J,B,k,d,U,w]
  refine (multiply_body_at (embedBody xiBody) (weight d' U' w' k') i
    (pairT (xiData p' N' A' J' B') k')).eqTrans
    (Prf.eqTrans ?_ (gaussian_xi_body_at p' N' T' J' B' i k').eqSymm)
  have read (i x : PTm (n+1)) : inst2 (embedBody xiBody) i x = embed (inst2 xiBody i x) := by
    simp only [inst2,embedBody,subst_embed]
  rw [read]
  refine (qmul_congr (.eqRefl _) (embed_congr (xi_body_at p' N' A' J' B' i k'))).eqTrans ?_
  exact weighted_xi_term p' N' A' T' J' B' i k' d' U' w' (supported_family_at _ _ _ _ _ _ ha hi)
    (weighted_family_at _ _ _ _ _ _ _ _ ht hi) small

theorem weighted_xi (p N A T J B m d U w : PTm n)
    (ha : Γ ⊢[PRAAx] supportedFamily A N m d U) (ht : Γ ⊢[PRAAx] weightedFamily A T N m d U w) :
    Γ ⊢[PRAAx] weightedEntries (xiTable p N A J B m) (gaussianXi p N T J B m) N d U w := by
  unfold weightedEntries
  ipra_enter [hk,small] with [ha,ht] using [subst_weightedEntry,subst_entry,subst_xiTable,
    subst_gaussianXi,subst_supportedFamily,subst_weightedFamily,subst_cutoff]
  exact weighted_xi_at _ _ _ _ _ _ _ _ _ _ _ ha ht hk small

#print axioms weighted_xi_at
#print axioms weighted_xi

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.DegreeMark
