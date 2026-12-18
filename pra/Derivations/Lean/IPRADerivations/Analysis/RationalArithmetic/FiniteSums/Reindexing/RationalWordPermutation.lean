import IPRADerivations.Algebra.PolynomialWords.AddTranslations
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalRetraction

/-! # Reindexing by addition on a full interval of coefficient words -/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.Algebra.WordTranslations

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH (padd_lt padd_assoc padd_comm padd_neg padd_zero_right)
open LeanProofs.IPRA.Analysis.RationalPermutationSum (permutes of_embeddings)
open LeanProofs.IPRA.Combinatorics.FiniteRetraction (embeds)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N X : PTm n}

theorem forward_at (d : PTm 2) (j w Z : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (hX : Γ ⊢[PRAAx] lt X (pw p N)) :
    let v := pairT Z (pairT j (args p N w))
    let Y := inst2 (translate true d) X v
    Γ ⊢[PRAAx] lt Y (pw p N) ⋏ inst2 (translate false d) Y v ≐ X := by
  let a := inst2 d Z (pairT j w)
  have e := translate_at (Γ := Γ) true d p N j w Z X
  refine .andI (lt_congr e.eqSymm (.eqRefl _) (padd_lt p N X (minus p N a) hp)) ?_
  refine (congrInst2 _ e (.eqRefl _)).eqTrans ((translate_at _ _ _ _ _ _ _ _).eqTrans ?_)
  exact (padd_assoc p N hp X (minus p N a) a).eqTrans
    ((add_congr _ _ (.eqRefl _) ((padd_comm p N hp _ _).eqTrans (padd_neg p N hp a))).eqTrans
      (padd_zero_right p N hp hX))

theorem translate_permutes (d : PTm 2) (N j w Z : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] permutes (translate false d) (translate true d) (pw p N)
      (pairT Z (pairT j (args p N w))) := by
  refine of_embeddings (permutations d N j w Z hp) ?_
  unfold embeds
  ipra_enter [hX] with [hp] using [subst_args]
  exact forward_at _ _ _ _ hp hX

#print axioms forward_at
#print axioms translate_permutes

end LeanProofs.IPRA.Algebra.WordTranslations
