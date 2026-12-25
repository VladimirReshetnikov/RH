import IPRADerivations.Analysis.RationalArithmetic.Embeddings.GaussianIntegralResidue
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.NaturalAgreement

/-! # A Gaussian integer reading gives agreement on the real axis

A natural reading of an embedded rational need only give the correct
residue. The input rational may have a noncanonical code. -/

set_option autoImplicit false
set_option maxHeartbeats 920000
set_option maxRecDepth 8000

namespace LeanProofs.IPRA.Analysis.RationalPrimeDivisibility

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborIntegralResidue (holds subst_holds)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborScalar (residue)
open GaussianRationalSyntheticBounds (natCode natCode_congr)
open GaussianTranslatedNonconstant (recode recode_eq)
open RationalGaussianEmbedding (embed embed_canonical)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p k a r : PTm n}

theorem agrees_of_holds (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] holds (embed a) (pw p k) r) :
    Γ ⊢[PRAAx] agreesAt p k a (natCode r) := by
  let z := fstT (fstT (recode (embed a)))
  have e : Γ ⊢[PRAAx] pairRepresentative (pw p k) z ≐ residue (embed a) (pw p k) :=
    congrAdd (.eqRefl _) (congrMul
      ((monus_succ _ zero).eqTrans (congrPred (monus_zero _))) (.eqRefl _))
  have read := agree_congr (natCode_congr e) (.eqRefl _) (pair_agreement p k z hp)
  have signed := (recode_eq _ (embed_canonical a)).eqSymm.eqTrans h.andE₁
  have step := agrees_of_q_embed
    (q_agree_congr (.eqRefl _) signed.eqSymm (q_agree_embed hp read))
  exact agree_chain hp (reverse_agreement hp step) (natural_agreement hp h.andE₂)

theorem agrees_one_of_holds (hp : Γ ⊢[PRAAx] prime p) (h : Γ ⊢[PRAAx] holds (embed a) p r) :
    Γ ⊢[PRAAx] agreesAt p one a (natCode r) := by
  apply agrees_of_holds hp
  ipra_rw [Common.pw_one p] using [subst_holds]
  exact h

#print axioms agrees_of_holds
#print axioms agrees_one_of_holds

end LeanProofs.IPRA.Analysis.RationalPrimeDivisibility
