import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexPrefix

/-! Enlarge the selected minor to the complete block matrix. Each
successive leading minor is tested before monic reduction, and the
same representative is used for every auxiliary diagonal entry. -/

set_option autoImplicit false
set_option maxHeartbeats 360000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianPolynomialDeterminant (determinant_length)
open RationalGaussianEmbedding (scalarOne)
open TerminalCrossScalar (rows reduced subst_rows)
open TerminalLocalRemainder (iterate)

variable {n : ℕ} {Γ : List (Fm PTm n)}

ipra_subst represents [RationalMonicScalarRemainderSpecialization.subst_scalarRows,
  GaussianRationalMonicReduction.subst_reducedRemainder,RationalMonicExactEmbeddingCap.subst_polynomial]

def extensions (A k d Z u : PTm n) : Fm PTm n := .all (lt (var 0) (Syn.shift u) ⟶
  multiplies (raw (Syn.shift A) (Syn.shift k+var 0) (Syn.shift d)) (Syn.shift Z)
    (raw (Syn.shift A) (Syn.shift k+succ (var 0)) (Syn.shift d)))

ipra_subst extensions [Syn.subst_shift,Syn.shift_subst,subst_multiplies,subst_raw]

private theorem enlarge_one (F m A k d U Z t j : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hz : Γ ⊢[PRAAx] length Z ≐ succ t)
    (hu : Γ ⊢[PRAAx] represents (rows F m) m U Z t)
    (e : Γ ⊢[PRAAx] multiplies (raw A (k+j) d) Z (raw A (k+succ j) d)) :
    Γ ⊢[PRAAx] paired (rows F m) (leading F m A k d (succ j)) (leading F m A k d j) U m := by
  have a : Γ ⊢[PRAAx] represents (rows F m) m (leading F m A k d j) (raw A (k+j) d) ((k+j)*d) :=
    reduced F m A (k+j) d hm
  have b : Γ ⊢[PRAAx] represents (rows F m) m (leading F m A k d (succ j))
      (raw A (k+succ j) d) ((k+succ j)*d) := reduced F m A (k+succ j) d hm
  exact paired_of_product _ _ _ _ _ _ _ _ _ _ _ hm (determinant_length _ _ _) hz (determinant_length _ _ _) a hu b e

theorem chain_of_extensions (F m A k d U Z t u : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hz : Γ ⊢[PRAAx] length Z ≐ succ t)
    (hu : Γ ⊢[PRAAx] represents (rows F m) m U Z t)
    (e : Γ ⊢[PRAAx] extensions A k d Z u) :
    Γ ⊢[PRAAx] chain F m A k d U u := by
  unfold chain
  ipra_enter [hj] with [hm,hz,hu] using [subst_length,subst_represents,subst_rows]
  exact enlarge_one _ _ _ _ _ _ _ _ _ hm hz hu (e.allOpen.wk.impE hj)

theorem enlargement (F m A k d U Z t l : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hk : Γ ⊢[PRAAx] le k l)
    (hz : Γ ⊢[PRAAx] length Z ≐ succ t) (hu : Γ ⊢[PRAAx] represents (rows F m) m U Z t)
    (e : Γ ⊢[PRAAx] extensions A k d Z (monus l k)) :
    Γ ⊢[PRAAx] paired (rows F m) (TerminalCrossScalar.scalar F m A l d) (TerminalCrossScalar.scalar F m A k d)
      (iterate (rows F m) U m scalarOne (monus l k)) m := by
  have h := extend_chain F m A k d U _ hm (chain_of_extensions _ _ _ _ _ _ _ _ _ hm hz hu e)
  unfold leading at h
  ipra_rw [(eq_add_of_le hk).eqSymm] at h using [subst_paired,TerminalLocalPair.subst_scalar]
  exact h

#print axioms chain_of_extensions
#print axioms enlargement

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit
