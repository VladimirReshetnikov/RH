import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullDegreeMarkFormula
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullDegreeMarkTransformVariable

/-! A weighted buffer may be constructed by adding and multiplying weighted
seeds. Only entries below the cutoff affect the final block sum. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 6200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.DegreeMark

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qmul)
open RationalGaussianEmbedding (embed)
open MinorSubst (orderCoefficient)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem order_of_entries (W A P Q N h d U w e : PTm n)
    (hw : Γ ⊢[PRAAx] rationalSupport W N d U) (ha : Γ ⊢[PRAAx] rationalSupport A N d U)
    (hp : Γ ⊢[PRAAx] weightedEntries W P N d U w) (hq : Γ ⊢[PRAAx] weightedEntries A Q N d U w)
    (he : Γ ⊢[PRAAx] lt e (cutoff d U)) :
    Γ ⊢[PRAAx] qmul (weight d U w e) (embed (orderCoefficient W A N e h)) ≐ orderTerm P Q N h e :=
  transform_coefficient _ _ _ _ _ _ _ _ _ _ _ hw (rational_power _ _ _ _ _ ha) hp
    (transform_power _ _ _ _ _ _ _ ha hq) he (le_refl _)

theorem block_of_entries (W A P Q N h d U J w : PTm n)
    (hw : Γ ⊢[PRAAx] rationalSupport W N d U) (ha : Γ ⊢[PRAAx] rationalSupport A N d U)
    (hp : Γ ⊢[PRAAx] weightedEntries W P N d U w) (hq : Γ ⊢[PRAAx] weightedEntries A Q N d U w)
    (hj : Γ ⊢[PRAAx] le J (pw (succ d) U)) :
    Γ ⊢[PRAAx] evaluatedBlock W A N h d U J w ≐ block P Q N h d U J := by
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hi] with [hw,ha,hp,hq,hj] using [subst_blockData,subst_transform,
    subst_weightedEntries,subst_rationalSupport,pw,subst_ap2]
  have he := read_below _ _ _ (lt_of_lt_of_le hi hj)
  refine (block_at _ _ _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (block_at _ _ _ _ _ _ _).eqSymm)
  exact (transform_order _ _ _ _ _ _ _ _ hw ha he).eqSymm.eqTrans
    (order_of_entries _ _ _ _ _ _ _ _ _ _ hw ha hp hq he)

theorem part_of_entries {Δ : List (Fm PTm 1)} (W A P Q N h d U J w : PTm 1)
    (hw : Δ ⊢[PRAAx] rationalSupport W N d U) (ha : Δ ⊢[PRAAx] rationalSupport A N d U)
    (hp : Δ ⊢[PRAAx] weightedEntries W P N d U w) (hq : Δ ⊢[PRAAx] weightedEntries A Q N d U w)
    (hj : Δ ⊢[PRAAx] le J (pw (succ d) U)) :
    Δ ⊢[PRAAx] markedPart W A N h d U J w ≐ block P Q N h d U J :=
  (marked_part_block _ _ _ _ _ _ _ _ hw ha hj).eqTrans
    (block_of_entries _ _ _ _ _ _ _ _ _ _ hw ha hp hq hj)

#print axioms order_of_entries
#print axioms block_of_entries
#print axioms part_of_entries

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.DegreeMark
