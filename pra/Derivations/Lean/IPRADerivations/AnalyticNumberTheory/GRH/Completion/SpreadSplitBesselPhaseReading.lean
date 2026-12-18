import IPRADerivations.Analysis.RationalArithmetic.Embeddings.GaussianScaledProduct
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselCorrelationCount
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselPhaseProduct

/-! # Reading the Bessel autocorrelation over the rationals

All phases are on the real axis. Multiplication by q−1 clears
the phase denominator in the one-place convolution identity. -/

set_option autoImplicit false
set_option maxHeartbeats 280000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel.Rows

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open SpreadDualVolume (dimension upper subst_dimension)
open SpreadSingular (field subst_field)
open GaussianEulerDecayRealSamples (fixed_axis_embedding)
open GaussianRationalSyntheticBounds (natCode)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalHorner (subst_qmul)
open RationalAlgebra (multiply_congr)
open RationalArithmetic (multiply subst_multiply)
open RationalFiniteSum (sum)
open RationalGaussianEmbedding (embed subst_embed embed_multiply scaled_product)
open RationalGaussianRealPart (embedBody embed_sum)
open SpreadClassMass (pred_pos)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q r k f g : PTm n}

def phaseArg (q r k f g : PTm n) := pairT (pairT q f) (pairT (pairT r k) g)

ipra_subst phaseArg

def phaseTerm : PTm 2 :=
  let q := fstT (fstT (var 1))
  let f := sndT (fstT (var 1))
  let r := fstT (fstT (sndT (var 1)))
  let k := sndT (fstT (sndT (var 1)))
  let g := sndT (sndT (var 1))
  multiply (fstT (atRank q r k f (var 0)))
    (fstT (atRank q r k f (Tuple.move false q (dimension r k) f g (var 0))))

theorem phaseTerm_at (q r k f g i : PTm n) :
    Γ ⊢[PRAAx] inst2 phaseTerm i (phaseArg q r k f g) ≐
      multiply (fstT (atRank q r k f i)) (fstT (atRank q r k f (Tuple.move false q (dimension r k) f g i))) := by
  ipra_eval [phaseTerm,phaseArg,subst_atRank,subst_multiply,Tuple.subst_move,subst_dimension]

theorem embed_atRank (r k f i : PTm n) (hq : Γ ⊢[PRAAx] le two q) :
    Γ ⊢[PRAAx] embed (fstT (atRank q r k f i)) ≐ atRank q r k f i :=
  fixed_axis_embedding _ (rationalAt_fixed _ _ _ _ _ hq)

private theorem embed_phaseTerm (r k f g i : PTm n) (hq : Γ ⊢[PRAAx] le two q) :
    Γ ⊢[PRAAx] inst2 (embedBody phaseTerm) i (phaseArg q r k f g) ≐
      GaussianRationalHorner.qmul (atRank q r k f i) (atRank q r k f (Tuple.move false q (dimension r k) f g i)) := by
  simp only [embedBody,inst2,subst_embed]
  exact (RationalGaussianEmbedding.embed_congr (phaseTerm_at q r k f g i)).eqTrans
    ((embed_multiply _ _).eqTrans (qmul_congr (embed_atRank _ _ _ _ hq) (embed_atRank _ _ _ _ hq)))

theorem phaseTerm_products (r k f g : PTm n) (hq : Γ ⊢[PRAAx] le two q) :
    Γ ⊢[PRAAx] phaseProducts (embedBody phaseTerm) q r k f g (phaseArg q r k f g) := by
  unfold phaseProducts
  ipra_enter [_hi] with [hq] using [Tuple.subst_total,subst_dimension,subst_phaseArg,subst_qmul,
    subst_atRank,Tuple.subst_move]
  exact embed_phaseTerm _ _ _ _ _ hq

theorem phase_reading (e : Γ ⊢[PRAAx] field q (dimension r k))
    (hr : Γ ⊢[PRAAx] le one r) (hf : Γ ⊢[PRAAx] le one f)
    (hg : Γ ⊢[PRAAx] lt g (Tuple.total q (dimension r k) f)) :
    Γ ⊢[PRAAx] multiply (natCode (pred q)) (sum phaseTerm (Tuple.total q (dimension r k) f)
      (phaseArg q r k f g)) ≐ multiply (natCode (pw q (upper r k*f))) (fstT (atRank q r k f g)) := by
  apply scaled_product (pred_pos e.andE₁)
  exact (embed_sum _ _ _).eqTrans ((phase_product e hr hf hg (phaseTerm_products _ _ _ _ e.andE₁)).eqTrans
    (GaussianRationalNaturalScale.natScale_congr (.eqRefl _)
      (qmul_congr (.eqRefl _) (embed_atRank _ _ _ _ e.andE₁).eqSymm)))

#print axioms phase_reading

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel.Rows
