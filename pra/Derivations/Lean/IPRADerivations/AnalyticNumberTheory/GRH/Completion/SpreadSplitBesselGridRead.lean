import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalGridCoefficient
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.GaussianFixedAxis
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselGridAxis
import IPRADerivations.Foundations.SumFlatten

/-! # Read the two unit phases as centered coordinates

Within a common middle block, multiplying a unit phase by (q−1)/q
gives the corresponding entry of the centered projector. Between
different blocks at least one axis is zero. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SumFlatten (decode)
open ComplexLogarithmRemainder (oneCode)
open GaussianEulerDecayRealSamples (fixed_axis_embedding)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalHorner (qmul ofGaussian)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianRationalSyntheticBounds (natCode)
open GaussianRationalSyntheticDivision (qmul_congr qsub_congr)
open RationalAlgebra (multiply_congr)
open RationalArgmin (rationalEq)
open RationalArithmetic (multiply)
open RationalCenteredFrame (center center_at grid_coefficient repeatedGrid repeatedGrid_same repeatedGrid_different)
open RationalDivision (reciprocal rationalEq_of_eq rationalEq_symm rationalEq_trans rationalEq_refl
  multiply_rationalEq_congr multiply_zero_left multiply_zero_right)
open RationalGaussianEmbedding (embed embed_equal embed_congr embed_one embed_zero scalarZero)
open RationalMatrixAlgebra (identityMat_diag identityMat_off)
open SpreadClassMass (unitPhase unit_hit unit_miss unit_real pred_pos)
open SpreadGramError (unitFraction)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {q p L R M Mp mq mp nq np u v a b c d X Y : PTm n}

theorem center_phase (hq : Γ ⊢[PRAAx] le two q) (ha : Γ ⊢[PRAAx] lt a q)
    (hc : Γ ⊢[PRAAx] lt c q) (h : Γ ⊢[PRAAx] rationalEq X (fstT (unitPhase q a c))) :
    Γ ⊢[PRAAx] embed (cell (center q) a c) ≐
      qmul (qmul (naturalPoint (pred q)) (ofGaussian oneCode q)) (embed X) := by
  have read := (embed_equal _ _ h).eqTrans (fixed_axis_embedding _ (unit_real q a c hq))
  refine (center_at (le_trans Common.one_le_two hq) ha hc).eqTrans ?_
  refine Prf.eqTrans ?_ (qmul_congr (.eqRefl _) read).eqSymm
  ipra_cases eq_or_ne a c as [hit,miss] with [ha,hc,hq]
  · have diag := (embed_congr (identityMat_diag _ _ _ ha hc hit)).eqTrans embed_one
    refine (qsub_congr diag (.eqRefl _)).eqTrans
      (Prf.eqTrans ?_ (qmul_congr (.eqRefl _) (unit_hit _ _ _ hq hit.eqSymm)).eqSymm)
    unfold naturalPoint
    ipra_gauss_eq with [Common.pos_of_two_le hq,le_trans Common.one_le_two hq]
  · have off := (embed_congr (identityMat_off _ _ _ ha hc miss)).eqTrans embed_zero
    have ne : _ ⊢[PRAAx] neg (c ≐ a) := .impI (miss.wk.impE Prf.hyp0.eqSymm)
    refine (qsub_congr off (.eqRefl _)).eqTrans
      (Prf.eqTrans ?_ (qmul_congr (.eqRefl _) (unit_miss q a c ne)).eqSymm)
    unfold naturalPoint unitFraction
    ipra_gauss_eq with [pred_pos hq,le_trans Common.one_le_two hq]

theorem grid_read
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (count : Γ ⊢[PRAAx] L ≐ R*(q*p))
    (hi : Γ ⊢[PRAAx] lt (mq*Mp+mp) M) (hj : Γ ⊢[PRAAx] lt (nq*Mp+np) M)
    (hmp : Γ ⊢[PRAAx] lt mp Mp) (hnp : Γ ⊢[PRAAx] lt np Mp)
    (hu : Γ ⊢[PRAAx] lt u R) (hv : Γ ⊢[PRAAx] lt v R)
    (ha : Γ ⊢[PRAAx] lt a q) (hb : Γ ⊢[PRAAx] lt b p)
    (hc : Γ ⊢[PRAAx] lt c q) (hd : Γ ⊢[PRAAx] lt d p)
    (first : Γ ⊢[PRAAx] gridAxis q X mq nq a c)
    (second : Γ ⊢[PRAAx] gridAxis p Y mp np b d) :
    Γ ⊢[PRAAx] rationalEq
      (multiply (multiply (natCode (pred q*pred p)) (reciprocal (natCode L))) (multiply X Y))
      (cell (repeatedGrid q p R M) ((mq*Mp+mp)*(R*(q*p))+(u*(q*p)+(a*p+b)))
        ((nq*Mp+np)*(R*(q*p))+(v*(q*p)+(c*p+d)))) := by
  ipra_cases eq_or_ne (mq*Mp+mp) (nq*Mp+np) as [same,diff] with
    [hq,hp,count,hi,hj,hmp,hnp,hu,hv,ha,hb,hc,hd,first,second]
  · have pos := Common.pos_of_one_le (le_trans (Common.one_le_succ mp) hmp)
    have i := decode (A := mq) pos hmp
    have j := decode (A := nq) pos hnp
    have eq := i.andE₁.eqSymm.eqTrans ((congrAp2 quoF same (.eqRefl Mp)).eqTrans j.andE₁)
    have ep := i.andE₂.eqSymm.eqTrans ((congrAp2 remF same (.eqRefl Mp)).eqTrans j.andE₂)
    have read := grid_coefficient (le_trans Common.one_le_two hq) (le_trans Common.one_le_two hp)
      (le_trans (Common.one_le_succ u) hu) count
      (center_phase hq ha hc (first.andE₂.impE eq)) (center_phase hp hb hd (second.andE₂.impE ep))
    exact rationalEq_trans read (rationalEq_symm (repeatedGrid_same hi hj hu hv ha hb hc hd same))
  · have row := repeatedGrid_different hi hj hu hv ha hb hc hd diff
    have zeroProduct : neg (mq*Mp+mp ≐ nq*Mp+np) :: Γ ⊢[PRAAx] multiply X Y ≐ scalarZero := by
      ipra_cases eq_or_ne mq nq as [hit,miss] with [diff,first,second]
      · have ne : _ ⊢[PRAAx] neg (mp ≐ np) := .impI (diff.wk.impE
          (congrAdd (congrMul hit.wk (.eqRefl Mp)) Prf.hyp0))
        exact (multiply_rationalEq_congr (rationalEq_refl X) (second.andE₁.impE ne)).eqTrans
          (multiply_zero_right _)
      · exact (multiply_rationalEq_congr (first.andE₁.impE miss) (rationalEq_refl Y)).eqTrans
          (multiply_zero_left _)
    exact rationalEq_of_eq ((multiply_congr (.eqRefl _) zeroProduct).eqTrans
      ((multiply_zero_right _).eqTrans row.eqSymm))

#print axioms center_phase
#print axioms grid_read

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
