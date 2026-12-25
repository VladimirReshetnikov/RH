import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.MaximalOrderRadicalSamples

/-! # The cyclic index from a radical multiplication table

The inclusion supplies the period and the ambient dimension. In degree
one the principal class already gives the index bound. -/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 3200000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory mem_or_iff of_derivation)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan (halfDegree half_degree)
open CyclotomicPowerColumn (tableEntry)
open RationalArgmin (subst_rationalEq)
open RationalMatrixAlgebra (matEq matMul)
open RationalRowObservation (subst_read)
open RationalStarAlgebraTraceForm (stdCol)

variable {M : PRAModel} {x : M.V} {p q : OrderProgram} {S P L N A B C r : PTm 1}

theorem PowerSamples.change_width {I h h' J H T : PTm 1}
    (s : PowerSamples M x p L I h J H T) (e : (h' ≐ h) ∈ theory M x) :
    PowerSamples M x p L I h' J H T := by
  intro Q hQ hT
  obtain ⟨a,R,W,prec,tests,agree⟩ := s Q hQ hT
  refine ⟨a,R,W,prec,tests,?_⟩
  intro j k hj hk
  have bound := ipra_fact [e,hk] => lt_congr (.eqRefl k) e hk
  ipra_derive [e,value := agree j k hj bound]
  ipra_rw [e] using [subst_rationalEq,subst_read]
  exact value

theorem CyclicInclusion.index_of_radical (c : CyclicInclusion M x p q S P (RationalFirstBlock.inclusion N (phi L)) N)
    (f : Separates M x p.enlarged.E (transportMatrix p p S) p.d N B C r)
    (orig : matEq (matMul S (RationalFirstBlock.inclusion N (phi L)) p.d p.d q.d)
      (RationalFirstBlock.inclusion N (phi L)) p.d q.d ∈ theory M x)
    (hL : le (succ two) L ∈ theory M x)
    (unit : matEq q.e (stdCol q.d zero) q.d one ∈ theory M x)
    (qdim : (q.d ≐ phi L) ∈ theory M x)
    (tab : ∀ i k, lt i p.d ∈ theory M x → lt k p.d ∈ theory M x →
      tableEntry N L A p.E p.d i k ∈ theory M x) :
    le N (maximalCyclicQuotient p q S P N).card ∈ theory M x := by
  rcases mem_or_iff.mp (of_derivation (M := M) (x := x) .nil (lt_or_le one N)) with large | small
  · have dim := ipra_fact [d := c.cyclic.dimension,qdim] => d.eqTrans (congrMul (.eqRefl N) qdim)
    have even : (p.d ≐ two * (N * halfDegree L)) ∈ theory M x := by
      ipra_derive [dim,hL]
      exact dim.eqTrans ((congrMul (.eqRefl N) (half_degree hL)).eqTrans (by ipra_ring))
    have count : le two (N * halfDegree L) ∈ theory M x := by
      ipra_derive [large,even,ord := c.cyclic.generator.source]
      have pos := le_congr (.eqRefl one) even ord.andE₂.andE₂.andE₂.andE₂
      have hh := OrderTactics.one_le_of_mul_right (OrderTactics.one_le_of_mul_right pos)
      exact le_trans large (le_congr (Common.mul_one_right N) (.eqRefl _) (mul_le_mul_left N hh))
    have samples := PowerSamples.of_radical (p := p) hL c.cyclic.positive dim tab
    exact c.index_of_samples f orig hL unit even count (samples.change_width qdim)
  · ipra_derive [small,ord := c.inclusion.source]
    exact le_trans small (ClassImage.card_pos (b := maximalCyclicQuotient p q S P N)
      (OrderProgram.enlarged_data (p := q) ord))

#print axioms PowerSamples.change_width
#print axioms CyclicInclusion.index_of_radical

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
