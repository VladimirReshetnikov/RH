import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullKroneckerFilling
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMonomialTrace

/-! A place occupies L digit positions. Its ordinary degree j is
multiplied by p^J b^(sL). This evaluates the complete nested product
of the retained trace without changing its within-place indexing. -/

set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Combinatorics.BinomialTheorem (congrPw)
open HeckeColengthResidueUnitSearch (coordinateVector)
open TerminalFillingKronecker (weightedCounts)
open TerminalFillingTraceLabelCounts (traceHeightSum degreeCounts weighted_degree_of_supported_filling)
open SourceCoefficientReductionPivotLayout (columnsLabelRange)
open SourceCoefficientReductionPivotDigits (trace_labels_bound_of_columns)
open TerminalFillingSupportTrace (coefficientSupported)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem kronecker_block_at (p J b s L i : PTm n) :
    Γ ⊢[PRAAx] inst2 kroneckerBody i (pairT (kroneckerWeight p J b (s*L)) b) ≐
      kroneckerWeight p J b (s*L+i) := by
  have read := kronecker_weight_at (Γ := Γ) (kroneckerWeight p J b (s*L)) one b i
  unfold kroneckerWeight at read ⊢
  ipra_rw [pw_one] at read using [subst_inst2]
  ipra_rw [read,pw_add]
  ipra_ring

theorem kronecker_block_lt (p J b Q s L j : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (hb : Γ ⊢[PRAAx] le one b)
    (hs : Γ ⊢[PRAAx] lt s Q) (hj : Γ ⊢[PRAAx] lt j (pw b L)) :
    Γ ⊢[PRAAx] lt (kroneckerWeight p J b (s*L) * j) (pw p J * pw b (Q*L)) := by
  have step := Order.mul_lt_mul_left (pw_one_le hb (s*L)) hj
  have scale := (pw_add (Γ := Γ) b (s*L) L).eqSymm.eqTrans
    (congrPw (.eqRefl _) (succ_mul s L).eqSymm)
  have low := lt_of_lt_of_le (lt_congr (.eqRefl _) scale step)
    (pw_le_pw_exp hb (mul_le_mul_right L hs))
  exact lt_congr (mul_assoc _ _ _).eqSymm (.eqRefl _) (Order.mul_lt_mul_left (pw_one_le hp J) low)

theorem kronecker_block_degree (b c L j : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hj : Γ ⊢[PRAAx] lt j (pw b L)) :
    Γ ⊢[PRAAx] weightedCounts kroneckerBody (degreeCounts b j L) (pairT c b) L ≐ c*j := by
  have h := degree_exponent c one b L j hb hj
  unfold kroneckerExponent at h
  ipra_rw [pw_one] at h using [TerminalFillingKronecker.subst_weightedCounts]
  exact h

theorem kronecker_block_trace (p D S H J Q s F d T L j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hs : Γ ⊢[PRAAx] lt s Q)
    (hD : Γ ⊢[PRAAx] le (pw p J * pw (succ T) (Q*L)) D)
    (support : Γ ⊢[PRAAx] coefficientSupported F (succ T) d j)
    (labels : Γ ⊢[PRAAx] columnsLabelRange F d L)
    (radix : Γ ⊢[PRAAx] le (traceHeightSum F d d) T) :
    let b := succ T
    let c := kroneckerWeight p J b (s*L)
    Γ ⊢[PRAAx] traceLabelProduct kroneckerBody p D S H F b d j (pairT c b) ≐
      coordinateVector D (c*j) := by
  intro b c
  have hb := Common.one_le_succ (Γ := Γ) T
  have hj := supported_degree_lt F d T L j support labels radix
  have bound := lt_of_lt_of_le
    (kronecker_block_lt p J b Q s L j (le_trans Common.one_le_two hp.andE₁) hb hs hj) hD
  have read := (weighted_degree_of_supported_filling kroneckerBody F d j L T (pairT c b)
    support (trace_labels_bound_of_columns F b d j L labels) radix).eqSymm.eqTrans
      (kronecker_block_degree b c L j hb hj)
  exact (trace_label_product kroneckerBody p D S H F b d j (pairT c b) hp
    (lt_congr read.eqSymm (.eqRefl _) bound)).eqTrans (monomial_congr D read)

#print axioms kronecker_block_at
#print axioms kronecker_block_lt
#print axioms kronecker_block_degree
#print axioms kronecker_block_trace

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
