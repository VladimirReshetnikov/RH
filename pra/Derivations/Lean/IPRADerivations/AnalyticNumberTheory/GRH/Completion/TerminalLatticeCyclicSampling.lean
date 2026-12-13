import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeCyclicEncoding
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSourceAgreement

/-! Attach the arithmetic packet to the ordinary labelled root
samples. Only the comparison for the scaled element values remains.
The same labels and the same mesh recover both polynomial lists. -/

set_option autoImplicit false
set_option maxHeartbeats 410000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeCyclic

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table table_lookup)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open Primes (prime)
open SpreadCodedPAdicIntegrality (matIntegral matDivisible matDivisibleRow matDivisible_at
  matIntegral_rightMap subst_matIntegral subst_matDivisible qDivisible qDivisible_congr)
open SpreadMatrixTrace (same row read chain flip pre post assoc subst_same)
open RationalSupMetric (commonDenominator commonDenominator_one_le subst_commonDenominator)
open TerminalLatticeSource (integers subst_integers)
open TerminalLatticeBlocks (ascending subst_ascending)
open TerminalTraceRecovery (polynomial modulus signed)
open RationalGaussianEmbedding (embed)
open RationalIntegerNormalization (normalize)
open TerminalTraceGenerator (labels subst_labels powers subst_powers traces subst_traces regular subst_regular)
open TerminalTraceClock (comparison subst_comparison)
open TerminalTraceRecovery (at_polynomial)
open TerminalLatticeSource (observed observed_model)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem samples_at (F H m B U V R S i : PTm n)
    (int : Γ ⊢[PRAAx] integers F m) (hr : Γ ⊢[PRAAx] le one R)
    (reg : Γ ⊢[PRAAx] regular B m) (d : Γ ⊢[PRAAx] fstT U ≐ scale F H m)
    (h : Γ ⊢[PRAAx] comparison (labels B U m) V (packet F H m) m m R S)
    (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] embed (normalize (signed (traces B U m) i) (fstT U)) ≐
      reading (op (ascending F m) m) H m m i := by
  have hd := le_congr (.eqRefl _) d.eqSymm (scale_positive _ _ _)
  have a := TerminalTraceGenerator.element_moment B U V _ _ R S i hr hd h reg hi
  have e := (at_polynomial (powers B m) (traces B U m) (fstT U) m i reg hi).eqSymm.eqTrans a
  refine e.eqTrans (Prf.eqTrans ?_ (packet_at F H m i int hi))
  ipra_rw [d]

theorem samples_correct (F H m B U V R S : PTm n)
    (int : Γ ⊢[PRAAx] integers F m) (hr : Γ ⊢[PRAAx] le one R)
    (reg : Γ ⊢[PRAAx] regular B m) (d : Γ ⊢[PRAAx] fstT U ≐ scale F H m)
    (h : Γ ⊢[PRAAx] comparison (labels B U m) V (packet F H m) m m R S) :
    Γ ⊢[PRAAx] observes (op (ascending F m) m) H m m (traces B U m) (fstT U) := by
  unfold observes
  ipra_enter [hi] with [int,hr,reg,d,h] using [subst_integers,subst_regular,subst_scale,subst_comparison,
    subst_labels,subst_packet,subst_op,subst_ascending,subst_reading,subst_traces,signed,ZT.subst]
  exact samples_at _ _ _ _ _ _ _ _ _ int hr reg d h hi

theorem labelled_recovery (F H m u U V R S : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (int : Γ ⊢[PRAAx] integers F m)
    (rank : Γ ⊢[PRAAx] TerminalEulerRank.test F m)
    (hr : Γ ⊢[PRAAx] le one R) (d : Γ ⊢[PRAAx] fstT U ≐ scale F H m)
    (h : Γ ⊢[PRAAx] comparison (labels (observed F m u) U m) V (packet F H m) m m R S) :
    Γ ⊢[PRAAx] TerminalTraceGenerator.relation (observed F m u) m ≐ normalized F m ⋏
      TerminalTraceGenerator.element (observed F m u) m U ≐ normalized H m := by
  have a := observed_model _ _ u hm int rank
  have v := samples_correct _ _ _ _ _ _ _ _ int hr a.andE₁ d h
  exact .andI (literal_modulus _ _ _ a.andE₁ a.andE₂)
    (literal_element _ _ _ _ _ _ _ hm a.andE₁ (initial_prefix _ _ _ _ a.andE₂) v)

#print axioms samples_at
#print axioms samples_correct
#print axioms labelled_recovery

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeCyclic
