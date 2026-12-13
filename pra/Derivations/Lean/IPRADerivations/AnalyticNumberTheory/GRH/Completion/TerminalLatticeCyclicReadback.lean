import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeCyclicAnnihilator

/-! The 2m samples already used by the original trace solver
give the full power table of the companion, including exponent
2m−1. Its recovered polynomial therefore annihilates that same
matrix. -/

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
open TerminalIndexedMatrix (lift subst_lift)
open TerminalIndexedCompanion (companion subst_companion)
open TerminalLatticeJoint (lift_walk demand subst_demand)
open TerminalLatticeMixed (coarse_at coarsePrecision coefficientPacket rootTests subst_coefficientPacket
  subst_rootTests subst_coarsePrecision lifted_trace traces_of_roots)
open TerminalLatticePolynomial (power subst_power annihilator)
open TerminalTraceRecovery (modulus trace subst_trace)
open TerminalTraceGenerator (powers subst_powers regular)
open TerminalCrossScalar (rows)
open TerminalGeneratorRank (certified denominator)
open TerminalGeneratorHankel (images)
open GaussianRationalSeparatedDeflation (separation)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open RationalGaussianEmbedding (embed subst_embed)
open SpreadMatrixTrace (trace_eq subst_tr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem readback (P B m C H Q L : PTm n)
    (hb : Γ ⊢[PRAAx] length B ≐ m) (hh : Γ ⊢[PRAAx] le one H) (hq : Γ ⊢[PRAAx] le one Q)
    (h : Γ ⊢[PRAAx] images B m H) (sep : Γ ⊢[PRAAx] separation B Q)
    (c : Γ ⊢[PRAAx] coefficientPacket P m C)
    (e : Γ ⊢[PRAAx] rootTests P B m (coarsePrecision m C H Q L)) :
    Γ ⊢[PRAAx] initial (op P m) m (powers B m) m := by
  unfold initial
  ipra_enter [hj] with [hb,hh,hq,h,sep,c,e] using [subst_coefficientPacket,subst_rootTests,
    subst_coarsePrecision,subst_op,subst_powers,subst_trace,subst_embed,subst_tr,subst_power]
  exact (coarse_at _ _ _ _ _ _ _ _ hb hh hq h sep c e hj).eqTrans
    ((lifted_trace _ _).eqSymm.eqTrans (trace_eq (lift_walk _ _ _)))

theorem certified_model (P B m C H Q L : PTm n)
    (hd : Γ ⊢[PRAAx] le (denominator m H Q) L)
    (hb : Γ ⊢[PRAAx] length B ≐ m) (hh : Γ ⊢[PRAAx] le one H) (hq : Γ ⊢[PRAAx] le one Q)
    (h : Γ ⊢[PRAAx] images B m H) (sep : Γ ⊢[PRAAx] separation B Q)
    (c : Γ ⊢[PRAAx] coefficientPacket P m C)
    (e : Γ ⊢[PRAAx] rootTests P B m (coarsePrecision m C H Q L)) :
    Γ ⊢[PRAAx] regular B m ⋏ initial (op P m) m (powers B m) m := by
  have a := traces_of_roots _ _ _ _ _ _ _ hb hh hq (le_trans (Common.one_le_succ _) hd) h sep c e
  exact .andI (certified _ _ _ _ _ hb hh hq h sep hd a.andE₂.andE₂.andE₂.andE₂.andE₂)
    (readback _ _ _ _ _ _ _ hb hh hq h sep c e)

theorem model_annihilator (P B m C H Q L : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hd : Γ ⊢[PRAAx] le (denominator m H Q) L)
    (hb : Γ ⊢[PRAAx] length B ≐ m) (hh : Γ ⊢[PRAAx] le one H) (hq : Γ ⊢[PRAAx] le one Q)
    (h : Γ ⊢[PRAAx] images B m H) (sep : Γ ⊢[PRAAx] separation B Q)
    (c : Γ ⊢[PRAAx] coefficientPacket P m C)
    (e : Γ ⊢[PRAAx] rootTests P B m (coarsePrecision m C H Q L)) :
    Γ ⊢[PRAAx] annihilator (rows (modulus (powers B m) m) m) (op P m) m m := by
  have t := certified_model _ _ _ _ _ _ _ hd hb hh hq h sep c e
  exact recovered_annihilator _ _ _ _ _ hm t.andE₁ (companion_power _ _ hm) t.andE₂

#print axioms readback
#print axioms certified_model
#print axioms model_annihilator

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeCyclic
