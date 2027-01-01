import IPRADerivations.Analysis.LinearAlgebra.Matrices.IntegerHankelConstantRecovery
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.GaussianSignedScalar
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSourceAgreement
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalTraceOne

/-! # The unit multiplier has a coefficient code independent of the grid

The mixed samples of the unit packet agree exactly with the power
samples. No additional precision is needed for either multiplier. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 34000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalTraceOne

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianSignedScalar (code_numerator code_denominator)
open IntegerHankel (signed target at_target subst_target)
open IntegerHankelGenerator (element powers traces subst_powers subst_traces)
open IntegerHankelRecovery (constantCode polynomial scaled scaled_integer scaled_at same_constant subst_recover)
open RationalIntegerNormalization (integerCode subst_integerCode normalize subst_normalize)
open RationalSupMetric (numeratorOf denominatorOf)
open TerminalLatticeCyclic (moments exact_moments same_readings)
open TerminalLatticeSource (integers observed observed_model)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem mul_by_one (a : ZT n) :
    Γ ⊢[PRAAx] ZT.eq a (numeratorOf (integerCode (ZT.ofNat one))*a) := by
  apply ZT.derive
  rw [ZT.toZ_mul,ZT.toZ_eq (code_numerator (Γ := Γ) (ZT.ofNat one)),ZT.toZ_ofNat]
  ipra_simps
  ring

theorem packet_recovery (A m : PTm n) :
    Γ ⊢[PRAAx] element A m (packet m) ≐ constantCode (powers A m) m (integerCode (ZT.ofNat one)) := by
  let q : PTm n := integerCode (ZT.ofNat one)
  have den : Γ ⊢[PRAAx] fstT (packet m) ≐ denominatorOf q :=
    (denominator m).eqTrans (code_denominator _).eqSymm
  have eq : Γ ⊢[PRAAx] target (traces A (packet m) m) (denominatorOf q) m ≐
      scaled (powers A m) m q := by
    unfold q
    ipra_table_ext [hi,hj] using [subst_traces,subst_packet,subst_powers,subst_integerCode,
      RationalSupMetric.subst_denominatorOf,ZT.subst_ofNat]
    ipra_scope [i,j] _ _ shifting [A,m]
    refine (at_target _ _ _ _ _ hi hj).eqTrans (Prf.eqTrans ?_ (scaled_at _ _ _ _ _ hi hj).eqSymm)
    unfold signed
    ipra_rw [sample A' m' i hi] using [subst_normalize]
    exact scaled_integer (mul_by_one (signed (powers A' m') i))
  unfold element polynomial constantCode
  ipra_rw [den,eq] using [subst_recover,subst_target]

theorem observed_packet (F m u : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (int : Γ ⊢[PRAAx] integers F m) (rank : Γ ⊢[PRAAx] TerminalEulerRank.test F m) :
    Γ ⊢[PRAAx] element (observed F m u) m (packet m) ≐
      constantCode (moments F m) m (integerCode (ZT.ofNat one)) :=
  (packet_recovery _ _).eqTrans (same_constant _
    (same_readings _ _ _ _ _ (observed_model F m u hm int rank).andE₂ (exact_moments F m int)))

#print axioms mul_by_one
#print axioms packet_recovery
#print axioms observed_packet

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalTraceOne
