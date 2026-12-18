import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitDualSweep
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselPureSlots
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselAverageTransport
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSplitUnipotentDirection

/-! # Bessel phases have zero mean on the pure subgroup

Read the row translated by a pure rank as a Fourier probe with
that rank's matrix as its constant term. A single unit direction
works for all these rows. -/

set_option autoImplicit false
set_option maxHeartbeats 460000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel.Rows

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open SpreadDualVolume (dimension upper subst_dimension)
open SpreadSingular (field tracePair subst_tracePair toGroup subst_toGroup)
open SpreadKrylov (args subst_args)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (qzero)
open LeanProofs.IPRA.Foundations.BoundedReflection (one_ne_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q r k f g i j : PTm n}

def atRank (q r k f i : PTm n) :=
  rationalAt q r k f (toGroup q (dimension r k) f i)

def phaseRow := probe (dualCode blockDigits)

def phaseData (q r k f g : PTm n) :=
  let N := dimension r k
  pairT (SpreadKrylov.args q N f (chainForm q r k f))
    (payload q N f (upper r k*f) (Tuple.code q N f g) (blockParams r k f))

ipra_subst atRank [subst_rationalAt,subst_toGroup,subst_dimension]
ipra_subst phaseData [SpreadKrylov.subst_args,subst_payload,subst_dimension,subst_chainForm,Tuple.subst_code,
  subst_blockParams,SpreadDualVolume.subst_upper]

theorem phaseRow_zero (g : PTm n) (e : Γ ⊢[PRAAx] field q (dimension r k))
    (hr : Γ ⊢[PRAAx] le one r) (hf : Γ ⊢[PRAAx] le one f) :
    Γ ⊢[PRAAx] sum phaseRow (pw q (upper r k*f)) (phaseData q r k f g) ≐ qzero := by
  refine dual_vanishes blockDigits q (dimension r k) f (upper r k*f) (upper r k*f) (chainForm q r k f) (Tuple.code q (dimension r k) f g) (blockParams r k f) (direction q r k f) e (direction_lt r k f e.andE₁) ?_
  have h := direction_phase k e.andE₁ hr hf
  exact .impI (one_ne_zero _ (h.wk.eqSymm.eqTrans .hyp0))

theorem phaseRow_at (e : Γ ⊢[PRAAx] field q (dimension r k))
    (hg : Γ ⊢[PRAAx] lt g (Tuple.total q (dimension r k) f))
    (a : Γ ⊢[PRAAx] pure q r k f g)
    (hi : Γ ⊢[PRAAx] lt i (pw q (upper r k*f))) :
    let j := pureIndex q r k f i
    Γ ⊢[PRAAx] inst2 phaseRow i (phaseData q r k f g) ≐
      atRank q r k f (Tuple.move false q (dimension r k) f g j) := by
  have h := pureIndex_spec e hi
  have b := h.andE₂.andE₁
  refine (dual_probe blockDigits q (dimension r k) f (upper r k*f) (chainForm q r k f) (Tuple.code q (dimension r k) f g) (blockParams r k f) i e.andE₁).eqTrans (Prf.eqTrans ?_
    (rationalAt_pure e (Tuple.move_lt false e.andE₁ hg h.andE₁) (pure_mul e.andE₁ hg h.andE₁ a b)).eqSymm)
  refine phase_congr _ (Prf.eqTrans ?_ (phase_mul e.andE₁ hg h.andE₁ a b).eqSymm)
  refine congrAp2 remF (congrAdd (phase_pair e.andE₁ hg a).eqSymm ?_) (.eqRefl _)
  exact SpreadSingular.pair_congr _ _ _ (.eqRefl _)
    (show Γ ⊢[PRAAx] Dilation.block q r k f i ≐ Dilation.block q r k f
      (pureSlot q r k f (pureIndex q r k f i)) by
      ipra_rw [h.andE₂.andE₂] using [Dilation.subst_block])

theorem phaseRow_initial (e : Γ ⊢[PRAAx] field q (dimension r k))
    (hi : Γ ⊢[PRAAx] lt i (pw q (upper r k*f))) :
    Γ ⊢[PRAAx] inst2 phaseRow i (phaseData q r k f zero) ≐ atRank q r k f (pureIndex q r k f i) := by
  refine (phaseRow_at e (Tuple.total_pos _ _ e.andE₁) (pure_zero _ _ _ e.andE₁) hi).eqTrans ?_
  ipra_rw [(Tuple.move_units e.andE₁ (pureIndex_spec e hi).andE₁).andE₁] using [subst_atRank]

#print axioms phaseRow_zero
#print axioms phaseRow_at
#print axioms phaseRow_initial

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel.Rows
