import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexFixedPackets
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexBoundedAddresses
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexMirrorPrefix

/-! Two coefficient addresses suffice for a table of coordinate
projections. The bounded decoder preserves both on every mesh. -/

set_option autoImplicit false
set_option maxHeartbeats 630000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BoundedReflection (eqb_cases)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (identity)
open LeanProofs.IPRA.Foundations.SequenceComposition (append length stores stores_append
  stores_self stores_right subst_stores)
open GaussianRationalFiberVandermonde (delta)
open GaussianRationalHorner (qzero)
open GaussianRationalMonicReduction (singleton singleton_length)
open GaussianRationalReciprocal (qone)
open RationalAddressMap (indexPool identity_lookup_valid)
open RationalArithmetic (select_zero select_one)
open RationalGaussianEmbedding (scalarZero scalarOne embed embed_zero embed_one)
open TerminalGeneratorProjection (subst_target)
open TerminalLatticeCyclic (scale_positive)

variable {n : ℕ} {Γ : List (Fm PTm n)} {W B L H k : PTm n}

def unitList : PTm n :=
  append (singleton (constantRow scalarZero one)) (singleton (constantRow scalarOne one))

def unitEntries (L : PTm n) :=
  stores L zero (singleton (constantRow scalarZero one)) ⋏
  stores L one (singleton (constantRow scalarOne one))

def unitLookup (W B : PTm n) :=
  evaluation W one zero (get B zero) ≐ qzero ⋏ evaluation W one zero (get B one) ≐ qone

ipra_subst unitLookup [subst_evaluation,subst_get]

theorem unit_entries : Γ ⊢[PRAAx] unitEntries unitList := by
  refine .andI (stores_append _ (stores_self _)) ?_
  have right := stores_right (Γ := Γ) (singleton (constantRow scalarZero one))
    (singleton (constantRow scalarOne one))
  ipra_rw [singleton_length _] at right using [subst_stores]
  exact right

theorem unit_append (H : PTm n) (u : Γ ⊢[PRAAx] unitEntries L) :
    Γ ⊢[PRAAx] unitEntries (append L H) :=
  .andI (stores_append _ u.andE₁) (stores_append _ u.andE₂)

private theorem unit_at (F u q j : PTm n) (h : Γ ⊢[PRAAx] stores L j (singleton (constantRow q one))) :
    Γ ⊢[PRAAx] evaluation (pool F one L u) one zero j ≐ embed q := by
  have hit : Γ ⊢[PRAAx] get (pool F one L u) j ≐ samples F (polynomial L j) one u :=
    pool_at _ _ _ _ _
  unfold evaluation
  ipra_rw [hit,stored_polynomial h] using [subst_target,subst_samples]
  exact (unscaled _ _ _ _ zero (scale_positive _ _ _) (le_refl one)).eqTrans
    (constant_value _ _ _ (le_refl one))

theorem unit_lookup (F u : PTm n) (hk : Γ ⊢[PRAAx] le two k)
    (h : Γ ⊢[PRAAx] unitEntries L) :
    Γ ⊢[PRAAx] unitLookup (pool F one L u) (redirect (indexPool k) (identity k)) := by
  have h0 : Γ ⊢[PRAAx] lt zero k := le_trans Common.one_le_two hk
  have h1 : Γ ⊢[PRAAx] lt one k := hk
  exact .andI ((evaluation_congr _ _ _ (identity_lookup_valid h0)).eqTrans
    ((unit_at F u _ _ h.andE₁).eqTrans embed_zero))
    ((evaluation_congr _ _ _ (identity_lookup_valid h1)).eqTrans
      ((unit_at F u _ _ h.andE₂).eqTrans embed_one))

theorem unit_delta (i j : PTm n) (h : Γ ⊢[PRAAx] unitLookup W B) :
    Γ ⊢[PRAAx] evaluation W one zero (get B (eqb i j)) ≐ delta i j := by
  refine .orE (eqb_cases i j) ?_ ?_
  · exact (evaluation_congr _ _ _ (get_congr B .hyp0)).eqTrans
      (h.andE₁.wk.eqTrans (select_zero _ _ _ Prf.hyp0).eqSymm)
  · exact (evaluation_congr _ _ _ (get_congr B .hyp0)).eqTrans
      (h.andE₂.wk.eqTrans (select_one _ _ _ Prf.hyp0).eqSymm)

#print axioms unit_entries
#print axioms unit_lookup
#print axioms unit_delta

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
