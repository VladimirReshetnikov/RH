import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleDetection
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGeneratorStage

/-! One strict lower bound defeats the local error at a single
sample. Binary length provides enough precision even when the
absolute error numerator vanishes. -/

set_option autoImplicit false
set_option maxHeartbeats 490000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric)
open GaussianRationalHorner (qzero evaluate)
open GaussianRationalLowerBounds (lower)
open GaussianRationalLowerOrder (lower_upper_order)
open GaussianRationalMetric (distanceBounded)
open GaussianReconstructionRoots (distance_zero_iff)
open GaussianScalarListedDiagonal (listBody)
open GaussianRootSchedule (binaryLength binary_length_correct)
open TerminalCrossProduct (term subst_term)
variable {n : ℕ} {Γ : List (Fm PTm n)}

def floorBits (K B : PTm n) := binaryLength (succ (K*B))

theorem separate (x y K B t : PTm n)
    (hb : Γ ⊢[PRAAx] le one B) (ht : Γ ⊢[PRAAx] lt (K*B) (unit t))
    (near : Γ ⊢[PRAAx] distanceBounded x y K (unit t))
    (low : Γ ⊢[PRAAx] lower y one B) :
    Γ ⊢[PRAAx] neg (x ≐ qzero) := by
  have hd := unit_positive (Γ := Γ) t
  have close := distance_symmetric x y K _ hd near
  refine .impI ?_
  have small := (distance_zero_iff y K _ hd.wk).iffMp
    (distance_congr (.eqRefl _) Prf.hyp0 (.eqRefl _) (.eqRefl _) close.wk)
  have bad := lower_upper_order _ _ _ _ _ hb.wk hd.wk low.wk small
  exact le_lt_absurd _ (le_congr (one_mul _) (.eqRefl _) bad) ht.wk

theorem at_index (T c b N k m Y K B i : PTm n)
    (hb : Γ ⊢[PRAAx] le one B) (hi : Γ ⊢[PRAAx] lt i m)
    (h : Γ ⊢[PRAAx] TerminalCrossEmbeddings.observations T c b N k m Y (floorBits K B) K)
    (low : Γ ⊢[PRAAx] lower (term T c b N k i) one B) :
    Γ ⊢[PRAAx] neg (entry Y i ≐ qzero) := by
  refine separate _ _ K _ (floorBits K B) hb (binary_length_correct (succ (K*B))).andE₁ ?_ low
  unfold TerminalCrossEmbeddings.observations at h
  ipra_specialize h at i as c₀ with [hi] using [subst_term,subst_unit,subst_inst2]
  simpa only [inst2,listBody,subst_entry,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one] using c₀

#print axioms separate
#print axioms at_index

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
