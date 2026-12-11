import IPRADerivations.Analysis.Polynomials.Coefficients.Norms.GaussianCoefficientNormEntries
import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.InductTactics
import IPRADerivations.Foundations.PowerTactics

/-! A geometric bound for actual rational Horner evaluation on an arbitrary disk. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianRationalHornerGeometricBound

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianCoefficientL1 (coefficientNorm qL1_congr)
open GaussianCoefficientNormEntries (coefficient_entry_bound l1_to_euclidean)
open GaussianRationalHorner (horner horner_zero horner_succ evaluate qadd qmul)
open GaussianRationalL1 (qL1 qL1_nonnegative)
open GaussianRationalMetric (bounded)
open GaussianRationalSyntheticBounds (natCode natCode_order natCode_congr natCode_add natCode_multiply
  natCode_nonnegative add_monotone)
open RationalArgmin (rationalLE rationalLE_congr transitive)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def growth (Z k : PTm n) : PTm n := pw (one+Z) k
ipra_subst growth

theorem growth_positive (Z k : PTm n) : Γ ⊢[PRAAx] le one (growth Z k) := by
  unfold growth
  ipra_pos

theorem growth_mono (Z i j : PTm n) (h : Γ ⊢[PRAAx] le i j) : Γ ⊢[PRAAx] le (growth Z i) (growth Z j) := by
  unfold growth
  ipra_pow_le with [h]

private theorem prefix_step (C z A Z k : PTm n)
    (hCoeff : Γ ⊢[PRAAx] rationalLE (qL1 (entry C k)) (natCode A))
    (hz : Γ ⊢[PRAAx] rationalLE (qL1 z) (natCode Z))
    (ih : Γ ⊢[PRAAx] rationalLE (qL1 (horner C z k)) (natCode (A*growth Z k))) :
    Γ ⊢[PRAAx] rationalLE (qL1 (horner C z (succ k))) (natCode (A*growth Z (succ k))) := by
  let w := horner C z k
  let M := A*growth Z k
  have product := transitive (GaussianRationalL1Algebra.qL1_multiply (Γ := Γ) w z)
    (RationalAlgebra.multiply_monotone₂ (qL1 w) (qL1 z) _ _ (qL1_nonnegative z)
      (natCode_nonnegative _) ih hz)
  have upper := transitive (GaussianRationalL1Algebra.qL1_add (Γ := Γ) (qmul w z) (entry C k))
    (add_monotone _ _ _ _ product hCoeff)
  have left := qL1_congr (horner_succ (Γ := Γ) C z k)
  have right := (RationalAlgebra.add_congr (natCode_multiply (Γ := Γ) M Z) (.eqRefl (natCode A))).eqTrans
    (natCode_add _ _)
  have paid : Γ ⊢[PRAAx] le (M*Z+A) (A*growth Z (succ k)) := by
    have pos := growth_positive (Γ := Γ) Z k
    have order : Γ ⊢[PRAAx] le A M := by ipra_le! with [pos] using [M]
    refine le_congr (.eqRefl _) ?_ (add_le_add₂ (le_refl (M*Z)) order)
    unfold M growth
    exact (show Γ ⊢[PRAAx] _ ≐ A*(pw (one+Z) k*(one+Z)) from by ipra_ring).eqTrans
      (congrMul (.eqRefl A) (pw_succ (one+Z) k).eqSymm)
  exact transitive (rationalLE_congr left.eqSymm right upper) (natCode_order _ _ paid)

private def prefixLaw (C z A Z k : PTm n) : Fm PTm n :=
  rationalLE (qL1 (horner C z k)) (natCode (A*growth Z k))
ipra_subst prefixLaw

/-- Every actual prefix is bounded by the original coefficient mass times the disk growth. -/
theorem prefix_bound (C z A Z k : PTm n) (hk : Γ ⊢[PRAAx] le k (length C))
    (hC : Γ ⊢[PRAAx] rationalLE (coefficientNorm C) (natCode A))
    (hz : Γ ⊢[PRAAx] rationalLE (qL1 z) (natCode Z)) :
    Γ ⊢[PRAAx] rationalLE (qL1 (horner C z k)) (natCode (A*growth Z k)) := by
  let sh (t : PTm n) := Syn.shift t
  let I := prefixLaw (sh C) (sh z) (sh A) (sh Z) (var 0)
  have hsC : Γ.map Fm.shift ⊢[PRAAx] rationalLE (coefficientNorm (sh C)) (natCode (sh A)) := by
    simpa [sh, Fm.shift, Syn.shift] using hC.shift
  have hsz : Γ.map Fm.shift ⊢[PRAAx] rationalLE (qL1 (sh z)) (natCode (sh Z)) := by
    simpa [sh, Fm.shift, Syn.shift] using hz.shift
  suffices result : Γ ⊢[PRAAx] I.subst (Syn.inst k) by simpa [I, prefixLaw, sh, Syn.subst_inst_shift] using result
  refine qfIndAtMost hk (le_QF _ _) ?_ ?_
  · simp only [I, sh, subst_prefixLaw, Syn.subst_inst_shift, Syn.inst_zero, Syn.subst_var]
    exact rationalLE_congr ((qL1_congr (horner_zero C z)).eqTrans GaussianRationalLinearProduct.qzero_norm).eqSymm
      (.eqRefl _) (natCode_order _ _ (zero_le _))
  · simp only [I, subst_prefixLaw, sh, subst_repl_shift, Syn.repl_zero, Syn.subst_var]
    ipra_enter [hi] using [Syn.shift]
    exact prefix_step _ _ _ _ _ (transitive (coefficient_entry_bound _ _ hi) hsC.wk.wk) hsz.wk.wk .hyp1

/-- The actual evaluation has the same geometric bound, in Euclidean norm. -/
theorem evaluation_bound (C z A Z : PTm n) (hC : Γ ⊢[PRAAx] rationalLE (coefficientNorm C) (natCode A))
    (hz : Γ ⊢[PRAAx] rationalLE (qL1 z) (natCode Z)) :
    Γ ⊢[PRAAx] bounded (evaluate C z) (A*growth Z (length C)) one :=
  l1_to_euclidean _ _ _ (le_refl one) (prefix_bound C z A Z _ (le_refl _) hC hz)

#print axioms evaluation_bound

end LeanProofs.IPRA.Analysis.GaussianRationalHornerGeometricBound
