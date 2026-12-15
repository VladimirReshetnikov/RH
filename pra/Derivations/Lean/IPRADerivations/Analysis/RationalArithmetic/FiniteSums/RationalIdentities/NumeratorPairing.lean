import IPRADerivations.Analysis.RationalArithmetic.Distances.Scalar.RationalSupMetric
import IPRADerivations.Foundations.SignedSums
import IPRADerivations.Foundations.MasterCertificate
import IPRADerivations.Core.RewriteTactics

/-! # Pairing a row of rational numerators with a signed family -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.Analysis.RationalNumeratorPairing

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open RationalSupMetric (numeratorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def liftedRow (f : ZB) : ZB :=
  let a := numeratorOf (entry (fstT (var 1)) (var 0))
  let b := f.val (var 0) (sndT (var 1))
  ⟨a.pos*b.pos + a.neg*b.neg,a.pos*b.neg + a.neg*b.pos⟩

def liftedCoordinate (f : ZB) (N R x : PTm n) :=
  (liftedRow f).sum N (pairT R x)

theorem lifted_row_at (f : ZB) (R x i : PTm n) :
    Γ ⊢[PRAAx] ZT.eq ((liftedRow f).val i (pairT R x)) (numeratorOf (entry R i) * f.val i x) := by
  simp only [ZB.val]
  unfold inst2
  simp only [liftedRow,numeratorOf,ZB.val,PTm.subst_mul,PTm.subst_add,subst_fstT,subst_sndT,
    subst_entry,subst_inst2,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_rw [fst_pair,snd_pair] using [subst_entry,subst_inst2]
  exact .eqRefl _

#print axioms lifted_row_at

end LeanProofs.IPRA.Analysis.RationalNumeratorPairing
