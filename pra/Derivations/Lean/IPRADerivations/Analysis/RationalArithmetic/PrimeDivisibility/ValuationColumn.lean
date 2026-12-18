import IPRADerivations.Analysis.RationalArithmetic.Representations.RationalPrimeValuation
import IPRADerivations.Foundations.SignedColumnEntry

/-! # A column for the signed cost of a rational code

The column sum represents minus the valuation of the given scalar
times the common power. The column length is arbitrary and positive. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalValuationColumn

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.SignedColumnEntry (column)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open TerminalEmbeddingSource (fees)
open RationalPrimeValuation (value subst_value)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The code can depend on both the prime and the outer input. -/
def costAt (q : PTm 2) : ZB :=
  let y := value (var 0 : PTm 2) q
  ⟨y.neg,y.pos⟩

theorem costAt_val (q : PTm 2) (p x : PTm n) :
    (costAt q).val p x = -value p (inst2 q p x) := by
  change ZT.subst ![p,x] (-(value (var 0 : PTm 2) q)) = _
  simp only [inst2,ZT.subst_neg,subst_value,Syn.subst_var,Matrix.cons_val_zero]

def chargesAt (q : PTm 2) (P : PTm 1) := column (costAt q) P

theorem totalAt (q : PTm 2) (P m : PTm 1) (p x : PTm n)
    (hm : Γ ⊢[PRAAx] le one (scalarAt m x)) :
    Γ ⊢[PRAAx] ZT.eq ((fees (chargesAt q P) one m).val p x)
      (-(ZT.ofNat (scalarAt P x)*value p (inst2 q p x))) := by
  apply ZT.derive
  unfold chargesAt
  rw [ZT.toZ_eq (Foundations.SignedColumnEntry.total _ _ _ _ _ hm),costAt_val,
    ZT.toZ_mul,ZT.toZ_neg,ZT.toZ_neg,ZT.toZ_mul]
  ring

def cost (q : PTm 1) := costAt (Syn.shift q)
def charges (q P : PTm 1) := chargesAt (Syn.shift q) P

private theorem fixed (q : PTm 1) (p x : PTm n) : inst2 (Syn.shift q) p x = scalarAt q x := by
  rw [← TerminalGainPrice.at_shift]
  simp only [inst2,subst_scalarAt,Syn.subst_var,Matrix.cons_val_one,Matrix.cons_val_zero]

theorem cost_at (q : PTm 1) (p x : PTm n) :
    (cost q).val p x = -value p (scalarAt q x) := by
  rw [cost,costAt_val,fixed]

theorem total (q P m : PTm 1) (p x : PTm n) (hm : Γ ⊢[PRAAx] le one (scalarAt m x)) :
    Γ ⊢[PRAAx] ZT.eq ((fees (charges q P) one m).val p x)
      (-(ZT.ofNat (scalarAt P x)*value p (scalarAt q x))) := by
  simpa only [fixed,charges] using totalAt (Syn.shift q) P m p x hm

#print axioms totalAt
#print axioms cost_at
#print axioms total

end LeanProofs.IPRA.Analysis.RationalValuationColumn
