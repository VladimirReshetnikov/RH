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

def cost (q : PTm 1) : ZB :=
  let y := value (var 0 : PTm 2) (scalarAt q (var 1))
  ⟨y.neg,y.pos⟩

theorem cost_at (q : PTm 1) (p x : PTm n) :
    (cost q).val p x = -value p (scalarAt q x) := by
  change ZT.subst ![p,x] (-(value (var 0 : PTm 2) (scalarAt q (var 1)))) = _
  simp only [ZT.subst_neg,subst_value,subst_scalarAt,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]

def charges (q P : PTm 1) := column (cost q) P

theorem total (q P m : PTm 1) (p x : PTm n) (hm : Γ ⊢[PRAAx] le one (scalarAt m x)) :
    Γ ⊢[PRAAx] ZT.eq ((fees (charges q P) one m).val p x)
      (-(ZT.ofNat (scalarAt P x)*value p (scalarAt q x))) := by
  apply ZT.derive
  unfold charges
  rw [ZT.toZ_eq (Foundations.SignedColumnEntry.total _ _ _ _ _ hm),cost_at,
    ZT.toZ_mul,ZT.toZ_neg,ZT.toZ_neg,ZT.toZ_mul]
  ring

#print axioms cost_at
#print axioms total

end LeanProofs.IPRA.Analysis.RationalValuationColumn
