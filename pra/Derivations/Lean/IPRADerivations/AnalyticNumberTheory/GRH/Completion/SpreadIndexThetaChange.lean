import IPRADerivations.Analysis.Polynomials.Products.RationalChangedFilling
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexThetaRows

/-! # Apply the selected change before filling each class

The right change is common to every class. This permits separate
local estimates for the changed Weyl coordinates and the rational
filling map, without moving the auxiliary columns. -/

set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 10200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalThetaRows

open_ipra
open LeanProofs.IPRA.Analysis
open Fermat (subst_prime)
open GaussianPolynomialDeterminantTerms (subst_cell)
open Primes (prime)
open RationalArithmetic (multiply subst_multiply)
open RationalConstantTranspose (linearRow subst_linear weighted_changed_row)
open RationalGraphColumns (changeTable subst_changeTable)
open RationalIntegralColumns (weightedTail weightedRow subst_weightedTail)
open RationalLocalInversion (scaleMat subst_scaleMat)
open RationalMatrixAlgebra (integralRect subst_integralRect)
open RationalWeightedLocal (subst_coefficients)
open TerminalThetaPolynomial (degree subst_degree)
open TerminalThetaProjection (classTable subst_classTable)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {p w v F P d c h N k G X B i t r l : PTm n}

def changedClasses (p v P d c N k G X B r l : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift c) ⟶
    weightedTail (Syn.shift p) (Syn.shift v)
      (changeTable (classTable (Syn.shift P) (Syn.shift d) (Syn.shift N) (Syn.shift k)
        (Syn.shift G) (Syn.shift X) (var 0)) (Syn.shift B) (Syn.shift N) (Syn.shift r)
        (Syn.shift l) (degree (Syn.shift d)))
      (Syn.shift N) zero (Syn.shift l) (degree (Syn.shift d)))

ipra_subst changedClasses [subst_weightedTail,subst_changeTable,subst_classTable,subst_degree,
  Syn.subst_shift,Syn.shift_subst]

theorem changed_class (h : Γ ⊢[PRAAx] changedClasses p v P d c N k G X B r l)
    (ht : Γ ⊢[PRAAx] lt t c) :
    Γ ⊢[PRAAx] weightedTail p v
      (changeTable (classTable P d N k G X t) B N r l (degree d)) N zero l (degree d) := by
  ipra_elim h at t with [ht] using [changedClasses,subst_weightedTail,subst_changeTable,
    subst_classTable,subst_degree]

theorem prefix_row (F P d N G X : PTm n) (hr : Γ ⊢[PRAAx] le r k)
    (hi : Γ ⊢[PRAAx] lt i (h*c)) :
    Γ ⊢[PRAAx] linearRow (polynomials F P d c h N k G X) F
      (classTable P d N k G X (quo i h)) (degree d) h N r i (rem i h) := by
  unfold linearRow
  ipra_enter [hj] with [hr,hi] using [subst_polynomials,subst_cell,subst_linear,
    subst_classTable,subst_degree]
  exact polynomials_at _ _ _ _ _ _ _ _ _ _ _ hi (lt_of_lt_of_le hj hr)

theorem changed_rows (hp : Γ ⊢[PRAAx] prime p) (hh : Γ ⊢[PRAAx] le one h)
    (hf : Γ ⊢[PRAAx] integralRect p (scaleMat w F h N) h N)
    (hr : Γ ⊢[PRAAx] le r k)
    (src : Γ ⊢[PRAAx] changedClasses p v P d c N k G X B r l) :
    Γ ⊢[PRAAx] weightedTail p (multiply w v)
      (changeTable (polynomials F P d c h N k G X) B (h*c) r l (width d)) (h*c) zero l (width d) := by
  unfold weightedTail weightedRow
  ipra_enter [hi,hj,_low] with [hp,hh,hf,hr,src] using [subst_prime,subst_integralRect,subst_scaleMat,
    subst_changedClasses,subst_multiply,subst_coefficients,subst_changeTable,subst_cell,
    subst_polynomials,subst_width]
  ipra_scope [i,j] sh Δ
  have pos := Common.pos_of_one_le hh
  have col := changed_class src (Division.quo_lt_of_lt_mul pos hi)
  exact weighted_changed_row hp hf hi (div_mod_at (x := i) pos).andE₂ hj
    (prefix_row _ _ _ _ _ _ hr hi) col

#print axioms changed_rows

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalThetaRows
