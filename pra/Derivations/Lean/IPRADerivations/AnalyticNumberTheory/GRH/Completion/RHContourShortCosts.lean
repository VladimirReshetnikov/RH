import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourShortBounds
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourTaylorPayment

/-! Pay the cutoff and the two row errors by a common Taylor accuracy.
The panel count and the grid denominator occur only through their ratio.
The bound on the row numerator may grow quadratically with the cutoff.
-/

set_option autoImplicit false
set_option maxHeartbeats 950000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourShortCosts

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRootSchedule (binaryLength binary_length_correct)
open GeneratedExponentTables (count)
open RHContourShortCutoff (bits)
open RHContourShiftContinuation (degree seedPrecision)
open RHContourTaylorPayment (scale)
open RHContourTubeContinuation (T)
open RHContourWindow (Window)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- A stage-independent coefficient on the cutoff logarithm when the
mesh bit length plus the required sample precision cost at most `a`
times the common scale. -/
def slope (q a : PTm n) := two*(binaryLength (succ (count q))+num 6*a+num 15)

def weight (C l : PTm n) := C*(unit l*unit l)
def accuracy (C D l p : PTm n) := l+((l+l)+binaryLength (C*D)+succ p)
def multiplier (q a C D : PTm n) := num 3*slope q a+binaryLength (C*D)+one

ipra_subst slope
ipra_subst weight
ipra_subst accuracy
ipra_subst multiplier

theorem cutoff (q a b r s : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (hs : Γ ⊢[PRAAx] le one s) (ha : Γ ⊢[PRAAx] le (binaryLength b+r) (a*s)) :
    Γ ⊢[PRAAx] le (bits q b r) (slope q a*s) := by
  refine le_trans (RHContourShortBounds.linear q b r hb) ?_
  ipra_le! with [ha,mul_le_mul_left (binaryLength (succ (count q))+num 15) hs] using [slope]

theorem row_budget (C D l p : PTm n) :
    Γ ⊢[PRAAx] le (weight C l*(D*unit (succ p))) (unit ((l+l)+binaryLength (C*D)+succ p)) := by
  have h : Γ ⊢[PRAAx] le (unit l*unit l*(C*D)) (unit ((l+l)+binaryLength (C*D))) :=
    le_congr (congrMul (pw_add two l l) (.eqRefl _)) (pw_add two _ _).eqSymm
      (mul_le_mul_left _ (binary_length_correct _).andE₁)
  exact le_congr (by unfold weight unit; ipra_ring) (pw_add two _ _).eqSymm (mul_le_mul_right _ h)

theorem total (N b W c C D l p : PTm n)
    (hN : Γ ⊢[PRAAx] le N (unit l*b)) (hw : Γ ⊢[PRAAx] le W (weight C l))
    (hc : Γ ⊢[PRAAx] le c (D*unit (succ p))) :
    Γ ⊢[PRAAx] le (N*(W*c)) (b*unit (accuracy C D l p)) := by
  have h := Common.mul_le_mul hN (le_trans (Common.mul_le_mul hw hc) (row_budget C D l p))
  exact le_congr (.eqRefl _) ((show Γ ⊢[PRAAx] unit l*b*unit ((l+l)+binaryLength (C*D)+succ p) ≐
    b*(unit l*unit ((l+l)+binaryLength (C*D)+succ p)) by ipra_ring).eqTrans
      (congrMul (.eqRefl _) (pw_add two _ _).eqSymm)) h

theorem degree_paid (w : Window n) (B M q a b r C D : PTm n)
    (hc : Γ ⊢[PRAAx] le (RHContourTaylorPayment.floor M (multiplier q a C D) (T w)) B)
    (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] le (binaryLength b+r) (a*scale w B)) :
    let l := bits q b r
    let m := accuracy C D l (seedPrecision w B)
    Γ ⊢[PRAAx] le (RHContourMellinTaylor.order M l m) (degree w B) := by
  intro l m
  let s := scale w B
  have hs : Γ ⊢[PRAAx] le one s := le_add_left _ _
  have h := cutoff q a b r s hb hs ha
  have hp : Γ ⊢[PRAAx] le (succ (seedPrecision w B)) s := by ipra_le! using [s,scale]
  refine RHContourTaylorPayment.pays w B M _ l m hc (le_trans h (by ipra_le! using [multiplier])) ?_
  ipra_le! with [h,hp,mul_le_mul_left (binaryLength (C*D)) hs] using [m,accuracy,l,multiplier]

#print axioms cutoff
#print axioms total
#print axioms degree_paid

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourShortCosts
