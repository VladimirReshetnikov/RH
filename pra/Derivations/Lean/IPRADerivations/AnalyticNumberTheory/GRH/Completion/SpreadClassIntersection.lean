import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadClassCorrelation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadClassUnit

/-! Evaluate the shifted row of the actual correlation table at
one level. Use the real rational phase at each of the two support
points and distinguish the single matching congruence. -/

set_option autoImplicit false
set_option maxHeartbeats 520000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadClassMass

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qmul qzero)
open GaussianRationalConjugation (point point_congr point_zero)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_left qmul_zero_right)
open GaussianRationalFubini (rowBody row_entry row_body_at column)
open SpreadGramError (unitFraction subst_unitFraction)
open PowerResidue (res)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def baseRow (g G x y : PTm n) := pairT g (table G x y)
def shiftedIndex (p : PTm 2) (g i G x y j : PTm n) :=
  inst2 p i (pairT j (baseRow g G x y))

ipra_subst baseRow
ipra_subst shiftedIndex

theorem correlation_at (Y s : PTm 2) (g t G x y : PTm n) :
    Γ ⊢[PRAAx] inst2 (rowBody (entry Y s)) t (baseRow g G x y) ≐
      qmul (point (inst2 Y t y)) (inst2 Y (move s g t x y) y) :=
  (row_entry _ _ _ _).eqTrans (entry_at _ _ _ _ _ _ _)

def twoPhases (Y s p : PTm 2) (g i G x y J d u e v : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift J) ⟶
    let t := shiftedIndex p (Syn.shift g) (Syn.shift i) (Syn.shift G) (Syn.shift x) (Syn.shift y) (var 0)
    let R := Syn.shift J
    (inst2 Y t (Syn.shift y) ≐ unitPhase R (rem (Syn.shift u) R) (rem (Syn.shift d * var 0) R)) ⋏
    (inst2 Y (move s (Syn.shift g) t (Syn.shift x) (Syn.shift y)) (Syn.shift y) ≐
      unitPhase R (rem (Syn.shift v) R) (rem (Syn.shift e * var 0) R)))

ipra_subst twoPhases [Syn.subst_shift,Syn.shift_subst,rem,subst_ap2]

theorem on_intersection (Y s p : PTm 2) (g i G x y J d u e v A : PTm n)
    (hJ : Γ ⊢[PRAAx] le two J)
    (hd : Γ ⊢[PRAAx] gcd d J ≐ one) (he : Γ ⊢[PRAAx] gcd e J ≐ one)
    (cap : Γ ⊢[PRAAx] (res e J v ≐ res d J u) ⟶ le (pred J) A)
    (h : Γ ⊢[PRAAx] twoPhases Y s p g i G x y J d u e v) :
    Γ ⊢[PRAAx] price (J*A) (pred J*pred J)
      (column (shifts (rowBody (entry Y s)) p) i J (baseRow g G x y)) := by
  apply parallel_price _ _ _ _ _ d u e v _ _ _ _ _ hJ hd he (unit_clear _ (pred_pos hJ))
  · exact .impI (le_congr (Common.mul_one_right _).eqSymm (.eqRefl _) (cap.wk.impE Prf.hyp0))
  ipra_enter [hj] with [hJ] using [subst_baseRow,subst_unitFraction]
  ipra_scope j sh Δ shifting [g,i,G,x,y,J,d,u]
  rw [← row_body_at]
  have a := h.allOpen.wk.impE hj
  have real := unit_real (Γ := Δ) J' (rem u' J') (rem (d'*j) J') hJ
  exact (correlation_at _ s g' (shiftedIndex p g' i' G' x' y' j) G' x' y').eqTrans
    (qmul_congr ((point_congr a.andE₁).eqTrans real) a.andE₂)

def disjoint (Y s p : PTm 2) (g i G x y J : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift J) ⟶
    let t := shiftedIndex p (Syn.shift g) (Syn.shift i) (Syn.shift G) (Syn.shift x) (Syn.shift y) (var 0)
    (inst2 Y t (Syn.shift y) ≐ qzero) ⋎
    (inst2 Y (move s (Syn.shift g) t (Syn.shift x) (Syn.shift y)) (Syn.shift y) ≐ qzero))

ipra_subst disjoint [Syn.subst_shift,Syn.shift_subst,GaussianRationalHorner.subst_qzero]

theorem off_intersection (Y s p : PTm 2) (g i G x y J : PTm n)
    (h : Γ ⊢[PRAAx] disjoint Y s p g i G x y J) :
    Γ ⊢[PRAAx] column (shifts (rowBody (entry Y s)) p) i J (baseRow g G x y) ≐ qzero := by
  ipra_qsum_zero [hj] using [subst_baseRow]
  ipra_scope j sh Δ shifting [g,i,G,x,y]
  let t := shiftedIndex p g' i' G' x' y' j
  refine (shift_at _ _ _ _ _).eqTrans ((correlation_at Y s g' t G' x' y').eqTrans ?_)
  ipra_cases (h.allOpen.wk.impE hj) as [left,right]
  · exact (qmul_congr ((point_congr left).eqTrans point_zero) (.eqRefl _)).eqTrans (qmul_zero_left _)
  · exact (qmul_congr (.eqRefl _) right).eqTrans (qmul_zero_right _)

#print axioms on_intersection
#print axioms off_intersection

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadClassMass
