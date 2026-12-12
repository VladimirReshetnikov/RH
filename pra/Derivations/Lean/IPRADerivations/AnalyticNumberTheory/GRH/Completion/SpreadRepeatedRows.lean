import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadRestrictedEnergy
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPairingFlat

/-! On the selected rows the projected error is a unitary translate
of the same square matrix. Store one flattened matrix per row. -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRepeatedEnergy

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalConjugation (point_congr)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open GaussianRationalMatrixFiniteSums (scalar_body_at subst_scalarData)
open SpreadOrthogonalProjector (adjoint_at subst_adjoint)
open SpreadMatrixCompression (energy rowGram subst_rowGram subst_energy)
open SpreadMatrixTrace (trace_eq)
open SpreadTranslatedUnitary (isometry moved_gram subst_isometry)
open SpreadInducedAction (same_self)
open SpreadPairingFlat (slot subst_slot subst_data expand body_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def flattened (Z A d i : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift d*Syn.shift d) ⟶
    cell (Syn.shift Z) (Syn.shift i) (var 0) ≐ slot (Syn.shift A) (Syn.shift d) (var 0))

ipra_subst flattened [Syn.subst_shift,Syn.shift_subst]

theorem row_energy (Z A J d i : PTm n) (hd : Γ ⊢[PRAAx] le one d)
    (hi : Γ ⊢[PRAAx] lt i J) (h : Γ ⊢[PRAAx] flattened Z A d i) :
    Γ ⊢[PRAAx] cell (rowGram Z J (d*d)) i i ≐ energy A d d := by
  refine (right_map_cell _ _ _ _ _ _ _ hi hi).eqTrans (Prf.eqTrans ?_ (expand A A d hd))
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [ht] with [hi] using [subst_scalarData,subst_data,subst_adjoint]
  have c := h.allOpen.wk.impE ht
  have e := (adjoint_at _ _ _ _ _ hi ht).eqTrans (point_congr c)
  exact (scalar_body_at _ _ _ _ _).eqTrans ((qmul_congr c e).eqTrans
    ((qmul_commutative _ _).eqTrans (body_at _ _ _ _).eqSymm))

def translated (U : PTm 2) (Z D J d y : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift J) ⟶
    let V := inst2 U (var 0) (Syn.shift y)
    let L := Syn.shift d
    isometry V L ⋏ flattened (Syn.shift Z) (rightMap V (Syn.shift D) L L L) L (var 0))

theorem copies_of_translated (U : PTm 2) (Z D J d y : PTm n) (hd : Γ ⊢[PRAAx] le one d)
    (h : Γ ⊢[PRAAx] translated U Z D J d y) :
    Γ ⊢[PRAAx] copies Z J (d*d) (energy D d d) := by
  unfold copies
  ipra_enter [hi] with [hd] using [subst_rowGram,subst_energy]
  ipra_scope i sh Δ shifting [D,d,y]
  have a := h.allOpen.wk.impE hi
  have e := moved_gram (inst2 U i y') _ D' d' d' a.andE₁ (same_self _ _ _)
  exact (row_energy _ _ _ _ _ hd hi a.andE₂).eqTrans (trace_eq e)

#print axioms copies_of_translated

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRepeatedEnergy
