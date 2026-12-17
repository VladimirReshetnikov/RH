import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPhaseClassMoves
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPhaseDyadicPrograms

/-! # Cancellation for a dyadic grid of collected samples

At each original contributor compare just its class, its discarded
weights and the three unphased matrices under the computed shift.
Frequency separation is needed only at such a contributor. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 36000

namespace LeanProofs.IPRA.Analysis.RationalNegacyclic.Dyadic

open_ipra
open RationalCyclicShift (advance subst_advance backward)
open RationalMatrixFamilies (widths)
open RationalMatrixFamilies.WeightRepresentatives (collected contributes subst_contributes
  preserves subst_preserves)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {A C key count W B M F E G X Y T R K : PTm 2} {b m x u z k r N : PTm n}

def comparison (A C key W F E G X Y T R K : PTm 2) (N r k b m z x u j : PTm n) :=
  let a := inst2 (jump R K F E) zero u
  let L := inst2 (length R K) zero u
  preserves A C key W r k j (advance N a j) z ⋏
    neg (rem (inst2 F zero x) L ≐ rem (inst2 E zero x) L) ⋏
    baseAction G X Y T (nextSample R K F E) b m x u j

ipra_subst comparison [subst_inst2,subst_preserves,subst_advance,neg,rem,subst_baseAction]

def comparisons (A C key count W F E G X Y T R K : PTm 2) (N r k b m z x u : PTm n) :=
  let s := fun y : PTm n => Syn.shift (Syn.shift y)
  Fm.all (lt (var 0) (Syn.shift N) ⟶ Fm.all (
    contributes A C key count W (s r) (s k) (var 1) (s z) (var 0) ⟶
      comparison A C key W F E G X Y T R K (s N) (s r) (s k) (s b) (s m) (s z) (s x) (s u) (var 1)))

ipra_subst comparisons [Syn.shift_subst,Syn.subst_shift,subst_contributes,subst_comparison]

theorem moves (read : Γ ⊢[PRAAx] inst2 R zero u ≐ x)
    (rows : Γ ⊢[PRAAx] inst2 B zero x ≐ b) (cols : Γ ⊢[PRAAx] inst2 M zero x ≐ m)
    (size : Γ ⊢[PRAAx] inst2 (length R K) zero u ≐ N)
    (counts : Γ ⊢[PRAAx] widths count N z r)
    (law : Γ ⊢[PRAAx] comparisons A C key count W F E G X Y T R K N r k b m z x u) :
    Γ ⊢[PRAAx] movesOnSupport (collected A C key count W) G
      (character X B (half K) M F) (character Y B (half K) M E) T (increment R K F E)
      (nextSample R K F E) (backward (length R K) (jump R K F E))
      N k b (pw two (inst2 K zero x)) m z x u := by
  refine moves_of_classes size counts ?_
  have test := law.allOpen
  unfold classMoves atSample
  ipra_enter [hj] with [read,rows,cols] using [subst_contributes,subst_preserves,subst_advance,
    subst_inst2,subst_phaseMove,pw,two,one]
  have terms := (test.wk.impE hj).allOpen
  ipra_enter [src] with [read,rows,cols] using [subst_contributes,subst_preserves,subst_advance,
    subst_inst2,subst_phaseMove,pw,two,one]
  simp only [Syn.shift,List.map_cons,List.map_map,Fm.shift,subst_lt,Syn.subst_var] at terms
  have step := terms.wk.impE src
  exact .andI step.andE₁ (move read rows cols step.andE₂.andE₁ step.andE₂.andE₂)

theorem collected_zero (read : Γ ⊢[PRAAx] inst2 R zero u ≐ x)
    (rows : Γ ⊢[PRAAx] inst2 B zero x ≐ b) (cols : Γ ⊢[PRAAx] inst2 M zero x ≐ m)
    (size : Γ ⊢[PRAAx] inst2 (length R K) zero u ≐ N)
    (counts : Γ ⊢[PRAAx] widths count N z r)
    (law : Γ ⊢[PRAAx] comparisons A C key count W F E G X Y T R K N r k b m z x u) :
    Γ ⊢[PRAAx] RationalMatrixAlgebra.matEq
      (weightedRow (collected A C key count W) G (character X B (half K) M F)
        (character Y B (half K) M E) N k b (pw two (inst2 K zero x)) m z x)
      (RationalBlockTriangular.zeroMat m m) m m :=
  row_zero (moves read rows cols size counts law)

#print axioms moves
#print axioms collected_zero

end LeanProofs.IPRA.Analysis.RationalNegacyclic.Dyadic
