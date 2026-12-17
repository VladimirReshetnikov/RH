import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.CyclicFrequency
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalNegacyclicColumns
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPhaseCyclicMoves

/-! # Linear phases on a cyclic sample grid

Attach frequency f by tensoring the j-th base matrix with the signed
basis column of exponent jf. Two such families acquire opposite signs
if their increments differ by half a period. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.Analysis.RationalNegacyclic

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
open RationalCyclicShift (advance subst_advance forward forward_at)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {B H M F E G X Y T i L D : PTm 2} {N b h m x u j r : PTm n}

def character (X B H M F : PTm 2) : PTm 2 :=
  let read := fun P : PTm 2 => inst2 P zero (var 1)
  phased X (read B) (read H) (var 0*read F) (read M)

theorem character_at (X B H M F : PTm 2) (j x : PTm n) :
    inst2 (character X B H M F) j x =
      phased (inst2 X j x) (inst2 B zero x) (inst2 H zero x) (j*inst2 F zero x) (inst2 M zero x) := by
  change Syn.subst ![j,x] _ = _
  simp only [character,subst_phased,subst_inst2,PTm.subst_mul,PTm.subst_zero,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  rfl

theorem translate_character (size : Γ ⊢[PRAAx] inst2 L zero u ≐ N)
    (rows : Γ ⊢[PRAAx] inst2 B zero x ≐ b) (half : Γ ⊢[PRAAx] inst2 H zero x ≐ h)
    (cols : Γ ⊢[PRAAx] inst2 M zero x ≐ m) (hn : Γ ⊢[PRAAx] le one N) (hh : Γ ⊢[PRAAx] le one h)
    (period : Γ ⊢[PRAAx] rem (N*inst2 F zero x) (h+h) ≐ zero)
    (step : Γ ⊢[PRAAx] rem r (h+h) ≐ rem (inst2 D zero u*inst2 F zero x) (h+h))
    (base : Γ ⊢[PRAAx] matEq (matMul (inst2 T j u) (inst2 X j x) b b m)
      (inst2 X (inst2 (forward L D) j u) x) b m) :
    let Z := character X B H M F
    Γ ⊢[PRAAx] matEq (inst2 Z (inst2 (forward L D) j u) x)
      (translate (inst2 T j u) (inst2 Z j x) b b h r m) (b*h) m := by
  simp only [character_at]
  ipra_rw [rows,half,cols] using [subst_matEq,subst_translate,subst_phased]
  refine move_phased hh base ?_
  rw [forward_at]
  ipra_rw [size] using [subst_advance,rem]
  exact CyclicFrequency.shift _ j hn (le_trans hh (le_add_right _ _)) period step

theorem move_of_frequencies (size : Γ ⊢[PRAAx] inst2 L zero u ≐ N)
    (rows : Γ ⊢[PRAAx] inst2 B zero x ≐ b) (half : Γ ⊢[PRAAx] inst2 H zero x ≐ h)
    (cols : Γ ⊢[PRAAx] inst2 M zero x ≐ m) (hn : Γ ⊢[PRAAx] le one N) (hh : Γ ⊢[PRAAx] le one h)
    (left : Γ ⊢[PRAAx] rem (N*inst2 F zero x) (h+h) ≐ zero)
    (right : Γ ⊢[PRAAx] rem (N*inst2 E zero x) (h+h) ≐ zero)
    (diff : Γ ⊢[PRAAx] rem (inst2 D zero u*inst2 E zero x+h) (h+h) ≐
      rem (inst2 D zero u*inst2 F zero x) (h+h))
    (inc : Γ ⊢[PRAAx] inst2 i j u ≐ inst2 D zero u*inst2 E zero x)
    (iso : Γ ⊢[PRAAx] matEq (metricGram (inst2 G (inst2 (forward L D) j u) x) (inst2 T j u) b b)
      (inst2 G j x) b b)
    (first : Γ ⊢[PRAAx] matEq (matMul (inst2 T j u) (inst2 X j x) b b m)
      (inst2 X (inst2 (forward L D) j u) x) b m)
    (second : Γ ⊢[PRAAx] matEq (matMul (inst2 T j u) (inst2 Y j x) b b m)
      (inst2 Y (inst2 (forward L D) j u) x) b m) :
    Γ ⊢[PRAAx] phaseMove G (character X B H M F) (character Y B H M E) T i (forward L D) b h m x u j :=
  .andI hh (.andI iso (.andI (translate_character size rows half cols hn hh left
    ((congrAp2 remF (congrAdd inc (.eqRefl h)) (.eqRefl _)).eqTrans diff) first)
    (translate_character size rows half cols hn hh right (congrAp2 remF inc (.eqRefl _)) second)))

#print axioms translate_character
#print axioms move_of_frequencies

end LeanProofs.IPRA.Analysis.RationalNegacyclic
